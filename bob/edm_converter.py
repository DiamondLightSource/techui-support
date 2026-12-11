#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["typer"]
# ///
# Written with Claude Code (Claude Opus 5.5, Anthropic).
"""Convert EDM screens to .bob with the Phoebus converter, then tidy up the groups.

The converter leaves every group as the DEFAULT (group box) style. After converting,
this script:

  * replaces EDM traffic-light symbols (embedded displays) with LED widgets;
  * rewrites the converter's EmbeddedPy scripts as EmbeddedJs;
  * fixes formula PVs: EDM bit tests (`pv`&2048) become bitAND(), and stray
    closing brackets in quoted PV names are removed;
  * replaces a title made of decoration groups at the top of the screen with one
    TITLE label, and removes the invisible popup button over it;
  * removes right-click tooltip actions the converter adds to display buttons;
  * removes the extra converter groups that wrap a heading label + its rectangle;
  * turns each large rectangle that frames a heading section into a LINE_BOX
    group with the same bounds, and moves the widgets inside it into that group;
  * sets every other group to the NO_BOX class;
  * applies the widget classes from dls_class.bcf, the same as opening the screen
    in Phoebus with -settings settings.ini and saving it.

Absolute widget positions are unchanged.

Passing a .bob instead of a .edl skips the conversion and only regroups it, in place.
"""
import copy
import re
import shutil
import subprocess
import textwrap
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Annotated

import typer

PHOEBUS = "phoebus.sh"
CONVERTER = "org.csstudio.display.converter.edm.Converter"
DEFAULT_COLORS = Path("/dls_sw/prod/tools/RHEL7-x86_64/edm/1-12-89dls2/src/edm/setup/colors.list")
DEFAULT_CLASSES = Path(__file__).resolve().parent / "dls_class.bcf"

# Smallest rectangle treated as a heading frame
MIN_FRAME_WIDTH = 300
MIN_FRAME_HEIGHT = 80
# How far above its rectangle a heading label may sit
HEADING_GAP = 30
# Slack when testing whether a widget is inside a frame
TOLERANCE = 2

# Group classes in dls_class.bcf
LINE_BOX = "LINE_BOX"
NO_BOX = "NO_BOX"
TITLE = "TITLE"

# A title decoration must lie within this many pixels of the top of the screen
TITLE_BAND = 45
# Widget types that make up a title decoration
DECORATION = {"rectangle", "ellipse", "polyline", "polygon", "arc", "label"}

# EDM symbols to replace with LEDs, and what each symbol group shows.
# Traffic-light meanings come from the legend in water/flow-tooltip.edl.
LED_SYMBOLS = {"symbols-traffic-light-symbol": {1: "good", 2: "warning", 3: "alarm"}}
# LED class for a symbol driven by one on/off PV: (meaning at 0, meaning at 1) -> class
LED_CLASSES = {("alarm", "good"): "GOOD_BAD", ("good", "alarm"): "ERROR", ("good", "warning"): "WARNING"}
# A number in the converter's scripts
NUM = r"-?[\d.]+(?:e-?\d+)?"
# One state test in the converter's symbol script
STATE = re.compile(rf"({NUM}) <= val < ({NUM}):\s*\n\s*"
                   r"widget\.setPropertyValue\('group_name', 'EDM Group (\d+)'\)")

# Python lines the converter writes in its scripts, and the JavaScript for each
PY_TO_JS = [
    (re.compile(r"#(.*)"), r"//\1"),
    (re.compile(r"from (org\.csstudio\.display\.builder\.runtime\.script) import (\w+)"),
     r"var \2 = \1.\2;"),
    (re.compile(r"(\w+) = (PVUtil\.\w+\(pvs\[\d+\]\))"), r"var \1 = \2;"),
    (re.compile(rf"if ({NUM}) <= (\w+) < ({NUM}):"), r"if (\1 <= \2 && \2 < \3) {"),
    (re.compile(rf"elif ({NUM}) <= (\w+) < ({NUM}):"), r"} else if (\1 <= \2 && \2 < \3) {"),
    (re.compile(r"else:"), r"} else {"),
    (re.compile(r"(widget\.setPropertyValue\('\w+', '[^']*'\))"), r"\1;"),
]

# A quoted PV name in a formula
QUOTED_PV = re.compile(r"`([^`]*)`")
# An EDM CALC bit test, `pv`&number, as the whole left operand. EDM's & is bitwise,
# but in a Phoebus formula & is logical and, so this is true for any non-zero pv.
BIT_TEST = re.compile(r"(?<=[=(])(`[^`]*`)\s*&\s*(\d+)(?![\d.])")


def geti(w, key):
    """An integer property of a widget, or 0 if it isn't set."""
    v = w.findtext(key)
    return int(float(v)) if v is not None else 0


def property_element(w, key):
    """A widget's <key> element, added after its <name> (or first) if it doesn't have one."""
    e = w.find(key)
    if e is None:
        e = ET.Element(key)
        name = w.find("name")
        # Some saved widgets have no <name> (e.g. a group in positioner/TESTING_positioner_embed_state.bob)
        w.insert(list(w).index(name) + 1 if name is not None else 0, e)
    return e


def seti(w, key, value):
    """Set an integer property of a widget, leaving it out of the file when 0."""
    if value == 0:
        # 0 is the default x/y, which Phoebus leaves out of the file
        e = w.find(key)
        if e is not None:
            w.remove(e)
        return
    property_element(w, key).text = str(value)


def bbox(w):
    """A widget's (x, y, width, height), relative to its parent."""
    # Missing width/height means the widget default
    return geti(w, "x"), geti(w, "y"), geti(w, "width") or 100, geti(w, "height") or 20


def is_frame(w):
    """A rectangle big enough to be the frame around a heading section."""
    return (w.get("type") == "rectangle"
            and geti(w, "width") >= MIN_FRAME_WIDTH
            and geti(w, "height") >= MIN_FRAME_HEIGHT)


def set_class(w, name):
    """Set the widget class; apply_classes() then fills in the class properties."""
    property_element(w, "class").text = name


def load_classes(bcf: Path):
    """Read a class file into {(widget type, class name): {property: element}}.

    Only properties marked use_class="true" are kept, as only those are applied.
    The display itself is stored under ("display", "DEFAULT").
    """
    root = ET.parse(bcf).getroot()
    classes = {("display", "DEFAULT"): {e.tag: e for e in root if e.get("use_class") == "true"}}
    for w in root.findall("widget"):
        key = (w.get("type"), w.findtext("name"))
        # First definition wins if a class is defined twice
        classes.setdefault(key, {e.tag: e for e in w if e.get("use_class") == "true"})
    return classes


def apply_class(w, props):
    """Copy class properties onto a widget, as Phoebus does when loading with a class file."""
    children = list(w)
    for e in children:
        if e.tag not in props:
            e.attrib.pop("use_class", None)
    prev = None
    for tag, class_prop in props.items():
        new = copy.deepcopy(class_prop)
        # Drop the class file's whitespace so ET.indent lays it out cleanly
        for e in new.iter():
            if e.text is not None and not e.text.strip():
                e.text = None
        old = w.find(tag)
        if old is not None:
            idx = list(w).index(old)
            w.remove(old)
        elif prev is not None:
            # Keep class properties in class file order
            idx = list(w).index(prev) + 1
        else:
            # Before any child widgets, after the widget's own properties
            idx = next((i for i, e in enumerate(w) if e.tag == "widget"), len(w))
        w.insert(idx, new)
        prev = new


def apply_classes(root, classes):
    """Apply the class file to the display and every widget that has a class defined."""
    apply_class(root, classes[("display", "DEFAULT")])
    for w in root.iter("widget"):
        props = classes.get((w.get("type"), w.findtext("class") or "DEFAULT"))
        # No class defined for this widget type/class: Phoebus leaves it alone
        if props is not None:
            apply_class(w, props)


def class_color(classes, widget_type, name, prop):
    """The <color> of a colour property in a widget class."""
    c = copy.deepcopy(classes[(widget_type, name)][prop].find("color"))
    c.text = None
    return c


def add_color_rules(led, exps, pvs, colors):
    """Add rules setting an LED's colours from (expression, meaning) pairs."""
    rules = ET.SubElement(led, "rules")
    # Set both colours, so the LED shows the state whatever pv0 is
    for prop in ("on_color", "off_color"):
        rule = ET.SubElement(rules, "rule", {"name": f"State {prop}", "prop_id": prop,
                                             "out_exp": "false"})
        for exp, m in exps:
            e = ET.SubElement(rule, "exp", {"bool_exp": exp})
            ET.SubElement(e, "value").append(copy.deepcopy(colors[m]))
        for pv in pvs:
            ET.SubElement(rule, "pv_name").text = pv


def symbols_to_leds(root, classes):
    """Replace embedded EDM traffic-light symbols with LEDs.

    A symbol driven by one on/off PV becomes an LED with the matching class.
    Anything else (several PVs, or a PV with more than two values) becomes an
    LED whose colours are set by rules, one colour per symbol state.
    """
    colors = {"good": class_color(classes, "led", "GOOD_BAD", "on_color"),
              "alarm": class_color(classes, "led", "ERROR", "on_color"),
              "warning": class_color(classes, "led", "WARNING", "on_color"),
              "invalid": class_color(classes, "multi_state_led", "GOOD_BAD_ERROR", "fallback_color")}
    parents = {c: p for p in root.iter() for c in p}
    for w in list(root.iter("widget")):
        meanings = LED_SYMBOLS.get(Path(w.findtext("file") or "").stem)
        if w.get("type") != "embedded" or meanings is None:
            continue
        script = w.find("scripts/script")
        text = script.findtext("text")
        pvs = [p.text for p in script.findall("pv_name")]
        # truthTable symbols: val has one bit per PV, set when that PV is non-zero
        truth = "PVUtil.getInt" in text
        states = [(float(lo), float(hi), meanings.get(int(g), "invalid"))
                  for lo, hi, g in STATE.findall(text) if float(lo) < float(hi)]

        def meaning(v):
            """What the symbol shows when val is v."""
            return next((m for lo, hi, m in states if lo <= v < hi), "invalid")

        led = ET.Element("widget", {"type": "led", "version": "2.0.0"})
        ET.SubElement(led, "name").text = "LED"
        ET.SubElement(led, "pv_name").text = pvs[0]
        for key in ("x", "y", "width", "height"):
            if w.find(key) is not None:
                ET.SubElement(led, key).text = w.findtext(key)

        cls = LED_CLASSES.get((meaning(0), meaning(1))) if truth and len(pvs) == 1 else None
        if cls:
            set_class(led, cls)
        elif truth:
            # One test per colour, listing the on/off combinations of the PVs
            combos = {}
            for v in range(1 << len(pvs)):
                test = " && ".join(f"pv{i} {'!=' if v >> i & 1 else '=='} 0"
                                   for i in range(len(pvs)))
                combos.setdefault(meaning(v), []).append(test)
            add_color_rules(led, [(" || ".join(tests), m) for m, tests in combos.items()],
                            pvs, colors)
        else:
            exps = [(f"{lo:g} <= pv0 && pv0 < {hi:g}", m) for lo, hi, m in states]
            # The converter's script shows group 0 for anything unmatched
            exps.append(("true", "invalid"))
            add_color_rules(led, exps, pvs, colors)
        parent = parents[w]
        idx = list(parent).index(w)
        parent.remove(w)
        parent.insert(idx, led)
        print(f"LED for {', '.join(pvs)}: " + (f"class {cls}" if cls else "colour rules"))


def py_to_js(text):
    """JavaScript for a converter-written Python script, or None if it has other lines."""
    js = []
    open_ifs = []  # indent of each if chain still waiting for its closing brace
    # Phoebus can save the lines after the first comment indented, so dedent them separately
    first, _, rest = text.partition("\n")
    for line in [first.strip(), *textwrap.dedent(rest).splitlines()]:
        stripped = line.strip()
        if not stripped:
            js.append("")
            continue
        for pattern, repl in PY_TO_JS:
            if pattern.fullmatch(stripped):
                out = pattern.sub(repl, stripped)
                break
        else:
            return None
        indent = len(line) - len(line.lstrip())
        continues_chain = stripped.startswith(("elif ", "else:"))
        while open_ifs and (indent < open_ifs[-1]
                            or (indent == open_ifs[-1] and not continues_chain)):
            js.append(" " * open_ifs.pop() + "}")
        if stripped.startswith("if "):
            open_ifs.append(indent)
        js.append(" " * indent + out)
    while open_ifs:
        js.append(" " * open_ifs.pop() + "}")
    return "\n".join(js) + "\n"


def scripts_to_js(root):
    """Rewrite the converter's EmbeddedPy scripts as EmbeddedJs.

    Also fixes scripts already relabelled EmbeddedJs that still hold Python.
    """
    for script in root.iter("script"):
        if script.get("file") not in ("EmbeddedPy", "EmbeddedJs"):
            continue
        text = script.find("text")
        js = py_to_js(text.text or "")
        if js is None:
            if script.get("file") == "EmbeddedPy":
                typer.secho(f"left as Python, not a script this knows how to convert:\n{text.text}",
                            fg="yellow", err=True)
            continue
        script.set("file", "EmbeddedJs")
        text.text = js
        print(f"converted script to JavaScript: {script.findtext('pv_name')}")


def fix_formula(formula):
    """A converter-written formula PV with its EDM CALC leftovers fixed."""
    def drop_paren(m):
        # The converter sometimes adds an unmatched closing bracket to a PV name: `$(P)X)`
        name = m.group(1)
        while name.endswith(")") and name.count(")") > name.count("("):
            name = name[:-1]
        return f"`{name}`"

    formula = QUOTED_PV.sub(drop_paren, formula)
    return BIT_TEST.sub(r"bitAND(\1, \2)", formula)


def fix_formulas(root):
    """Fix the formula PVs the converter writes from EDM CALC expressions."""
    for pv in root.iter("pv_name"):
        if (pv.text or "").startswith("="):
            fixed = fix_formula(pv.text)
            if fixed != pv.text:
                print(f"formula {pv.text} -> {fixed}")
                pv.text = fixed


def content_box(g, ox=0, oy=0):
    """Absolute (left, top, right, bottom) of the widgets inside a group."""
    ox, oy = ox + geti(g, "x"), oy + geti(g, "y")
    boxes = []
    for c in g.findall("widget"):
        if c.get("type") == "group":
            boxes.append(content_box(c, ox, oy))
        else:
            x, y, w, h = bbox(c)
            boxes.append((x + ox, y + oy, x + ox + w, y + oy + h))
    return (min(b[0] for b in boxes), min(b[1] for b in boxes),
            max(b[2] for b in boxes), max(b[3] for b in boxes))


def is_decoration(g):
    """A group of only shapes and labels, with at least one of each."""
    types = [w.get("type") for w in g.iter("widget") if w is not g and w.get("type") != "group"]
    return (types and set(types) <= DECORATION
            and "label" in types and any(t != "label" for t in types))


def title_from_decoration(root):
    """Replace decoration groups across the top of the screen with one TITLE label."""
    groups = [g for g in root.findall("widget")
              if g.get("type") == "group" and g.find("widget") is not None and is_decoration(g)]
    boxes = {g: content_box(g) for g in groups}
    groups = [g for g in groups if boxes[g][1] <= TOLERANCE * 3 and boxes[g][3] <= TITLE_BAND]
    if not groups:
        return
    labels = [lbl for g in groups for lbl in g.iter("widget") if lbl.get("type") == "label"]
    # The widest label holds the title text, e.g. the PV name rather than an icon caption
    text = max(labels, key=lambda lbl: geti(lbl, "width")).findtext("text").strip()
    bottom = max(boxes[g][3] for g in groups)

    title = ET.Element("widget", {"type": "label", "version": "2.0.0"})
    ET.SubElement(title, "name").text = "Title"
    set_class(title, TITLE)
    ET.SubElement(title, "text").text = text
    ET.SubElement(title, "width").text = root.findtext("width") or str(max(boxes[g][2] for g in groups))
    ET.SubElement(title, "height").text = str(bottom)
    root.insert(list(root).index(groups[0]), title)
    for g in groups:
        root.remove(g)

    # Invisible popup buttons over the title (EDM button3Popup related displays)
    for b in root.findall("widget"):
        if (b.get("type") == "action_button" and b.findtext("transparent") == "true"
                and not (b.findtext("text") or "").strip()
                and geti(b, "y") + bbox(b)[3] <= TITLE_BAND):
            root.remove(b)
            print(f"removed invisible button over title: {bbox(b)}")
    print(f"TITLE '{text}' replaces {len(groups)} decoration group(s)")


def drop_tooltip_actions(root):
    """Remove actions opening a tooltip screen from buttons that have other actions.

    The converter merges an invisible EDM button3Popup (right-click tooltip) into
    the related display button under it, as a second open_display action.
    """
    for b in root.iter("widget"):
        actions = b.find("actions")
        if b.get("type") != "action_button" or actions is None:
            continue
        tooltips = [a for a in actions.findall("action")
                    if a.get("type") == "open_display" and "tooltip" in (a.findtext("file") or "")]
        if tooltips and len(tooltips) < len(actions.findall("action")):
            for a in tooltips:
                actions.remove(a)
                print(f"removed tooltip action from button '{b.findtext('text') or ''}': "
                      f"{a.findtext('file')}")


def dissolve_heading_wrappers(root):
    """Lift the children of top-level groups that contain a heading frame."""
    for g in list(root.findall("widget")):
        if g.get("type") == "group" and any(is_frame(c) for c in g.findall("widget")):
            gx, gy = geti(g, "x"), geti(g, "y")
            idx = list(root).index(g)
            root.remove(g)
            for i, c in enumerate(g.findall("widget")):
                seti(c, "x", geti(c, "x") + gx)
                seti(c, "y", geti(c, "y") + gy)
                root.insert(idx + i, c)


def frames_to_groups(root):
    """Replace each heading frame with a LINE_BOX group holding its contents."""
    created = []
    for r in [w for w in root.findall("widget") if is_frame(w)]:
        rx, ry, rw, rh = bbox(r)
        # Only labels still at top level: ones already moved into a group have
        # coordinates relative to it
        candidates = [lbl for lbl in root.findall("widget")
                      if lbl.get("type") == "label"
                      and 0 < ry - geti(lbl, "y") <= HEADING_GAP and abs(geti(lbl, "x") - rx) <= 5]
        if not candidates:
            # Not a heading section (e.g. a frame in a synoptic), leave it alone
            continue
        heading = min(candidates, key=lambda lbl: ry - geti(lbl, "y"))
        g = ET.Element("widget", {"type": "group", "version": "3.0.0"})
        for key, value in [("name", heading.findtext("text").strip()),
                           ("x", rx), ("y", ry), ("width", rw), ("height", rh)]:
            ET.SubElement(g, key).text = str(value)
        ET.SubElement(g, "transparent").text = "true"
        set_class(g, LINE_BOX)
        idx = list(root).index(r)
        root.remove(r)
        root.insert(idx, g)
        for w in list(root.findall("widget")):
            if w is g or w in created or is_frame(w):
                continue
            x, y, ww, hh = bbox(w)
            if (x >= rx - TOLERANCE and y >= ry - TOLERANCE
                    and x + ww <= rx + rw + TOLERANCE and y + hh <= ry + rh + TOLERANCE):
                root.remove(w)
                seti(w, "x", x - rx)
                seti(w, "y", y - ry)
                g.append(w)
        created.append(g)
        print(f"LINE_BOX '{g.findtext('name')}': {len(g.findall('widget'))} widgets")
    return created


def bob_for(edl: Path, output_dir: Path | None) -> Path:
    """Where the converter will write the .bob for an .edl."""
    return (output_dir or edl.resolve().parent) / f"{edl.stem}.bob"


def convert(edl: Path, bob: Path, colors: Path) -> Path:
    """Run the Phoebus EDM converter on one screen and return the .bob it wrote."""
    # The converter refuses to overwrite, so clear the way (main() has checked --force)
    bob.unlink(missing_ok=True)
    cmd = [PHOEBUS, "-main", CONVERTER, "-colors", str(colors),
           "-output", str(bob.parent), str(edl)]
    typer.echo(" ".join(cmd))
    result = subprocess.run(cmd)
    if result.returncode != 0 or not bob.exists():
        typer.secho(f"Conversion of {edl} failed (no {bob} written)", fg="red", err=True)
        raise typer.Exit(1)
    return bob


def groups_to_no_box(root, line_boxes):
    """Give every group still using the converter's default class the NO_BOX class."""
    for g in root.iter("widget"):
        # Only change converter defaults; keep a class someone has already chosen
        if (g.get("type") == "group" and g not in line_boxes
                and (g.findtext("class") or "DEFAULT") == "DEFAULT"):
            set_class(g, NO_BOX)


def tidy(path: Path, classes):
    """Tidy a converted screen in place: the steps listed at the top of this file."""
    tree = ET.parse(path)
    root = tree.getroot()

    symbols_to_leds(root, classes)
    scripts_to_js(root)
    fix_formulas(root)
    title_from_decoration(root)
    drop_tooltip_actions(root)
    dissolve_heading_wrappers(root)
    line_boxes = frames_to_groups(root)
    groups_to_no_box(root, line_boxes)

    for w in root.findall("widget"):
        if w not in line_boxes:
            print(f"left at top level: {w.get('type')} {w.findtext('name')} "
                  f"{w.findtext('text') or ''} {bbox(w)}")

    apply_classes(root, classes)
    write_bob(tree, path)


def write_bob(tree, path: Path):
    """Write a screen back to its file, keeping the header ElementTree drops."""
    root = tree.getroot()
    # Keep the XML declaration and "Saved on" comment that ElementTree drops
    header = ""
    with open(path) as f:
        for line in f:
            if not line.lstrip().startswith(("<?xml", "<!--")):
                break
            header += line
    if not header.startswith("<?xml"):
        header = '<?xml version="1.0" encoding="UTF-8"?>\n' + header
    ET.indent(tree, "  ")
    with open(path, "w") as f:
        f.write(header)
        f.write(ET.tostring(root, encoding="unicode"))
        f.write("\n")


def main(
    screens: Annotated[list[Path], typer.Argument(
        exists=True, dir_okay=False, help=".edl screens to convert (or .bob files to regroup only)")],
    output_dir: Annotated[Path | None, typer.Option(
        "--output-dir", "-o", file_okay=False,
        help="Where the converter writes .bob files [default: next to each screen]")] = None,
    colors: Annotated[Path, typer.Option(help="EDM colors.list passed to the converter")] = DEFAULT_COLORS,
    classes: Annotated[Path, typer.Option(
        exists=True, dir_okay=False, help="Phoebus widget class file to apply")] = DEFAULT_CLASSES,
    force: Annotated[bool, typer.Option(
        "--force", "-f", help="Overwrite .bob files that already exist")] = False,
):
    """Convert EDM screens to .bob with the Phoebus converter, then tidy them up."""
    class_defs = load_classes(classes)
    edls = [s for s in screens if s.suffix != ".bob"]
    if edls and shutil.which(PHOEBUS) is None:
        typer.secho(f"{PHOEBUS} not found on PATH. Run 'module load phoebus' and try again.",
                    fg="red", err=True)
        raise typer.Exit(1)

    # Check everything up front, so nothing is half-converted
    existing = [bob for bob in (bob_for(s, output_dir) for s in edls) if bob.exists()]
    if existing and not force:
        typer.secho("These .bob files already exist:", fg="red", err=True)
        for bob in existing:
            typer.secho(f"  {bob}", fg="red", err=True)
        typer.secho("Re-run with --force to overwrite them.", fg="red", err=True)
        raise typer.Exit(1)

    if output_dir is not None:
        output_dir.mkdir(parents=True, exist_ok=True)

    for screen in screens:
        if screen.suffix == ".bob":
            bob = screen
        else:
            bob = convert(screen, bob_for(screen, output_dir), colors)
        typer.secho(f"Tidying {bob}", bold=True)
        tidy(bob, class_defs)


if __name__ == "__main__":
    typer.run(main)
