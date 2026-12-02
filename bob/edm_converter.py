#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["typer"]
# ///
# Written with Claude Code (Claude Opus 5.5, Anthropic).
"""Convert EDM screens to .bob with the Phoebus converter, then tidy up the groups.

The converter leaves every group as the DEFAULT (group box) style. After converting,
this script:

  * turns each large rectangle that frames a heading section into a LINE_BOX
    group with the same bounds, and moves the widgets inside it into that group;
  * removes the extra converter groups that wrap a heading label + its rectangle;
  * sets every other group to the NO_BOX class;
  * applies the widget classes from dls_class.bcf, the same as opening the screen
    in Phoebus with -settings settings.ini and saving it.

Absolute widget positions are unchanged.

Passing a .bob instead of a .edl skips the conversion and only regroups it, in place.
"""
import copy
import shutil
import subprocess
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


def geti(w, key):
    v = w.findtext(key)
    return int(float(v)) if v is not None else 0


def seti(w, key, value):
    e = w.find(key)
    if value == 0:
        # 0 is the default x/y, which Phoebus leaves out of the file
        if e is not None:
            w.remove(e)
        return
    if e is None:
        e = ET.Element(key)
        w.insert(list(w).index(w.find("name")) + 1, e)
    e.text = str(value)


def bbox(w):
    # Missing width/height means the widget default
    return geti(w, "x"), geti(w, "y"), geti(w, "width") or 100, geti(w, "height") or 20


def is_frame(w):
    return (w.get("type") == "rectangle"
            and geti(w, "width") >= MIN_FRAME_WIDTH
            and geti(w, "height") >= MIN_FRAME_HEIGHT)


def set_class(w, name):
    """Set the widget class; apply_classes() then fills in the class properties."""
    c = w.find("class")
    if c is None:
        c = ET.Element("class")
        w.insert(list(w).index(w.find("name")) + 1, c)
    c.text = name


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
    apply_class(root, classes[("display", "DEFAULT")])
    for w in root.iter("widget"):
        props = classes.get((w.get("type"), w.findtext("class") or "DEFAULT"))
        # No class defined for this widget type/class: Phoebus leaves it alone
        if props is not None:
            apply_class(w, props)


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
        heading = [lbl for lbl in root.findall("widget")
                   if lbl.get("type") == "label"
                   and 0 < ry - geti(lbl, "y") <= HEADING_GAP and abs(geti(lbl, "x") - rx) <= 5]
        if not heading:
            # Not a heading section (e.g. a frame in a synoptic), leave it alone
            continue
        heading = min(heading, key=lambda lbl: ry - geti(lbl, "y"))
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


def tidy(path: Path, classes):
    """Regroup a converted screen and apply the widget classes, in place."""
    tree = ET.parse(path)
    root = tree.getroot()

    dissolve_heading_wrappers(root)
    line_boxes = frames_to_groups(root)
    for g in root.iter("widget"):
        # Only change converter defaults; keep a class someone has already chosen
        if (g.get("type") == "group" and g not in line_boxes
                and (g.findtext("class") or "DEFAULT") == "DEFAULT"):
            set_class(g, NO_BOX)

    for w in root.findall("widget"):
        if w not in line_boxes:
            print(f"left at top level: {w.get('type')} {w.findtext('name')} "
                  f"{w.findtext('text') or ''} {bbox(w)}")

    apply_classes(root, classes)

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
    """Convert EDM screens to .bob with the Phoebus converter, then fix up the groups."""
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
        typer.secho(f"Regrouping and applying classes to {bob}", bold=True)
        tidy(bob, class_defs)


if __name__ == "__main__":
    typer.run(main)
