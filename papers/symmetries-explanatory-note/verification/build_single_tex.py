#!/usr/bin/env python3
"""Package the current manuscript and unchanged illustration in one TeX file."""
from pathlib import Path
import hashlib
import re
import textwrap
import zlib

from PIL import Image

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "tex"
IMAGE = ROOT / "figures/compact-dual-lower-dimensional-analogue.png"
OUTPUT = ROOT / "standalone/symmetries-explanatory-note.tex"


def ascii_image_pdf():
    """Lossless RGB image in an ASCII-only PDF, suitable for filecontents*."""
    with Image.open(IMAGE) as image:
        if "A" in image.getbands():
            assert image.getchannel("A").getextrema() == (255, 255)
        width, height = image.size
        pixels = image.convert("RGB").tobytes()
    encoded = "\n".join(textwrap.wrap(zlib.compress(pixels, 9).hex(), 100)) + ">\n"
    drawing = f"q\n{width} 0 0 {height} 0 0 cm\n/Im0 Do\nQ\n"
    objects = [
        "<< /Type /Catalog /Pages 2 0 R >>",
        "<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
        f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {width} {height}] "
        "/Resources << /XObject << /Im0 4 0 R >> >> /Contents 5 0 R >>",
        f"<< /Type /XObject /Subtype /Image /Width {width} /Height {height} "
        "/ColorSpace /DeviceRGB /BitsPerComponent 8 "
        "/Filter [/ASCIIHexDecode /FlateDecode] "
        f"/Length {len(encoded)} >>\nstream\n{encoded}endstream",
        f"<< /Length {len(drawing)} >>\nstream\n{drawing}endstream",
    ]
    result = "%PDF-1.5\n"
    offsets = [0]
    for index, obj in enumerate(objects, 1):
        offsets.append(len(result))
        result += f"{index} 0 obj\n{obj}\nendobj\n"
    # An ASCII-encoded xref stream avoids significant trailing spaces, which
    # TeX removes when reading filecontents lines.
    xref = len(result)
    offsets.append(xref)
    entries = b"\x00\x00\x00\x00\x00\xff\xff"
    entries += b"".join(b"\x01" + offset.to_bytes(4, "big") + b"\x00\x00" for offset in offsets[1:])
    encoded_xref = entries.hex() + ">\n"
    result += (
        f"6 0 obj\n<< /Type /XRef /Size {len(offsets)} /Root 1 0 R "
        f"/W [1 4 2] /Filter /ASCIIHexDecode /Length {len(encoded_xref)} >>\n"
        f"stream\n{encoded_xref}endstream\nendobj\nstartxref\n{xref}\n%%EOF\n"
    )
    result.encode("ascii")
    return result


def expand(path, stack=()):
    path = path.resolve()
    assert path not in stack, f"Circular input: {path}"

    def replace(match):
        # TeX resolves these manuscript inputs from the main document directory.
        child = SOURCE / match.group(1)
        if not child.suffix:
            child = child.with_suffix(".tex")
        name = child.resolve().relative_to(ROOT)
        return f"% BEGIN inlined {name}\n" + expand(child, stack + (path,)) + f"\n% END inlined {name}\n"

    return re.sub(r"\\input\{([^}]+)\}", replace, path.read_text())


def main():
    figure_name = "compact-dual-illustration-" + hashlib.sha256(IMAGE.read_bytes()).hexdigest()[:12] + ".pdf"
    manuscript = expand(SOURCE / "main.tex")
    manuscript = manuscript.replace("../figures/compact-dual-lower-dimensional-analogue.png", figure_name)
    payload = (
        "% Embedded illustration: lossless pixels, original dimensions and crop.\n"
        "% LaTeX writes this helper automatically; no separate upload is required.\n"
        f"\\begin{{filecontents*}}[noheader,nosearch]{{{figure_name}}}\n"
        + ascii_image_pdf()
        + "\\end{filecontents*}\n\n"
    )
    manuscript = manuscript.replace("\\begin{document}", payload + "\\begin{document}", 1)
    header = (
        "% Self-contained manuscript: text, references, TikZ diagram, and illustration.\n"
        "% Compile twice with pdfLaTeX, or run: latexmk -pdf symmetries-explanatory-note.tex\n"
        "% A current LaTeX installation is required; shell escape is not required.\n"
        "% The embedded figure is written automatically beside the compilation outputs.\n"
        "% Generated from the modular sources; edit this file directly for standalone use.\n\n"
    )
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text(header + manuscript, encoding="utf-8", newline="\n")
    assert not re.search(r"\\(?:input|include|bibliography|addbibresource)\{", manuscript)
    print(f"Created {OUTPUT} ({OUTPUT.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
