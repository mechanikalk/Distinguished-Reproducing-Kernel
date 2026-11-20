"""Keep every original package part except the four authored text/notes parts.

Artifact Tool authored the slide edits. Its whole-deck round trip drops chart
workbook relationships, so retain the original untouched charts and workbooks.
"""
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
import sys

source, authored, output = map(Path, sys.argv[1:])
parts = {f'ppt/{kind}/{stem}{number}.xml'
         for kind, stem in [('slides', 'slide'), ('notesSlides', 'notesSlide')]
         for number in [5, 7]}
with ZipFile(source) as original, ZipFile(authored) as revised:
    for number in [5, 7]:
        # These slides add only native text, so they need no new relationships.
        rel = f'ppt/slides/_rels/slide{number}.xml.rels'
        from xml.etree import ElementTree as ET
        def relationships(blob):
            return sorted((e.attrib['Type'], e.attrib['Target']) for e in ET.fromstring(blob))
        assert relationships(original.read(rel)) == relationships(revised.read(rel))
    for part in parts:
        root = ET.fromstring(revised.read(part))
        assert not any(key.startswith('{http://schemas.openxmlformats.org/officeDocument/2006/relationships}')
                       for element in root.iter() for key in element.attrib)
    with ZipFile(output, 'w', ZIP_DEFLATED) as result:
        for info in original.infolist():
            result.writestr(info, revised.read(info.filename) if info.filename in parts
                            else original.read(info.filename))
with ZipFile(source) as original, ZipFile(output) as result:
    differences = [p for p in original.namelist() if original.read(p) != result.read(p)]
    assert set(differences) == parts, differences
print('Preserved all original package parts except slides 5, 7 and their notes.')
