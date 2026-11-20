from pathlib import Path
from reportlab.pdfgen import canvas
from pypdf import PdfReader, PdfWriter
from zipfile import ZipFile
from PIL import Image, ImageChops
import json

root=Path('/Users/socrates/projects/physics/fpl/v2')
build=root/'tmp/compact-dual-presentation/metric-update'
output=root/'output/compact-dual-presentation'
source=PdfReader(output/'compact-dual-geometry-slides.pdf')
assert len(source.pages)==30
replacements=build/'changed-pages.pdf'
c=canvas.Canvas(str(replacements),pagesize=(960,540))
for number in (5,7):
    c.drawImage(str(build/'renders'/f'slide-{number:02}.png'),0,0,width=960,height=540)
    c.showPage()
c.save()
changed=PdfReader(replacements)
writer=PdfWriter()
for index,page in enumerate(source.pages):
    writer.add_page(changed.pages[{4:0,6:1}[index]] if index in (4,6) else page)
writer.add_metadata({'/Title':'CH2 / CP2: Geometry from the DRK kernel',
                     '/Subject':'Original kernel metric and explicit curvature normalization'})
destination=output/'compact-dual-geometry-corrected.pdf'
with destination.open('wb') as f: writer.write(f)
assert len(PdfReader(destination).pages)==30
differences=[]
for number in range(1,31):
    name=f'slide-{number:02}.png'
    old=Image.open(root/'tmp/compact-dual-presentation/pdf-renders'/name).convert('RGB')
    new=Image.open(build/'renders'/name).convert('RGB')
    if old.size!=new.size or ImageChops.difference(old,new).getbbox(): differences.append(number)
assert differences==[5,7],differences
with ZipFile(output/'compact-dual-geometry-slides.pptx') as a, ZipFile(output/'compact-dual-geometry-corrected.pptx') as b:
    changed_parts=[p for p in a.namelist() if a.read(p)!=b.read(p)]
    assert set(changed_parts)=={f'ppt/{kind}/{stem}{number}.xml'
                              for kind,stem in [('slides','slide'),('notesSlides','notesSlide')]
                              for number in (5,7)}
result={'slide_count':30,'changed_slides':differences,'unchanged_slides_pixel_identical':28,
        'changed_package_parts':changed_parts,'pdf_pages':30,'pdf':str(destination)}
(build/'edit-verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
