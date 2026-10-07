from pathlib import Path
from PIL import Image,ImageOps,ImageDraw
import json,subprocess
root=Path.cwd();out=root/'tmp/optional-target-review'
binary='/Users/socrates/.cache/codex-runtimes/codex-primary-runtime/dependencies/bin/override/pdftoppm'
pdf=root/'output/pdf/drk-lean-step-by-step-review.pdf'
subprocess.run([binary,'-r','65','-png',str(pdf),str(out/'page')],check=True)
pages=sorted(out.glob('page-*.png'))
for n,start in enumerate(range(0,len(pages),9),1):
    sheet=Image.new('RGB',(960,1302),'#DCE3E7');draw=ImageDraw.Draw(sheet)
    for i,p in enumerate(pages[start:start+9]):
        im=Image.open(p).convert('RGB');im.thumbnail((302,400))
        x=(i%3)*320+9;y=(i//3)*434+25
        sheet.paste(im,(x,y));draw.text((x,y-18),f'PAGE {start+i+1}',fill='black')
    sheet.save(out/f'contact-{n:02d}.png')
verification=json.loads((out/'structural-verification.json').read_text())
starts=verification['step_start_pages']
selected={1,2,3,4,7,len(pages)-2}
selected.update(starts[str(s)] for s in [5,6,14,16,18,19,21,23,34,37])
selected.add(starts['37']+1)
for p in sorted(selected):
    subprocess.run([binary,'-f',str(p),'-l',str(p),'-r','100','-singlefile','-png',str(pdf),str(out/f'full-{p:02d}')],check=True)
print(json.dumps({'pages':len(pages),'full_pages':sorted(selected),'contacts':n}))
