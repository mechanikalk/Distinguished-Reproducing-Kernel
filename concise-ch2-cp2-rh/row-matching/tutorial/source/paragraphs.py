from pathlib import Path
import re, json
def paragraphs():
    sections=Path('script.md').read_text().split('\n## ')[1:11]
    for scene,part in enumerate(sections):
        title, *lines=part.splitlines()
        title=title.split('. ',1)[1].split(' ·')[0]
        for number,line in enumerate([l for l in lines if l.strip() and (l.startswith('**') or not l.startswith(('*','|','---')))],1):
            yield dict(scene=scene,title=title,id=f'{scene}.{number:02d}',text=line.replace('**','').strip())
if __name__=='__main__':
    p=list(paragraphs())
    print(len(p))
    for b in p: print(b['id'],b['text'][:42])
    Path('.build/text.json').write_text(json.dumps(p))
