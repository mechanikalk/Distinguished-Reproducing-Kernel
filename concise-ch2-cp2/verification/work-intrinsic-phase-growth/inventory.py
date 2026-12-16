"""Join the saved concise theorem signatures with the field and intrinsic audit rows."""
import argparse
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
V = HERE.parent
INDEX = HERE/'Propositions.json'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check(test, label):
    if not test:
        raise ValueError(label)

def read(path):
    return json.loads(path.read_text())

def build():
    base = V/'concise-audit.json'
    old = read(base)
    check(old['status']=='passed',base)
    for filename, sha in old['source_sha256'].items():
        check(digest(V.parent/filename)==sha,filename)
    txt = V.parent/old['signature_report']
    content = txt.read_text()
    lines = list(re.finditer(r'^@?(\S+?)(?=\.\{|\s|$)',content,re.M))
    names = [match[1] for match in lines]
    check(names==old['theorems'] and set(names)==set(old['axiom_reports']),txt)
    reports = []
    rows = {}
    def add(name, data):
        check(name not in rows, 'duplicate '+name)
        rows[name]=data
    for i,m in enumerate(lines):
        end=lines[i+1].start() if i+1<len(lines) else len(content)
        add(m[1],dict(audit=0,kind='theorem',axioms=old['axiom_reports'][m[1]],
                      signature=content[m.start():end].strip()))
    reports.append(dict(path=base.name,sha256=digest(base),signatures=digest(txt),
        sources=len(old['source_sha256']),theorems=len(lines),
        with_axioms=sum(bool(v) for v in old['axiom_reports'].values())))
    files = [V/'work-field-witness/field-audit.json',
             V/'work-intrinsic-contact-recovery/thermal/growth-audit.json']
    files += sorted(p for p in V.glob('work-intrinsic-*/*-audit.json') if p.parent!=HERE)
    files += [HERE/'growth-audit.json']
    for f in files:
        audit=read(f)
        folder=f.parent
        root=folder.parent if folder.name=='thermal' else folder
        cp=folder/'checkpoint.json'
        modules={item['module'] for item in audit['rows']}
        path=str(f.relative_to(V))
        current=folder==HERE
        if current:
            check(modules==set((HERE/'modules.txt').read_text().splitlines()),'module set')
        if cp.exists():
            pin=read(cp)['local_files']
            check(digest(f)==pin[str(f.relative_to(root))],f)
            for m in modules:
                src=m.replace('.','/')+'.lean'
                check(digest(root/src)==pin[src],src)
        else:
            check(current,cp)
        count=0
        for item in audit['rows']:
            name=item['name']
            check(item['axioms']==[],name)
            check(item['is_theorem']==(item['kind']=='theorem'),name)
            count+=int(item['is_theorem'])
            add(name,dict(audit=len(reports),kind=item['kind'],axioms=item['axioms'],
                          module=item['module'],signature=item['type']))
        reports.append(dict(path=path,sha256=digest(f),sources=len(modules),
                            theorems=count,with_axioms=0))
    return dict(reports=reports,entries=rows)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--rebuild',action='store_true',help='regenerate from sibling audits and compare to the index')
    ap.add_argument('--write',action='store_true',help='create the index once')
    ap.add_argument('--axioms',action='store_true',help='limit matches to nonempty axiom lists')
    ap.add_argument('--all-kinds',action='store_true',help='also return helper definitions and generated declarations')
    ap.add_argument('query',nargs='?',help='substring of a declaration name')
    args=ap.parse_args()
    if args.write:
        with INDEX.open('x') as fp:
            json.dump(build(),fp,ensure_ascii=False,sort_keys=True,indent=1)
            fp.write('\n')
    data=read(INDEX)
    if args.rebuild:
        check(data==build(),'index differs')
    entries=data['entries']
    if args.query:
        for name,r in entries.items():
            if args.query.casefold() not in name.casefold(): continue
            if args.axioms and not r['axioms']: continue
            if not args.all_kinds and r['kind']!='theorem': continue
            print(name,'\n',data['reports'][r['audit']]['path'],'\n',r['signature'],
                  '\n Axioms',r['axioms'],'\n')
        return
    th=[v for v in entries.values() if v['kind']=='theorem']
    print(len(data['reports']),'reports,',len(entries),'entries,',len(th),'theorems,',
          sum(not v['axioms'] for v in th),'empty axiom lists,',
          sum(bool(v['axioms']) for v in th),'nonempty axiom lists')

if __name__=='__main__':
    main()
