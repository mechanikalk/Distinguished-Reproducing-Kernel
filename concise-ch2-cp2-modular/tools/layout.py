"""Connect the module graph to the checked proof graph. No Lean execution."""
import re
from .plan import ROOT, ALIAS, dependency_closure, need

def layout(data, roots, groups):
    rows=data[0]
    edges={n:set(ds) for n,k,s,ds,typ in rows}
    prefixes=('Concise.ContactInput.',ALIAS)
    sources={p.stem:p.read_text() for p in sorted(ROOT.glob('*.lean'))}
    imports={m:set(re.findall(r'^import ([\w.]+)$',s,re.M)) & sources.keys() for m,s in sources.items()}
    for m,others in imports.items():
        need(m not in dependency_closure(imports,others),'cyclic chapter imports')
    for m,n in [('Geometry','Arithmetic'),('Arithmetic','Geometry'),('History','Construction'),
                ('Construction','Arithmetic'),('Construction','Geometry'),('Rows','Construction'),
                ('Comparison','Recording'),('Model','Comparison'),('Response','Model')]:
        need(n not in dependency_closure(imports,[m]),m+' imports '+n)
    declarations={}
    rootset=set(roots)
    for m,src in sources.items():
        for i,line in enumerate(src.splitlines(),1):
            match=re.match(r'^(?:theorem|def) ([\w.]+)',line)
            if not match: continue
            for prefix in prefixes:
                n=prefix+match[1]
                if n not in rootset: continue
                need(n not in declarations,'multiple locations for '+n)
                declarations[n]=(m,i)
    need(set(declarations)==rootset,'missing locations '+str(sorted(rootset-declarations.keys())[:3]))
    profiles={k:dependency_closure(edges,ns) for k,ns in groups.items()}
    orders=('selection','arithmetic','geometry','direct_entry','existence','single_entry',
            'recovery','equivalence','model','occupied_rows','comparison','history',
            'endpoint_recovery','response','response_model')
    need(set(orders)==set(profiles),'profile list')
    union=set()
    layers=['profile\tdeclarations\tadditional\tcumulative\tadditional_theorems']
    proofs={n for n,k,*_ in rows if k=='theorem'}
    for k in (*orders,'other'):
        scope=profiles[k] if k!='other' else edges.keys()-union
        new=scope-union
        union.update(new)
        layers.append(f'{k}\t{len(scope)}\t{len(new)}\t{len(union)}\t{len(new&proofs)}')
    table=['chapter\tlines\tpublic_roots\tused_by_response_model\toutside_profiles\tlocal_imports']
    names=['chapter\tline\tname\tprofiles']
    for m,source in sources.items():
        public={n for n,(mod,_) in declarations.items() if mod==m}
        count=len(public & profiles['response_model'])
        extra=public-set.union(*profiles.values())
        table.append(f'{m}\t{len(source.splitlines())}\t{len(public)}\t{count}\t{len(extra)}\t'+
                     ','.join(sorted(imports[m])))
        for n in sorted(public,key=lambda x:declarations[x][1]):
            labels=','.join(k for k in orders if n in profiles[k]) or 'other'
            names.append(f'{m}\t{declarations[n][1]}\t{n.split(".")[-1]}\t{labels}')
    return {name:'\n'.join(content)+'\n' for name,content in
            [('modules.tsv',table),('public.tsv',names),('layers.tsv',layers)]}
