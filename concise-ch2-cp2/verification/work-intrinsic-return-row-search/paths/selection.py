"""Compare the independent equation-selection archives and the recorded premise data.
Reads saved evidence only. Does not invoke Lean or execute anything in either zip.
"""
import gzip
import json
import sys
import zipfile
from audit import HERE, SEARCH, ledger, require, routes, sha

AREA = SEARCH.parent / 'work-intrinsic-return-row-area'
SCOPE = {
    'Rigidity': ('ccd681e9525b51f1686fffd5811048f863a8dc90014ba3f720f98b467f82a298',530,399,8),
    'Recovery': ('4e4353149cb7c724b55d26a908beee71035ba3b411be063289e0c79467a718aa',849,670,9),
}
NS='Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.'
INPUT='Concise.ContactInput.'

def verify_saved(kind,db):
    target=AREA/(kind+'.zip')
    digest,decls,proofs,extra=SCOPE[kind]
    require(sha(target.read_bytes())==digest,kind+' archive changed')
    with zipfile.ZipFile(target) as z:
        require(not z.testzip() and len(z.namelist())==len(set(z.namelist())),kind)
        sums=dict(line.split('  ',1)[::-1] for line in z.read('SHA256SUMS').decode().splitlines())
        require(set(sums)==set(z.namelist())-{'SHA256SUMS'},'partial manifest')
        sources=0
        for name,d in sums.items():
            data=z.read(name)
            require(sha(data)==d,name)
            if name.startswith('source/'):
                sources+=1
                key=name.split('/')[-1]
                require(any(p.is_file() and p.read_bytes()==data for p in
                            [AREA/key,AREA/'prior'/key]),'source has changed: '+name)
        log=z.read('expected.log').decode()
        require('Corrupted proof rejected' in log and
                f'Replayed {decls} declarations, {proofs} theorems, {extra} additional recursors at trust level zero' in log,kind)
        edges=json.loads(gzip.decompress(z.read('edges.json.gz')))
        names={n for n,k,refs in edges}
        require(len(edges)==len(names)==decls and sum(k=='theorem' for n,k,r in edges)==proofs,'totals')
        for n,k,refs in edges:
            require(k in ('theorem','definition','inductive','recursor','constructor'),k)
            require(not n.startswith(('Mathlib.','Drk.')) and set(refs)<=names,n)
            require(db[n][1]==k and sorted(db[n][3])==sorted(refs),n+' differs in predecessor ledger')
        print(kind,decls,'saved declarations,',sources,'source files matched')
        return names

def closure(db,n):
    seen=set()
    todo=[n]
    while todo:
        x=todo.pop()
        if x in seen:
            continue
        seen.add(x)
        require(db[x][1] in ('theorem','definition','inductive','recursor','constructor'),x)
        todo.extend(db[x][3])
    return seen

def check(db,types,raw,full):
    require(raw < full,'archives are not nested')
    require(closure(db,NS+'rax_raw')==raw,'wrong root for the uniqueness proof')
    require(closure(db,NS+'rax_readings')<=full,'missing paired reading evidence')
    _,steps=routes(db,types)
    for a,b,n,d in [('ContactInput.datum','phase','op_prior','mpr'),('phase','rows','rw_joint','mp.1')]:
        require((a,b,db[NS+n][0],NS+n,d) in steps,'missing datum implication')
    for x in ('rows','observe','datum'):
        require(not any(t.startswith('Concise.') and t!=INPUT+x for t in closure(db,INPUT+x)),x)
    require({NS+n for n in ('rax_rigid','rax_exists','rax_literal')}<=raw,'missing uniqueness proof')
    excluded={NS+n for n in ('ac_shift','ac_compact','ac_partner','rax_formula','rax_degree',
                             'rd_height','rgc_eval','rgc_partner','rd_terminal')}
    require(not raw&excluded and excluded<=full,'a formula or degree test entered uniqueness')
    require({NS+n for n in ('rax_formula','rax_degree','rax_literal','rax_counter','rd_terminal_iff')}<=full,
            'missing equation or competing-exponent check')
    rows=[('name','outer_binders','prop_binders','prop_heads','reachable_declarations','axiom_declarations',
           'uses_compact_or_partner_definition','uses_power_comparison')]
    for short in ('sgl_exists','rax_model','op_prior','rw_joint','rw_comparison','rax_input',
                  'rax_raw','rax_readings','rax_selection','rax_joint','rax_rigidity','rax_formula',
                  'rax_degree','rd_terminal_iff','rax_counter','rax_same_mark','an_from_rows','rd_from_rows'):
        n=NS+short
        args,results=types[n]
        props=[h for _,pr,h,_ in args if pr]
        if short in ('sgl_exists','rax_model'):
            require(not args,short+' is not closed')
        if short in ('rax_raw','rax_readings','rax_selection','rax_joint','rax_rigidity','an_from_rows','rd_from_rows'):
            require(props==[INPUT+'rows'],short+' requires another premise')
        if short=='rax_readings':
            require({INPUT+'observe',NS+'ac_compact',NS+'ac_partner',NS+'rd_terminal'}<=set(results),short)
        group=closure(db,n)
        def has(*keys):
            return 'yes' if any(NS+t in group for t in keys) else 'no'
        rows.append((short,len(args),len(props),','.join(t.split('.')[-1] for t in props) or '-',
                     len(group),0,has('ac_compact','ac_partner'),has('rgc_eval','rgc_partner')))
    return rows

def main():
    require(sys.argv[1:] in ([],['--refresh']),'use --refresh or no arguments')
    db,types=ledger()
    rows=check(db,types,verify_saved('Rigidity',db),verify_saved('Recovery',db))
    data=''.join('\t'.join(map(str,r))+'\n' for r in rows)
    out=HERE/'selection.tsv'
    if '--refresh' in sys.argv:
        out.write_text(data)
    require(out.read_text()==data,'stale selection report')
    print('Checked archived evidence only. Uniqueness precedes formula identification.')
    print('rax_raw and rax_readings each take just rows Q. The datum supplies it via op_prior and rw_joint.')

if __name__=='__main__':
    main()
