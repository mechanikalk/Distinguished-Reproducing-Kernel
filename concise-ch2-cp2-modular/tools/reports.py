"""Reconcile all kernel signatures and proof edges with the named proof chapters."""
from collections import Counter
import gzip
import json
from .layout import layout
from .plan import ALIAS, ROOT, dependency_closure, need, sha

OUT=ROOT/'verification'
DATUM='Concise.ContactInput.datum'


def analyze(data, roots, groups):
    rows, records, runs, extra, copies = data
    edges={n:set(ds) for n,k,s,ds,typ in rows}
    kinds={n:k for n,k,s,ds,typ in rows}
    args={n:a for n,a,tail in records}
    thms=set(args)
    need(len(edges)==len(rows) and all(ds <= edges.keys() for ds in edges.values()), 'availability')
    need(set(kinds.values()) <= {'theorem','definition','inductive','constructor','recursor'},'kind')
    need(all(not n.startswith(('Drk','Mathlib','sorryAx','Classical.choice','propext','Quot.')) for n in edges),'forbidden')
    need(thms=={n for n,k in kinds.items() if k=='theorem'} and len(thms)==copies==len(records),'recording coverage')
    need(set(roots)<=edges.keys(), 'missing public root')
    need(dependency_closure(edges,roots)==edges.keys(), 'reachable terms')
    need(all(set(ds)<=edges[n] for n,k,s,refs,ds in rows), 'missing type dependency')
    C=lambda n: dependency_closure(edges,[ALIAS+n])
    forbidden={DATUM,ALIAS+'rax_solution',ALIAS.removesuffix('Joint.')+'DistinctAxis'}
    need(forbidden<=edges.keys(),'unknown exclusion name')
    need(not C('hs_shared') & forbidden, 'stored conclusion in shared proposition')
    need({ALIAS+'hs_rebuild',ALIAS+'am_mul',ALIAS+'hs_read',ALIAS+'hp_line',
          'Concise.ContactInput.observe'} <= C('hs_shared'),'lost a common requirement')
    need(not C('hs_shared_recover') & {DATUM,ALIAS+'hs_at_pair',ALIAS+'hs_exact_repeat',
          ALIAS+'hs_exact_criterion'},'recovery uses forward proof or original sentence')
    need({ALIAS+'hs_shared_entry',ALIAS+'rax_formula'} <= C('hs_shared_recover'),'recovery changed')
    for name in ('hs_direct_entry','hs_direct_datum','hs_fold_exists','hs_shared_model','hs_response_exists','hs_separated_entry'):
        need(args[ALIAS+name]==[],name+' takes parameters')
    for name in ('hs_single_entry_iff','hs_shared_iff','hs_fold_iff','hs_response_iff'):
        need([(a[1],a[2]) for a in args[ALIAS+name]]==[(False,'sort'),(False,'forall')],name)
    need([a[2] for a in args[ALIAS+'hs_shared_recover'] if a[1]]==[ALIAS+'hs_shared'],'recovery premises')
    need({ALIAS+'hs_member_rule',ALIAS+'hs_direct_entry',ALIAS+'hs_fold_iff',
          ALIAS+'hs_shared_recover'}<=C('hs_fold_exists'),'joint example')
    need(not C('hs_direct_entry') & {DATUM,ALIAS+'hs_report',ALIAS+'sgl_exists',
          ALIAS+'hs_shared',ALIAS+'hs_exact_geometry_entry'},'model assumed return')
    need({ALIAS+'hs_model_base',ALIAS+'hs_frame_support',ALIAS+'hs_constructed_closure'}
          <= C('hs_direct_entry'),'missing frame')
    need({ALIAS+'pure_record',ALIAS+'pure_chain'} <= C('hs_member') and
         ALIAS.removesuffix('Joint.')+'VerifiedBit' in C('hs_member'),'membership scope')
    state = ALIAS.removesuffix('Joint.')
    profile = ALIAS.split('OrbitPlane.')[0]
    trial = {state+'Trial',state+'FullReply'}
    need(not C('hs_course') & (forbidden | {ALIAS+'hs_shared',ALIAS+'hs_ongoing',
          profile+'Seed.Agree',state+'WholeComparison',profile+'Direction.Thin'}),'history assumes return')
    need(trial | {ALIAS+'pure_chain',ALIAS+'hs_dual','Concise.ContactInput.observe'}
          <= C('hs_course'),'incomplete history')
    need(not C('hs_response') & forbidden,'stored solution in response')
    need({ALIAS+'hs_ongoing',ALIAS+'hs_member',ALIAS+'ir_carry',profile+'Bridge',
          state+'WholeComparison'} <= C('hs_response'),'missing response condition')
    need({ALIAS+'hs_member_read',ALIAS+'hs_shared_recover',ALIAS+'hs_course_read',
          ALIAS+'hs_row_pull'} <= C('hs_endpoint_recover'),'incomplete endpoint recovery')
    need(not C('hs_endpoint_recover') & {DATUM,ALIAS+'hs_at_pair',ALIAS+'hs_exact_criterion',
          ALIAS+'hs_occupied',ALIAS+'hs_course_exact',ALIAS+'hs_compact_replies',
          ALIAS+'hs_course_continue',ALIAS+'hs_response_iff'},'endpoint assumes forward proof')
    need({ALIAS+'hs_response_iff',ALIAS+'hs_later',ALIAS+'hs_separated_entry',
          ALIAS+'hs_occupied',ALIAS+'hs_trial_unit',state+'datum_full'} <= C('hs_response_exists'),
          'incomplete response model')
    scopes={label:dependency_closure(edges,ns) for label,ns in groups.items()}
    need(len(scopes)==len(runs) and set(scopes)=={r[0] for r in runs},'replay profiles')
    need(not ((scopes['arithmetic'] & scopes['geometry']) - scopes['selection']), 'new shared law')
    need(not scopes['geometry'] & {ALIAS+'hs_exact_bit_operations', ALIAS+'hs_exact_verified'}, 'geometry uses bit operations')
    need(not scopes['arithmetic'] & {ALIAS+'hs_read', ALIAS+'hp_line'}, 'arithmetic needs measurements')
    for name in ('equivalence','single_entry','selection','arithmetic','geometry','response',
                 'occupied_rows','comparison','history','endpoint_recovery'):
        need(not scopes[name] & {ALIAS+'hs_direct_entry',ALIAS+'hs_constructed_closure',ALIAS+'hs_separated_entry'},
             'universal proof depends on a model')
    summary=['profile\tdeclarations\ttheorems\tgenerated_recursors\tentry']
    for label,total,proofs,recs in runs:
        need((total,proofs)==(len(scopes[label]),len(thms & scopes[label])),label)
        summary.append(f'{label}\t{total}\t{proofs}\t{recs}\t'+' '.join(n.removeprefix(ALIAS) for n in groups[label]))
    summary.append(f'union\t{len(rows)}\t{len(thms)}\t{extra}\tall {len(roots)} roots')
    inputs={n:part for part,n in (ln.split('\t') for ln in (ROOT/'support/inputs.tsv').read_text().splitlines())}
    need(inputs.keys()<=edges.keys(),'unused archived terms')
    root_set=set(roots)
    index={n:i for i,n in enumerate(sorted(edges),1)}
    ledger=['id\tname\tkind\troot\tsupplier\tbinders\tpremises\tproposition_binders\tprofiles\tdirect_ids']
    for n,i in index.items():
        a=args.get(n,[])
        props=[str(j)+':'+x[0]+':'+x[2].split('.')[-1] for j,x in enumerate(a,1) if x[1]]
        labels=','.join(k for k,part in scopes.items() if n in part)
        upstream=','.join(str(index[x]) for x in sorted(edges[n]))
        supplier='prior/'+inputs[n] if n in inputs else ('source' if n in root_set else 'generated')
        ledger.append('\t'.join(map(str,(i,n,kinds[n],int(n in root_set),supplier,
                      len(a) if n in thms else '-',len(props) if n in thms else '-',','.join(props) or '-',
                      labels or '-',upstream or '-'))))
    counts={'declarations':len(edges),'recorded_theorems':copies,'extra_recursors':extra,
            'kinds':dict(Counter(kinds.values())),'archived':len(inputs),'roots':len(roots),
            'no_binders':sum(not a for a in args.values()),
            'with_premises':sum(any(x[1] for x in a) for a in args.values()),
            'premise_count':sum(x[1] for a in args.values() for x in a)}
    return counts, '\n'.join(summary)+'\n', '\n'.join(ledger)+'\n'


def save(raw, roots, groups, refresh=False):
    counts, summary, ledger=analyze(json.loads(raw),roots,groups)
    counts['ledger_sha256']=sha(raw)
    counts['files']={p.relative_to(ROOT).as_posix():sha(p.read_bytes()) for p in
                     [*sorted(ROOT.glob('*.lean')),ROOT/'tools/Audit.lean',
                      ROOT/'check.py',ROOT/'tools/reports.py',ROOT/'tools/layout.py',ROOT/'tools/lean_guard.py',ROOT/'tools/plan.py',
                      ROOT/'source-map.tsv',ROOT/'support/terms.gz',ROOT/'support/inputs.tsv']}
    text={'totals.json':json.dumps(counts,sort_keys=True,indent=2)+'\n','profiles.tsv':summary,'inventory.tsv':ledger}
    text.update(layout(json.loads(raw),roots,groups))
    if refresh:
        OUT.mkdir(exist_ok=True)
        (OUT/'kernel.json.gz').write_bytes(gzip.compress(raw,compresslevel=6,mtime=0))
        for filename,content in text.items():
            (OUT/filename).write_text(content)
    need(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'different kernel ledger')
    for filename,content in text.items():
        need((OUT/filename).read_text()==content,'stale '+filename)
    print('Verified inventory of',counts['declarations'],'declarations with',counts['premise_count'],'proposition binders.')
