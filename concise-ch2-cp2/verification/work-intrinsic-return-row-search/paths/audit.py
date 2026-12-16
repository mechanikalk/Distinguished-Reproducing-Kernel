"""Read-only audit of project sources and saved proof data. Never invokes Lean.
Run normally to compare the reports, --refresh to save them, or --find NAME ...
to inspect occurrences (fully qualified identifiers in the archive are retained).
"""
import argparse
from collections import Counter, defaultdict, deque
import csv
import gzip
import hashlib
import json
from pathlib import Path
import os
import re
import sys

HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent
SAVED = SEARCH.parent / 'work-intrinsic-return-row-orbit'
BASE = SEARCH.parents[1]
sys.path.insert(0, str(SEARCH / 'signed'))
import check as signed

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def ledger():
    sums = (SAVED/'SHA256SUMS').read_bytes()
    require(sha(sums) == '7accbc4ca9798c817430581ba783bb2310b153a5c5348efef7985a97eca70b81',
            'review the new predecessor before accepting a different manifest')
    pins = dict(line.split('  ', 1)[::-1] for line in sums.decode().splitlines())
    for name in ['audit.json.gz','binders.json.gz','independent.log','proof-index.tsv']:
        require(sha((SAVED/name).read_bytes()) == pins[name], name)
    def read(name):
        with gzip.open(SAVED/(name+'.json.gz')) as f:
            return json.load(f)
    archive = read('audit')
    entries = {n:(m,k,' '.join(s.split()),refs) for n,m,k,s,refs in archive['entries']}
    require(len(entries)==len(archive['entries']), 'duplicate archived name')
    for n,(_,_,_,refs) in entries.items():
        require(all(r in entries for r in refs), n+' unresolved archive dependency')
    types = {n:(args,res) for n,args,res in read('binders')}
    require(set(types)==set(archive['members'])=={n for n in entries if entries[n][1]=='theorem'},
            'mismatch between saved theorem and binder inventories')
    with (SAVED/'proof-index.tsv').open() as f:
        idx = {r['name']:(r['module'],r['kind']) for r in csv.DictReader(f,delimiter='\t')}
    require(idx=={n:v[:2] for n,v in entries.items()},'ledger mismatch')
    return entries, types

# Only simple closed predicates on the SAME Q are eligible for automatic paths.
# Do not erase conditions, change marks, or treat a definition as an implication.
PREFIX = '∀ {X : Type} {Q : X → X → Prop}, '
NAME = r"[A-Za-z_][\w'.]*"
def atom(s,entries):
    if s.startswith('(∃ ') and s.endswith(')'):
        s = s[1:-1]
    m = re.fullmatch(r'(?:(?:∃ )([A-Za-z ]+), )?('+NAME+r') Q((?: [A-Za-z])+)?',s)
    if not m:
        return
    bind, name, args = m.groups()
    if name not in entries or entries[name][1]!='definition':
        return
    variables=(bind or '').split()
    if (args or '').split()!=variables or len(set(variables))!=len(variables) or {'Q','X'} & set(variables):
        return
    return ('∃ ' if bind else '') + name

def routes(entries,types):
    graph=defaultdict(list)
    def edge(a,b,n,way):
        graph[a].append((b,n,way))
    for n in types:
        s=entries[n][2]
        if not s.startswith(PREFIX):
            continue
        s=s[len(PREFIX):]
        parts=re.fullmatch(r'(.+?) (↔|→) (.+)',s)
        if not parts:
            continue
        lhs,op,rhs=parts.groups()
        a=atom(lhs,entries)
        if not a:
            continue
        b=atom(rhs,entries)
        if b:
            edge(a,b,n,'mp' if op=='↔' else 'apply')
            if op=='↔':
                edge(b,a,n,'mpr')
        elif not rhs.startswith('∃ ') and ' ∧ ' in rhs:
            # Project an actual conjunction only, never a disjunction or implication.
            first,rest=rhs.split(' ∧ ',1)
            b,c=atom(first,entries),atom(rest,entries)
            if b and c:
                for dest,i in [(b,1),(c,2)]:
                    edge(a,dest,n,('mp.' if op=='↔' else 'apply.')+str(i))
    names={x for a,steps in graph.items() for x in [a]+[v[0] for v in steps]}
    def short(x):
        if x in {'Concise.ReturnInput.datum','Concise.ContactInput.datum'}:
            return x[len('Concise.'):]
        return ('∃ ' if x.startswith('∃ ') else '')+x.split('.')[-1]
    require(len({short(x) for x in names})==len(names),'ambiguous display labels')
    table=[('source_Q','target_Q','step_count','steps_in_order')]
    seen_pairs=set()
    for a in sorted(graph):
        seen={a}
        todo=deque([(a,[])])
        while todo:
            x,path=todo.popleft()
            for b,n,way in sorted(graph.get(x,())):
                if b in seen:
                    continue
                seen.add(b)
                p=path+[n.split('.')[-1]+'.'+way]
                todo.append((b,p))
                seen_pairs.add((short(a),short(b)))
                table.append((short(a),short(b),len(p),' '.join(p)))
    for a in ['ContactInput.datum','phase','squares','edgeReturn','transverse','unscaled',
              '∃ rax_solution','∃ rf_solution','∃ au_solution']:
        require((a,'rows') in seen_pairs,'missing path '+a+' -> rows')
    require(('ReturnInput.datum','ContactInput.datum') in seen_pairs and ('ContactInput.datum','ReturnInput.datum') in seen_pairs,
            'the two datum definitions need an actual equivalence')
    require(('rows','ContactInput.datum') not in seen_pairs,'check rax_model before reversing rw_joint')
    direct=[('source_Q','target_Q','module','full_theorem','direction')]
    for a in sorted(graph):
        for b,n,direction in sorted(graph[a]):
            direct.append((short(a),short(b),entries[n][0],n,direction))
    return table,direct

def signature_index(entries,types,find):
    inputs=defaultdict(set)
    heads=Counter()
    targets=defaultdict(set)
    counts=Counter()
    for n,(args,result) in types.items():
        inputs_here=set()
        for x,prop,head,refs in args:
            if prop:
                counts['proposition arguments']+=1
                heads[head]+=1
                inputs_here.update(refs)
        for dep in inputs_here:
            inputs[dep].add(n)
        for dep in result:
            targets[dep].add(n)
        counts['theorems with a proposition argument']+=any(a[1] for a in args)
        counts['theorems with no outer binders']+=not args
        # Both sides of ↔ and nested antecedents are in the result list.
        # A hit is a reason to inspect the statement, never a discharge.
        if find:
            def matches(candidates):
                return {q for q in find if any(t==q or t.endswith('.'+q) for t in candidates)}
            res_hits=matches(result)
            if res_hits==find:
                print('result mention',entries[n][0],n,entries[n][2],sep='\t')
            elif res_hits and (find-res_hits)<=matches(inputs_here):
                print('argument and result',entries[n][0],n,entries[n][2],sep='\t')
    index=[('symbol','outer_prop_head_count','theorems_using_in_prop_args',
            'theorems_mentioning_in_result','result_without_same_symbol_in_prop_args')]
    for a in sorted(set(inputs)|set(targets)|set(heads)):
        index.append((a,heads[a],len(inputs[a]),len(targets[a]),len(targets[a]-inputs[a])))
    return index,counts

def proofs(entries,types):
    # Trace the recorded edges, not just text mentions. The closure contains
    # type dependencies as well as proof terms. This is NOT a premise list.
    focus='''op_prior rw_joint rw_literal ce_rows ixc_iff un_iff rax_input rax_recover un_support
             rw_pointed rax_model an_from_rows an_group an_swap an_left an_distinct an_quarter
             ah_reverse ah_arithmetic ah_geometry am_total am_inverse rd_from_rows rd_three
             rd_no_four rt_periods ixc_operators op_recovery rw_outside ra_origin ra_local ag_classify
             ac_total ac_unit ac_move rs_reflect ap_zero ap_null joint_degree_minus pure_axis_pair
             radial_row_pin pure_axis_reflect pmv_fixed pure_frame pure_law_iff mi_quarter_full
             sy_table_iff sgl_previous ent_exists sgl_exists mg_from_input mg_sides_spine ent_full rax_joint positive_cycle_iff script_sign_classify
             script_sign_squares_iff ordered_cycle_products cl_real cl_skew trs_fresh'''.split()
    ids=defaultdict(list)
    for n in entries:
        ids[n.split('.')[-1]].append(n)
    rows=[('theorem','module','outer_prop_binders','archive_closure','closure_theorems','direct_theorems')]
    for alias in focus:
        require(len(ids[alias])==1,(alias,ids[alias]))
        n,=ids[alias]
        todo=[n]
        seen=set()
        while todo:
            x=todo.pop()
            if x not in seen:
                seen.add(x)
                todo.extend(entries[x][3])
        args,_=types[n]
        markers=[v+':'+h.split('.')[-1] for v,pr,h,_ in args if pr]
        direct=sorted(t.split('.')[-1] for t in entries[n][3] if t in types)
        rows.append((alias,entries[n][0],' '.join(markers),len(seen),len(seen&types.keys()),' '.join(direct)))
    return rows

# A lexical fallback for source-only declarations, renamed modules and snapshots.
# Include all matches in proof bodies as well. This deliberately over-approximates.
DECL=re.compile(rb"(?m)^[ \t]*(?:@\[[^\n]*?\][ \t]+)?(?:(?:private|public|protected|noncomputable|unsafe|partial|meta|local|scoped)[ \t]+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance|example|axiom|opaque)[ \t]+([^ \t\r\n:({\[]+)")
def source_scan(table,find):
    active={v[1] for v in table.values()}
    # Paths relative to the copy, never external symlinks or generated build trees.
    files=defaultdict(list)
    for root,dirs,names in os.walk(BASE):
        dirs[:]=sorted(d for d in dirs if d not in {'.git','.lake','.venv','__pycache__','node_modules'})
        for name in sorted(names):
            if not name.endswith(('.lean','.inc','.lean.template','.lean.txt')):
                continue
            p=Path(root)/name
            require(not p.is_symlink(),str(p))
            files[sha(p.read_bytes())].append(p.relative_to(BASE).as_posix())
    require(active<=files.keys(),'not all imports scanned')
    manifest=[('scope','paths','unique_bodies','declaration_matches','theorem_or_lemma_matches','path_and_content_sha256')]
    counts=defaultdict(Counter)
    digests=defaultdict(hashlib.sha256)
    watch = ('hs_rectangle hs_interchange cor_roots hs_axis_closure cl_full sy_table hs_mate hs_dual '
             'mi_quarter rw_at rw_marked rax_solution ContactInput.rows ContactInput.datum '
             'ReturnInput.datum rd_cut PeriodFour hs_exact_quarter am_mul ContactInput.observe rax_observe rax_formula rax_degree rax_raw rax_readings').split()
    watch_re = re.compile(rb"(?<![\w'])(" + b'|'.join(re.escape(t.encode()) for t in watch)+rb")(?![\w'])")
    mentions=defaultdict(Counter)
    overlaps=set()
    find_re=[re.compile(rb'(?<![\w\'])'+re.escape(t.encode())+rb'(?![\w\'])') for t in sorted(find)]
    for h,aliases in sorted(files.items()):
        aliases.sort(key=lambda p:(not p.endswith('.lean'),len(p),p))
        rep=aliases[0]
        key='fragment' if not rep.endswith('.lean') else ('signed_imports' if h in active else 'outside_imports')
        data=(BASE/rep).read_bytes()
        require(sha(data)==h,'source drift '+rep)
        c=counts[key]
        c['paths']+=len(aliases)
        c['bodies']+=1
        for p in aliases:
            digests[key].update((h+' '+p+'\n').encode())
        matches=list(DECL.finditer(data))
        c['declarations']+=len(matches)
        c['theorems']+=sum(m[1] in (b'theorem',b'lemma') for m in matches)
        if watch_re.search(data):
            end=len(data)
            for m in reversed(matches):
                hit={z[1].decode() for z in watch_re.finditer(data,m.start(),end)}
                for t in hit:
                    mentions[t][key]+=1
                if hit and ((len(hit)>=2 and hit & {'hs_rectangle','ContactInput.datum',
                        'ReturnInput.datum','mi_quarter','cor_roots','ContactInput.rows','rd_cut','ContactInput.observe','rax_degree'})
                        or 'hs_rectangle' in hit):
                    overlaps.add((key,rep,data.count(b'\n',0,m.start())+1,m[2].decode(),' '.join(sorted(hit))))
                end=m.start()
        if find and all(t.encode() in data for t in find) and all(q.search(data) for q in find_re):
            end=len(data)
            for m in reversed(matches):
                if all(q.search(data,m.start(),end) for q in find_re):
                    pos=rep+':'+str(data.count(b'\n',0,m.start())+1)
                    print('source occurrence',key,pos,m[2].decode(),len(aliases),'paths',sep='\t')
                end=m.start()
    for key,c in sorted(counts.items()):
        manifest.append((key,c['paths'],c['bodies'],c['declarations'],c['theorems'],digests[key].hexdigest()))
    by_term=[('identifier','signed_import_declarations','outside_import_declarations','fragments')]
    for t in sorted(watch):
        by_term.append((t,mentions[t]['signed_imports'],mentions[t]['outside_imports'],mentions[t]['fragment']))
    return manifest,by_term,[('scope','representative_path','line','name','text_occurrences')]+sorted(overlaps)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--find',nargs='+',metavar='IDENTIFIER')
    group.add_argument('--refresh',action='store_true')
    args=parser.parse_args()
    find=set(args.find or [])
    entries,types=ledger()
    routes_found,edges=routes(entries,types)
    sig,counts=signature_index(entries,types,find)
    focus=proofs(entries,types)
    table=signed.graph([p.stem for p in (SEARCH/'signed').glob('*.lean')])
    cover,by_term,mixed=source_scan(table,find)
    print('Saved declarations',len(entries),'theorems',len(types),dict(counts))
    print('Source imports',len(table),'archived non-Init modules outside imports',
          len({m for m,k,s,d in entries.values() if not m.startswith('Init.')}-table.keys()))
    for r in cover[1:]:
        print(*r[:-1])
    print(len(routes_found)-1,'simple paths,',len(focus)-1,'selected dependency closures,',
          len(sig)-1,'symbols in the binder/result index')
    if find:
        return
    for name,rows in [('coverage',cover),('source-counts',by_term),('mixed',mixed),('routes',routes_found),('steps',edges),('symbols',sig),('proofs',focus)]:
        content=''.join('\t'.join(map(str,row))+'\n' for row in rows)
        dest=HERE/(name+'.tsv')
        if args.refresh:
            dest.write_text(content)
        require(dest.read_text()==content,'stale '+name+' report')
    print('Reports match sources and archived data. No Lean process started.')

if __name__=='__main__':
    main()
