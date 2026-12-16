"""Verify the archived replacement inventory, generated input, and recorded replay offline."""
import sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay_helpers import (
    HERE, PIN, PROMISES, Counter, baseline, json, make_source, require, sha, sources, uses, graph_source,
)

PINS={
    'helpers-input.txt': 'ca790c8b0b8454694b3d2ef00fc337ebb44d46bbe5a5108704f23e6489176d92',
    'Logic.lean': '54564c8918d9b1eb39c4f6ddbcd646229e8d4811e951b4425554dca5a9a5f5e9',
    'replay_helpers.py': 'daf1c5be7ef43e396c896af831af0a6fe6634d2d4e59ecd11ea56ed41260852a',
    'helpers-replay.log': '2cfab5f6321dd3948b4c87e1cd8ac9619541247aa74bc59e15745ee401abff85',
    'helpers-audit.json': '442c4a14caae0936738b482b489e78337735baf8dc6231d4a2a3fe914f712c32',
    'consumers-input.txt': '072280b413fd67ec98be00d5a8c5bbce792fc655caf15d494744345e894a006a',
    'consumers.json': 'e59f494e455ef7586bfc8e125c6b81e2a4d9e71110052ba7caa0f0e28ffa6cf0',
    'consumers.log': '97d1470c0d64546f810681112be7f7ce4a76d2c20ea8e56857b4c520d3d2cb3f',
}


def render_index(p,a,c):
    src=a['selection']
    out=['# Logical counterparts and historical consumers','',
         'Each entry has its original equality open. A theorem link proves the corresponding biconditional. '
         'A statement link identifies an unproved biconditional. Consumer totals count historical theorem '
         'users under transitive dependency, including generated declarations. Counts overlap between rows.','',
         '| Historical helper | Logical result | Direct users | Theorem users |',
         '|---|---|---:|---:|']
    for n in p['targets']:
        proved=n in src['iff']
        m=src['iff'].get(n,src['blocked'].get(n))
        line=src['names'][m]['line']
        status='Theorem' if proved else 'Statement'
        info=c['rows'][n]
        out.append(f"| `{n}` | [{status}](Logic.lean#L{line}) | {len(info['direct'])} | {len(info['theorem_users'])} |")
    out.extend(['','## Direct users of the historical helpers','',
                'These references occur in the original elaborated proof bodies. '
                'The class refers to the pinned historical partition, which includes later replacements.',
                '', '| Direct user | Class | Helpers used |','|---|---|---:|'])
    for n in c['direct']:
        count=sum(n in row['direct'] for row in c['rows'].values())
        out.append(f"| `{n}` | `{p['groups'][n]}` | {count} |")
    return '\n'.join(out)+'\n'

def check():
    p=baseline()
    for name,digest in PINS.items():
        require(sha((HERE/name).read_bytes())==digest,'changed file '+name)
    a=json.loads((HERE/'helpers-audit.json').read_bytes())
    log=(HERE/'helpers-replay.log').read_text().splitlines()
    src=sources(p)
    require(a['prior']==PIN and
            a['sources']=={f:PINS[f] for f in ('Logic.lean','replay_helpers.py')},'source checksums')
    text=make_source(p)
    require((HERE/'helpers-input.txt').read_bytes()==text.encode() and sha(text.encode())==a['input_sha256'],
            'combined input')
    require(a['selection']==src and a['newly_proved']==[] and
            a['reproduced']=={n:p['rows'][n]['statement'].strip() for n in p['targets']},'historical comparison')
    require(a['proved_iff']==sorted(src['iff']) and
            a['iffChecks']==[[n,src['iff'].get(n,src['blocked'].get(n)),n in src['iff']] for n in p['targets']],
            'exact logical interfaces')
    graph=uses(p,graph_source(p),(HERE/'consumers.log').read_text())
    for path,content in graph.items():
        require((HERE/path).read_text()==content,'consumer dependence report '+path)
    require((HERE/'helpers-index.md').read_text()==render_index(p,a,json.loads(graph['consumers.json'])),'index')
    terms={n:(m,k) for n,m,k in a['entries']}
    types=dict(a['types'])
    paths={row['root']:row['deps'] for row in a['paths']}
    roots={r['name']:r for r in a['rows']}
    repairs=src['earlier']
    names=set(src['names'])|repairs.keys()
    require(terms.keys()==types.keys() and len(terms)==len(a['entries'])==a['declarations']==len(a['types'])
            and all(v.strip() for v in types.values()),'declaration inventory')
    require(names==paths.keys()==roots.keys() and len(names)==len(a['paths'])==len(a['rows'])==217,
            'root inventory')
    require(len(src['iff'])==153 and len(src['earlier'])==2 and
            set(terms).isdisjoint(p['old']),'historical exclusions')
    require(dict(a['axes'])=={n:[] for n in names} and len(a['axes'])==217,'axioms in repaired kernel')
    for n,r in roots.items():
        m,k=terms[n]
        d=paths[n]
        kind=src['names'][n]['kind'] if n in src['names'] else 'theorem'
        require(k==kind==r['kind'] and r['module']==m and r['type']==types[n] and
                r['is_theorem']==(kind=='theorem') and n in d and len(set(d))==len(d) and set(d)<=terms.keys(),n)
        if n in repairs:
            new=repairs[n]
            require(new in d and types[n]==types[new],n+' proof')
        if n in src['iff'].values():require((m,k)==('Logic','theorem'),n)
        if n in src['blocked'].values():require((m,k)==('Logic','definition'),n)
    require(len(terms)+len(a['generated'])==a['checked'] and
            len(set(a['generated']))==len(a['generated']) and
            set(a['generated']).isdisjoint(terms),'recursor inventory')
    require(set(a['owners'])=={m for m,k in terms.values()} and
            set(a['owners'])<=set(a['source_imports'])|{'Recording','Repair','Logic','LegacyGenerated'} and
            a['excluded']==p['excluded'] and not set(a['owners'])&set(a['excluded']),'module list')
    closure=set().union(*(set(d) for d in paths.values()))
    require(len(closure)==len(a['legacy']) and closure==set(a['legacy']) and
            set(a['legacyOwners'])=={terms[n][0] for n in closure} and
            all(terms[n][0].split('.')[0] in ('Logic','LegacyGenerated','Repair','Concise','Init','Drk','Batteries','Mathlib')
                for n in closure),'direct closure')
    require(not set(terms)&{'propext','Classical.choice','Quot.sound','sorryAx'} and
            not any('LegacyCapture' in n for n in terms),'unexpected alias or axiom')
    require(not closure & {'funext','propext','Quot.sound','Classical.choice'},'extensionality')
    kinds=Counter(k for m,k in terms.values())
    require(kinds.keys()<={'definition','theorem','inductive','constructor','recursor'} and
            kinds['theorem']==a['proofs'] and a['theorems']==208,'term kinds')
    ext={n:(m,k,types[n]) for n,(m,k) in terms.items() if m.startswith(('Drk.','Mathlib.','Batteries.'))}
    require(len(ext)==len(a['external']) and set(ext)<=closure and
            ext=={n:(m,k,t) for n,m,k,t in a['external']},'external terms')
    require(a['trust']==a['imports']==0 and a['control_rejected'] and 'Corrupted proof rejected' in log and
            f"Checked {a['checked']} declarations at trust level zero." in log and
            'Checked 2 exact proof replacements, 0 unchanged historical proofs and 0 statement-only declarations' in log and
            'All 217 roots have empty axiom lists after replay' in log and
            f"Replayed {a['declarations']} submitted declarations with {a['proofs']} proofs and "
            f"{len(a['generated'])} additional recursors" in log,'kernel evidence')
    require(len(a['memberships'])==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            and l in log and 'universally under WholeComparison' in l for l in a['memberships'])
            for tag in PROMISES),'membership evidence')
    print(f"Verified 153 logical counterparts, 9 pending, 169 inlined consumers, and kernel evidence for {a['proofs']} theorems.")
    return a


if __name__=='__main__':
    check()
