"""Offline verification of the support repairs and their precise historical scope."""
from replay_arith import *

PINS = {
    "arith-audit.json": "bd17ae848cafdb617ba4157421c414f7b2c390fc4c30cd0b73e5b46cbf1fc412",
    "arith-index.md": "ec963d8af894467e8c6e903971b49777a8864b8f37d13b706a5ffe1ff9ca823a",
    "arith-input.txt": "d79c0ecef839a4e293387226025d3bafa16237eae0befd8db20a453101b3e431",
    "arith-replay.log": "2848eabf9a52f272fadb7721e03e59efb858c0c47664bd6711204960e74b2b25"
}
SIZES = {"helper": 146, "supported": 362, "roots": 339, "fixes": 150, "table": 6911, "kernel": 7114, "theorems": 4589}
GROUPS = {'proved':63, 'residual':8, 'matrix':2, 'multiset':16, 'both':282, 'binary':8, 'unary':7}

def index(s,d,p):
    new=set(s['groups']['proved'])
    rows=['# Rational arithmetic and historical recovery','',
        'The [kernel report](arith-audit.json) records each root type, level-sensitive replacement '
        'checks, declarations and residual proof dependencies. The arithmetic lemmas and support '
        'repairs carry no credit toward the count of 63 recovered historical theorems.','']
    for title,ns in [('Newly recovered original theorems',sorted(new)),
                     ('Previously unresolved common rational obligations',p['previous']['common_remaining']),
                     ('Other shared obligations',sorted(set(s['common'])-set(p['previous']['common_remaining']))),
                     ('Further checked obligations',sorted(set(s['helper'])-set(s['common']))),
                     ('Further checked declarations',sorted(set(s['supported'])-set(s['helper'])-new))]:
        rows+=['## '+title,'','| Historical declaration | Kind | Checked body |','|---|---|---|']
        for n in ns:
            fix=s['fixes'].get(n)
            kind='theorem' if n in new else d[n][0]
            rows.append('| '+chr(96)+n+chr(96)+' | '+kind+' | '+
                (chr(96)+fix+chr(96) if fix else 'Original')+' |')
        rows+=['']
    for k,t in [('residual','Statements with cleared type dependencies and open proofs'),
                ('matrix','Matrix statements requiring the generic equivalence projection proof'),
                ('multiset','Finite set and multiset dependencies'),
                ('unary','Unary quotient compatibility'),
                ('binary','Binary quotient compatibility'),
                ('both','Both quotient compatibility statements')]:
        ns=s['groups'][k]
        rows+=['## '+t+' ('+str(len(ns))+')','']
        rows+=['- '+chr(96)+n+chr(96) for n in ns]
        rows+=['']
    return '\n'.join(rows)+'\n'

def check():
    for f,h in PINS.items(): require(sha((HERE/f).read_bytes())==h,'changed file '+f)
    p=baseline()
    d,r=graph(p)
    s=plan(p,d,r)
    text=source(p,s)
    s.pop('body')
    a=json.loads((HERE/'arith-audit.json').read_bytes())
    require(a['archive']==PIN and a['sources']=={f:sha((HERE/f).read_bytes())
            for f in (*FILES,'archive.py','replay_arith.py')},'source checksums')
    old=p['previous']
    new=set(s['groups']['proved'])
    require(a['selection']==s and a['newly_proved']==sorted(new) and
        {k:len(v) for k,v in s['groups'].items()}==GROUPS and
        sorted(n for ns in s['groups'].values() for n in ns)==sorted(p['reach']['frontier']) and
        len(s['blocked'])==386 and new==set(s['fixes'])&set(s['blocked']),'historical partition')
    require(all(p['observed']['classes'][n]=='open_types' and p['rows'][n]['axioms']
                for n in new),'prior status')
    require(len(s['common'])==113 and not s['common_remaining'] and len(old['common_remaining'])==33
        and set(old['common_remaining'])<=set(s['common']) and set(old['helper'])<=set(s['helper'])
        and len(set.union(*(set(xs) for xs in p['reach']['frontier_proofs'].values())))==470
        and set(old['fixes'].items())<=set(s['fixes'].items()),'support progression')
    require((HERE/'arith-input.txt').read_text()==text and sha(text.encode())==a['input_sha256'],'combined input')
    require((HERE/'arith-index.md').read_text()==index(s,d,p),'index')
    table={n:(k,m) for n,k,m in a['table']}
    roots={n:(k,t,axes) for n,k,t,axes in a['roots']}
    count=sum(k=='theorem' for k,m in table.values())
    sizes={k:len(s[k]) for k in ('helper','supported','roots','fixes')}
    sizes.update(table=len(table),kernel=a['checked'],theorems=count)
    require(sizes==SIZES and a['imports']==a['trust']==0 and a['control_rejected'] and
            len(table)==len(a['table']),'kernel configuration')
    require(set(roots)==set(s['roots'])|set(s['supported']) and len(roots)==len(a['roots']) and
        all(not ax and table[n][0]==k and t.strip() for n,(k,t,ax) in roots.items()),'root types')
    require(all(roots[n][:2]==roots[m][:2] and roots[n][0]=='theorem'
                for n,m in s['fixes'].items()),'proof replacements')
    require(all(d[n][0]==roots[n][0] for n in set(s['supported'])-new),'historical kinds')
    require(set(s['blocked'])&set(table)==new and not set(table)&set(AX) and 'sorryAx' not in table
        and all(k in ('theorem','definition','constructor','inductive','opaque','recursor','quotient')
            for k,m in table.values()),'historical names and axiom exclusions')
    require({n for n in table if p['observed']['classes'].get(n,'').startswith('open_')}==new,'unresolved name')
    require({n for n,(k,m) in table.items() if k=='quotient'}==set(QUOT) and
            {'Rat.linearOrder','Rat.instField','Rat.instIsStrictOrderedRing','Real','Complex'}<=set(table),
            'primitive and arithmetic dependencies')
    require(all(NS+n in roots for n in ('residualReduction','binaryBoundary','unaryBoundary',
            'inverseBoundary','binaryResidual','binaryInversion','inverse','power','transitive','antisymm')),'boundary proofs')
    dirty=set().union(*(set(xs) for xs in backpaths(d,set(s['fixes']),AX).values()))
    require({n for n,ds in r.items() if not set(ds)&dirty}==new|set(s['groups']['residual']),
            'all prior open types checked')
    lines=(HERE/'arith-replay.log').read_text().splitlines()
    require(lines==['Corrupted equivalence rejected']+a['memberships'] and len(lines)==4 and
        all(any(l.startswith(f'Verified {count} {tag} memberships each') and 'universally under WholeComparison' in l
        for l in a['memberships']) for tag in ('verified-bit','first-step and all radial fixed-state','finite-depth')),
        'membership checks')
    print('Verified all 113 common Cauchy support obligations and',len(s['helper']),'of 470 total.')
    print('Verified 63 exact historical recoveries and 323 outstanding targets, including eight cleared types.')
    print('Saved replay verified for',count,'proofs with zero imports, zero trust and no axiom declarations.')

if __name__=='__main__':
    check()
