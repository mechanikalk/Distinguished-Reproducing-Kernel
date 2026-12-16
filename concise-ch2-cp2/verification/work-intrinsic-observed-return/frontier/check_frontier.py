"""Portable saved-evidence and dependency-graph verification."""
from replay_frontier import *

PINS={
    "frontier-audit.json": "d054971ce846d5a36be93585505cc8d20410a703ab8d3dd0ef18a4911a56965b",
    "frontier-index.md": "8163f8e7b36296c64579f8cca12f4353df445b9ba4cb71d2318bacf575ae7a9c",
    "frontier-input.txt": "f9b509317bbcd96bd014f794037a57ce5b97bc4348ffbf052430f9155c868a73",
    "frontier-replay.log": "dd4a382c0e402734ac5633a87241e11b48633b34e7678c47f869a81ee6e5052f"
}

PRIOR=["Rat.add._proof_2","Rat.add._proof_4","Rat.commGroupWithZero._proof_6","Rat.le_antisymm","Rat.le_refl","Rat.le_total","Rat.le_trans","Rat.lt_iff_le_not_ge","Rat.mul._proof_3","Rat.pow._proof_2","Rat.sub._proof_1","Rat.sub._proof_2"]

def unblocked(s,d):
    dirty=set().union(*(set(xs) for xs in backpaths(d,set(s['fixes']),AX).values()))
    return [n for n in s['common_remaining'] if not any(
            t and x in dirty for x,t in d[n][1].items())]

def index(s,d):
    rows=['# Cauchy and rational support inventory','',
        'All declarations below keep the historical names and types. The combined Lean input '
        'and [kernel report](frontier-audit.json) retain the precise signatures and proof map. '
        'A supporting theorem already counted in an earlier package is not a new historical recovery.','']
    rows+=['## Twelve earlier exposed obligations','']
    for n in PRIOR:
        rows+=['- '+chr(96)+n+chr(96)+(' checked' if n in s['helper'] else ' open')]
    rows+=['']
    for title,ns in [('Checked shared obligations',s['common']),
                     ('Additional checked obligations',sorted(set(s['helper'])-set(s['common']))),
                     ('Additional support checked',sorted(set(s['supported'])-set(s['helper'])))]:
        rows+=['## '+title,'','| Historical declaration | Kind | Checked body |','|---|---|---|']
        for n in ns:
            fix=s['fixes'].get(n)
            rows.append('| '+chr(96)+n+chr(96)+' | '+d[n][0]+' | '+
                (chr(96)+fix+chr(96) if fix else 'Original')+' |')
        rows+=['']
    rows+=['## Remaining common rational obligations','',
        'These names occur in every one of the 370 Cauchy cases. Their proof dependencies '
        'can overlap. The report gives the complete residual list for each of the 386 candidates.','']
    rows+=['- '+chr(96)+n+chr(96) for n in s['common_remaining']]
    rows+=['','## Next statements whose type dependencies clear the graph test','',
           'After applying the checked repairs, no axiom remains reachable from the types '
           'of the following obligations. Their proof bodies still have dependencies. '
           'This is a graph calculation and supplies no proofs.','']
    rows+=['- '+chr(96)+n+chr(96) for n in unblocked(s,d)]
    return '\n'.join(rows)+'\n'

def check():
    for f,h in PINS.items(): require(sha((HERE/f).read_bytes())==h,'changed file '+f)
    p=baseline()
    d,r=graph(p)
    s=plan(p,d,r)
    text=source(p,s)
    s.pop('body')
    a=json.loads((HERE/'frontier-audit.json').read_bytes())
    require(a['archive']==PIN and a['sources']=={f:sha((HERE/f).read_bytes())
            for f in (*FILES,'archive.py','replay_frontier.py')},'source checksums')
    require(a['selection']==s and not a['newly_proved'] and len(s['blocked'])==386 and
        len(s['common'])==80 and len(s['common_remaining'])==33 and len(s['helper'])==106 and
        len(s['supported'])==198 and len(s['roots'])==122 and len(s['fixes'])==51,'support scope')
    require((HERE/'frontier-input.txt').read_text()==text and sha(text.encode())==a['input_sha256'],'combined input')
    require((HERE/'frontier-index.md').read_text()==index(s,d),'index')
    table={n:(k,m) for n,k,m in a['table']}
    roots={n:(k,t,axes) for n,k,t,axes in a['roots']}
    require(a['imports']==a['trust']==0 and a['control_rejected'] and len(table)==len(a['table'])==6284 and
            a['checked']==6479,'kernel config')
    require(set(roots)==set(s['roots'])|set(s['supported']) and len(roots)==len(a['roots']) and
        all(not ax and table[n][0]==k and t.strip() for n,(k,t,ax) in roots.items()),'root types')
    require(all(roots[n][:2]==roots[m][:2] for n,m in s['fixes'].items()),'proof replacements')
    require(all(d[n][0]==roots[n][0] for n in s['supported']),'historical kinds')
    require(set(PRIOR)-set(s['helper'])=={'Rat.le_trans','Rat.le_antisymm'} and
            len(PRIOR)==12,'twelve earlier exposed statements')
    next_targets=unblocked(s,d)
    missing={m for n in next_targets for m,t in d[n][1].items() if t and m not in table}
    require(len(next_targets)==13 and missing==set(["instRatCastRat"]),'next statements')
    require(not set(s['blocked'])&set(table) and not set(table)&set(AX) and 'sorryAx' not in table
        and all(k in ('theorem','definition','constructor','inductive','opaque','recursor','quotient')
            for k,m in table.values()),'no historical targets or axioms')
    require({n for n in table if p['partition']['classes'].get(n,'').startswith('open_')}==set(),'unresolved name')
    count=sum(k=='theorem' for k,m in table.values())
    lines=(HERE/'frontier-replay.log').read_text().splitlines()
    require(lines==['Corrupted equivalence rejected']+a['memberships'] and len(lines)==4 and count==4194 and
        all(any(l.startswith(f'Verified {count} {tag} memberships each') and 'universally under WholeComparison' in l
        for l in a['memberships']) for tag in ('verified-bit','first-step and all radial fixed-state','finite-depth')),
        'membership checks')
    print('Verified 106 of the 470 supporting proof obligations, including 80 of the 113 common Cauchy obligations.')
    print('No exact historical target was added. Verified the 386 residual dependency sets.')

if __name__=='__main__':
    check()
