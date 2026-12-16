"""Expand the finite incidence predicate and track the older projection statements."""
from pathlib import Path
import argparse,gzip,json,re
from replay import ROOT,BASE,NS,declarations,require

def diagram():
    code=(ROOT/'ReturnGridPattern.lean').read_text()
    body=code.split('def test ',1)[1].split('theorem parallel_carry',1)[0]
    labels,conditions=body.split('∃ ',1)[1].split(',',1)
    points=labels.split()[:12]
    cols=labels.split()[12:]
    require(len(cols)==6 and len(set(points+cols))==18,'Unexpected frame')
    cells={}
    def record(u,v,entry):
        require(u in points and v in cols and cells.get((u,v),entry)==entry,'Conflicting pair')
        cells[u,v]=entry
    for na,u,v in re.findall(r'(¬ )?P (\w+) (\w+)',conditions.split('parallel P',1)[0]):
        record(u,v,'×' if na else '●')
    require(len(cells)==36,'Named comparisons')
    sub=code.split('def parallel ',1)[1].split(':=',1)[1].split('/--',1)[0].strip()
    require(sub=='∃ l, P u l ∧ ¬ P v l ∧ P a l ∧ P b l ∧ P c l','Parallel definition')
    for n,m in enumerate(re.finditer(r'parallel P (\w+) (\w+) (\w+) (\w+) (\w+)',conditions),1):
        col='l'+str(n)
        cols.append(col)
        a,b,p,q,r=m.groups()
        for x in (a,p,q,r):
            record(x,col,'●')
        record(b,col,'×')
    require(len(cells)==65 and len(cols)==13,'Unexpected incidences')
    positives=list(cells.values()).count('●')
    lines=['# A finite question for the binary relation','',
      'Choose 12 row labels and 13 column labels from the same state. A ● requires an incidence and a × forbids one. A blank imposes no condition. The labels may coincide. All 65 specified entries must hold simultaneously.','',
      '| Row | '+' | '.join(cols)+' |','|---|' + ':---:|'*len(cols)]
    for u in points:
        lines.append('| '+u+' | '+' | '.join(cells.get((u,v),' ') for v in cols)+' |')
    lines+=['',f'The {positives} positive and {65-positives} negative entries expand the [Lean predicate](ReturnGridPattern.lean#L21). The seven auxiliary columns expand the parallel clauses. Repeated contacts in a clause occupy one cell. The test uses no equality, unit, field operations, kernel, sign or quantification over transformations.','',
      '## What it detects','',
      r'In the [coordinate witness](ReturnGridComplete.lean#L16), the diagonal and its translate locate the doubled height. Three points \(R=(1,r)\), \(S=(r,r^2)\) and \(W=(r^2,2)\) lie on the multiplier line through the origin. Its slope forces \(r^3=2\). The actual labels use a projective change of coordinates to fit in the given chart. The [converse](ReturnGridSound.lean#L27) allows every assignment of labels that meets the entries, including coincident labels. Non-incidences supply the nonzero quantities needed to cancel.','',
      'The [equivalence to the compact output test](ReturnGridImage.lean#L40) holds for the indicated complexifications. The [two concrete histories](ReturnGridHistory.lean#L38) disagree. The [transfer result](ReturnGridSides.lean#L29) applies to every formal solution, even with a change of polarity. An assignment in a history covering every finite set persists [from some finite stage onward](ReturnInducedEvent.lean).','',
      'The [strict example](ReturnInducedStrict.lean#L91) exhibits this diagram already in a finite part of a solution and excludes it from a proper induced solution. The [obstruction](ReturnGridSides.lean#L43) even allows a different relation on the rows and columns. Both must be defined on every source label and preserve and reflect contacts. No requirement of surjectivity is needed.','']
    return '\n'.join(lines)

def comparison():
    index=declarations()
    data=json.load(gzip.open(BASE/'historical-types.json.gz'))['entries']
    status=json.loads((BASE/'coherence-history.json').read_bytes())['classes']
    pre='Concise.QuadranceSpread.'
    history={n[len(pre):]:v for n,v in data.items() if n.startswith(pre)
             and status[n].startswith('open_')}
    require(len(history)==85 and len([n for n in history if '.' not in n])==39,'Historical coverage')
    associations={}
    for line in '''hg_add_left pairing_sub_left
hg_add_right pairing_sub_right
hg_mul_left pairing_smul_left
hg_mul_right pairing_smul_right
hg_adj diagonal_star pair_product
hg_projection projection_incident discarded_eq projection_exists_unique
hg_orthogonal retained_discarded_orthogonal
hg_split projection_and_residual_norm mixed_projection_norm projected_norm discarded_norm
hg_gram quadrance_gram_formula pointLineSpread_eq_pairEta quadrance_eq_one_sub_pairEta
hg_domain quadrance_add_spread pointLineSpread_zero_iff readouts_star
hg_projection_identity pairEta_projection projection_quadrance_identity
hg_rescaling pairDomain_rescaling pairEta_rescaling readouts_rescaling
hg_transpose pairDomain_antiunitary pairEta_antiunitary
hg_star_form diagonal_antiunitary pairProduct_antiunitary'''.splitlines():
        target,*names=line.split()
        module,kind=index[NS+target]
        file=module+'.lean'
        require(kind=='theorem','Expected theorem')
        row=next(i for i,x in enumerate((ROOT/file).read_text().splitlines(),1)
                 if x.startswith('theorem '+target+' '))
        for name in names:
            require(name in history and name not in associations,name)
            associations[name]=f'[{target}]({file}#L{row})'
    lines=['# Earlier quadrance and spread statements','',
       'The 85 unresolved historical names in this namespace comprise 39 top-level results and 46 nested entries. The table points to related relational theorems for review. Click the links for the exact hypotheses. No historical status changes are inferred.','',
       'The newer proofs use radial labels and relations on triples. They give the signed formulas on their stated domains. The original statements use a specified complex field, totalized division and vector operations. Subtraction can appear as a solved addition equation. Adjoint reversal handles transposed products. Antiunitary comparisons in the table concern the action on the Gram entries. They make no classification claim about antiunitary maps.','',
       'The [projection and measurement discussion](Homogeneous.md) explains the mathematical scope. The [85 printed signatures](quadrance-history.tsv) include generated entries, historical axiom lists and classifications. The word “related” indicates a mathematical comparison, with no certified translation of the original type.','',
       '| Earlier top-level name | Related result in this copy |','|---|---|']
    rows=['historical_name\tclassification\tprior_axioms\tprinted_type_json']
    for name,d in sorted(history.items()):
        if '.' not in name:
            lines.append('| '+name+' | '+associations.get(name,'Outside this comparison')+' |')
        rows.append('\t'.join([pre+name,status[pre+name],','.join(d['axioms']),json.dumps(d['statement'],ensure_ascii=False)]))
    return {'quadrance-history.tsv':'\n'.join(rows)+'\n','comparison.md':'\n'.join(lines)+'\n'}

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    for name,doc in {'diagram.md':diagram(),**comparison()}.items():
        if args.save:
            (ROOT/name).write_text(doc)
        else:
            require((ROOT/name).read_text()==doc,'Changed report '+name)
    print('Verified the finite diagram and historical measurement inventory')
