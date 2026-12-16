import re
from pathlib import Path
base=Path('../work-intrinsic-return-correspondence')
modules='Minor Blocks Pole Lagrange Read Basis Volume Riesz Recovery'.split()
def get(name):
    t=(base/('ReturnExterior'+name+'.lean')).read_text()
    t=t.split('#print axioms')[0].strip()
    t=t.replace('ReturnExterior','ReturnUnitExterior').replace('import ReturnHomogeneousInvariance','import ReturnUnitGeometry')
    t=t.replace('namespace Exterior','namespace UnitExterior').replace('s : Bool','s : mg_side Q e f')
    t=re.sub('hg_(sign|form|unique|adj|value|read|domain|rescaling|star_form|gram)',r'mg_\1',t)
    t=t.replace('combine Q e f true','row_sum Q e f')
    t=t.replace('mg_sign_adj p (s:=false)','difference_adj p')
    return t
def save(name,t):
    assert not re.search(r'\b(true|false|Bool|Nat)\b',t.split('namespace ')[-1]),re.findall(r'.*\b(?:true|false|Bool|Nat)\b.*',t.split('namespace ')[-1])
    ns=re.search(r'namespace (.*)',t).group(1)
    labs=re.findall(r'^(?:theorem|def|abbrev) (\w+)',t,re.M)
    text=t.strip()+'\n\n'+'\n'.join('#print axioms '+n for n in labs)+'\n\nend UnitExterior\nend '+ns+'\n'
    f=Path('ReturnUnitExterior'+name+'.lean')
    if not f.exists() or text!=f.read_text():
        f.write_text(text)
def portion(t,a,b,s):
    return t[:t.index(a)]+s+t[t.index(b,t.index(a)+len(a)):]
t=get('Minor').replace('  obtain ⟨_,r,h⟩ := mg_sign_value p false (product_axis x) (product_axis y)','''  obtain ⟨_,h⟩ := (Seed.moves p.incidence p.moves).solve p.origin (product_axis y) (product_axis x)
  have r := ((p.incidence.projective_plus p.moves _ _ _).mpr h).2.1''')
t=t.replace('theorem minor_adj','''theorem difference_adj (p : Spine Q e f o) (ac : Adjoint Q e f a c) (bd : Adjoint Q e f b d)
    (l : Plus Q e f b u a) (r : Plus Q e f d v c) : Adjoint Q e f u v := by
  obtain ⟨_,s,_,neg,_⟩ := mg_sides_spine p
  exact mg_sign_adj p ac bd ((mg_neg p neg).mpr l) ((mg_neg p neg).mpr r)

theorem minor_adj''')
t=portion(t,'theorem combined','theorem sign_sum','''theorem sign_axis (h : mg_sign Q e f s a b c) : Radial Q e c := by
  obtain ⟨_,_,sum⟩ := h
  exact sum.1

theorem combined (h : combine Q e f s L M N) : row Q e N :=
  ⟨sign_axis h.1,sign_axis h.2⟩

/-- Addition of rows with no choice of orientation. -/
def row_sum (Q : X → X → Prop) (e f : X) (L M N : X × X) :=
  Plus Q e f L.1 M.1 N.1 ∧ Plus Q e f L.2 M.2 N.2

theorem combine_sum (p : Spine Q e f o) (pos : s.val = e) (h : row_sum Q e f L M N) :
    combine Q e f s L M N := ⟨(mg_pos p pos).mpr h.1,(mg_pos p pos).mpr h.2⟩

''').replace('sign_axis p ','sign_axis ').replace('combined p h','combined h')
save('Minor',t)
t=get('Blocks').replace('sign_axis p xy','sign_axis xy')
t=portion(t,'  cases s','    obtain ⟨_,xd⟩','''  rcases mg_cases p s with pos|neg
  · exact (mg_pos p pos).mpr (p.plus_medial ad bc ((mg_pos p pos).mp ab)
      (ops.commute p.origin ((mg_pos p pos).mp cd)) ((mg_pos p pos).mp xy))
  · have ab := (mg_neg p neg).mp ab
    have cd := (mg_neg p neg).mp cd
    have xy := (mg_neg p neg).mp xy
''')
t=portion(t,'    exact p.plus_assoc bc','/-- The mixed','''    exact (mg_neg p neg).mpr (p.plus_assoc bc cz vz (add_chain p ab xd ad) ▸ vz)

''')
t=t.replace('''  exact ⟨_,_,minor_right p st x u' xu,minor_left p comm mn y v' yv,p.plus_medial xu yv xy uv h⟩''','''  obtain ⟨_,_,pos,_⟩ := mg_sides_spine p
  exact ⟨_,_,minor_right p (combine_sum p pos st) x u' ((mg_pos p pos).mpr xu),
    minor_left p comm (combine_sum p pos mn) y v' ((mg_pos p pos).mpr yv),p.plus_medial xu yv xy uv h⟩''')
t=t.replace('  exact minor_combine p comm lm rs','''  obtain ⟨_,_,pos,_⟩ := mg_sides_spine p
  exact minor_combine p comm (combine_sum p pos lm) (combine_sum p pos rs)''')
t=t.replace('    (ops.commute p.origin (ops.plus_zero (product_axis xy) p.origin))','    ((mg_pos p pos).mpr (ops.commute p.origin (ops.plus_zero (product_axis xy) p.origin)))')
save('Blocks',t.replace('    ((mg_pos p pos).mpr (ops.commute p.origin (ops.plus_zero (product_axis xy) p.origin)))⟩','    (ops.commute p.origin (ops.plus_zero (product_axis xy) p.origin))⟩'))
t=get('Pole').replace('/-- Reversing the two rows is multiplication by minus one. -/','/-- Multiply the determinant by the recovered square root of the unit. -/').replace('  if s then minor Q e f L M u else minor Q e f M L u','  ∃ t, minor Q e f L M t ∧ Times Q e f s.val t u')
t=portion(t,'  cases s','theorem wedge_single','''  obtain ⟨_,rt,m⟩ := minor_value p l r
  obtain ⟨_,g⟩ := p.product (product_axes s.property).1 rt
  exact ⟨_,product_axis g,_,m,g⟩

theorem oriented_single (p : Spine Q e f o) (l : oriented Q e f s L M a)
    (r : oriented Q e f s L M b) : a=b := by
  obtain ⟨_,m,g⟩ := l
  obtain ⟨_,n,h⟩ := r
  obtain rfl := minor_single p m n
  exact p.incidence.rays.single g h

theorem oriented_pos (p : Spine Q e f o) (pos : s.val = e)
    (h : oriented Q e f s L M u) : minor Q e f L M u := by
  obtain ⟨t,m,g⟩ := h
  have eq := p.incidence.rays.single (p.unit_left (minor_axis p m))
    (Eq.mp (congrArg (fun z => Times Q e f z t u) pos) g)
  exact eq ▸ m

/-- The negative root reverses the rows. -/
theorem oriented_neg (p : Spine Q e f o) (comm : Abelian Q e f)
    (neg : Plus Q e f e s.val o) (h : oriented Q e f s L M u) : minor Q e f M L u := by
  obtain ⟨t,m,g⟩ := h
  have r := minor_axis p m
  have n := p.right_dist neg (p.unit_left r) g (p.times_zero_left r)
  obtain ⟨_,_,a,b,sum⟩ := m
  exact ⟨_,_,comm b,comm a,undo_sum p sum n⟩

''')
save('Pole',t)
t=get('Lagrange')
t=portion(t,'  cases s','theorem wedge_adj','''  rcases mg_cases p s with pos|neg
  · exact minor_adj p comm a b c d (oriented_pos p pos x) (oriented_pos p pos y)
  exact minor_adj p comm c d a b (oriented_neg p comm neg x) (oriented_neg p comm neg y)

''')
t=portion(t,'  cases s','theorem slot_times','''  rcases mg_cases p s with pos|neg
  · exact mixed_product p comm ah bh cj dj (oriented_pos p pos abcd) (oriented_pos p pos hj) xy
  exact mixed_reverse p (mixed_product p comm cj dj ah bh
    (oriented_neg p comm neg abcd) (oriented_neg p comm neg hj) xy)

''')
save('Lagrange',t)
save('Read',get('Read'))
t=get('Basis')
t=portion(t,'  cases s','theorem change_wedge','''  obtain ⟨_,m,g⟩ := h
  obtain ⟨_,ti⟩ := p.product (product_axes tu).1 (minor_axis p m)
  obtain ⟨_,st⟩ := p.product (product_axes g).1 (product_axes tu).1
  exact ⟨_,change_minor p comm x' y' rs m ti,hg_chain p st ti (p.associate (comm st) g tu)⟩

''')
save('Basis',t)
t=get('Volume')
t=t.replace('/-- Expansion of det','''/-- Ordinary minors for volume, independent of the chosen root. -/
def plain_wedge (Q : X → X → Prop) (e f : X) (A B U : X × X × X) :=
  minor Q e f (A.2.1,B.2.1) (A.2.2,B.2.2) U.1 ∧
  minor Q e f (A.2.2,B.2.2) (A.1,B.1) U.2.1 ∧
  minor Q e f (A.1,B.1) (A.2.1,B.2.1) U.2.2

/-- Expansion of det''')
t=t.replace('wedge Q e f true A B W','plain_wedge Q e f A B W').replace('  obtain ⟨_,valid,h⟩ := wedge_value p true ha hb','''  obtain ⟨s,_,pos,_⟩ := mg_sides_spine p
  obtain ⟨W,valid,g⟩ := wedge_value p s ha hb
  have h : plain_wedge Q e f A B W := ⟨g.1,oriented_pos p pos g.2.1,oriented_pos p pos g.2.2⟩''')
t=t.replace("  obtain ⟨_,_,_,_,_,w',a',b',c',add,total⟩","  obtain ⟨W,_,_,_,_,w',a',b',c',add,total⟩")
t=t.replace('  cases s','''  rcases mg_cases p s with pos|neg
  · have same : W=W' := hg_eq eq
      (minor_single p w'.2.1 (oriented_pos p pos g.2.1))
      (minor_single p w'.2.2 (oriented_pos p pos g.2.2))
    subst W'
    exact ⟨_,_,_,_,sl,⟨_,star.2.1.reverse p,b'⟩,⟨_,star.2.2.reverse p,c'⟩,add,
      (mg_pos p pos).mpr total⟩''')
t=t.replace("comm w'.2.1 g.2.1)","comm w'.2.1 (oriented_neg p comm neg g.2.1))").replace("comm w'.2.2 g.2.2)","comm w'.2.2 (oriented_neg p comm neg g.2.2))")
t=portion(t,"c''⟩,diff,back⟩","theorem corrected_riesz","c''⟩,diff,(mg_neg p neg).mpr back⟩\n\n")
save('Volume',t)
t=get('Riesz')
t=portion(t,'    cases s','  exact ⟨⟨_,_,_,_,slot_unit','''    exact ⟨_,p.times_zero_right (product_axes s.property).1,ops.plus_zero h.1.1 p.origin⟩
''')
t=portion(t,'  cases s','theorem right_nondegenerate','''  rcases mg_cases p s with pos|neg
  · exact ops.cancel p.origin ((mg_pos p pos).mp h) ((mg_pos p pos).mp g)
  exact ops.cancel p.origin (ops.commute p.origin ((mg_neg p neg).mp h))
    (ops.commute p.origin ((mg_neg p neg).mp g))

''')
save('Riesz',t)
t=get('Recovery').replace('import ReturnUnitExteriorRiesz','import ReturnUnitExteriorRiesz\nimport ReturnUnitAffine\nimport ReturnCorChart')
t=portion(t,'    ∃ (e o : X)','      (∀ s A B, hg_vector R E A','''    ∃ (Y : Type) (R : Y → Y → Prop) (E I O : Y),
      cor_chart Q R E I O ∧
      (∃ l r : mg_side R E I, l.val=E ∧ Plus R E I E r.val O ∧ l ≠ r ∧
        (∀ z : mg_side R E I, z=l ∨ z=r) ∧
        (∀ x y z, rf_value R (Deflect R E) E x y z ↔
          ∃ a b, mg_affine R E I l x y a ∧ Times R E I a a b ∧ Times R E I a b z) ∧
        (∀ x y z, rf_partner R (Deflect R E) E x y z ↔
          ∃ a b c, mg_affine R E I r x y a ∧ Times R E I a a b ∧ Times R E I a b c ∧
            NativeIncidencePlane.Reciprocal R E I c z)) ∧
      (∀ x y, ∃ a b c d, Grid R E I a b x ∧ Grid R E I c d y ∧
        ∀ s q t, mg_measure R E I s x y q t ↔ mg_read R E I O s (E,a,b) (E,c,d) q t) ∧
''')
t=portion(t,'  obtain ⟨e,o,D,Y,R,G,E,I,O','  · intro s A B ha hb','''  obtain ⟨Y,R,E,I,O,chart⟩ := cor_present proof
  have p := chart.1.1.spine
  have comm : Abelian R E I := cx_ab chart.1
  refine ⟨Y,R,E,I,O,chart,?_,?_,?_,?_⟩
  · obtain ⟨l,r,pos,neg,ne,both⟩ := mg_sides chart.1
    exact ⟨l,r,pos,neg,ne,both,fun _ _ _ => mg_first chart.1 pos,fun _ _ _ => mg_second chart.1 neg⟩
  · intro x y
    obtain ⟨_,_,g⟩ := p.cover x
    obtain ⟨_,_,h⟩ := p.cover y
    exact ⟨_,_,_,_,g,h,fun _ _ _ => mg_metric chart.1 g h⟩
''')
save('Recovery',t)
ns=re.search('namespace (.*)',t).group(1)
roots=['`'+ns+'.UnitExterior.'+x for f in sorted(Path('.').glob('ReturnUnitExterior*.lean'))
    for x in re.findall(r'#print axioms (\w+)',f.read_text())]
a=Path('diagnostics/Deps.lean').read_text().replace('ReturnPureBasis','ReturnUnitExteriorRecovery').replace('`'+ns+'.pure_change',',\n    '.join(roots))
Path('diagnostics/DepsExterior.lean').write_text(a)
