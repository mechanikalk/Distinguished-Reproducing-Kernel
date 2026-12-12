import NativeLocalSpan

/-! Division on the marked radial by projection. There is no
completed scalar, choice of coordinates or sequence test here. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Radial Grid Plus Times Inverse Opposite)
variable {X : Type} {Q : X → X → Prop} {e f i x y z u v o a b c d : X}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)

private theorem flip {x y : X} (h : Radial Q x y) : Radial Q y x :=
  h.elim (fun he => .inl he.symm) (fun n => .inr (fun ⟨z,h₁,h₂⟩ => n ⟨z,h₂,h₁⟩))

include p r pr

theorem product_exists (hx : Radial Q e x) (hy : Radial Q e y) :
    ∃ z, Times Q e f x y z := by
  obtain ⟨w,hw⟩ := p.make e y (.inl rfl) hy
  obtain ⟨v,z,hv,hr,_⟩ := pr _ _ _ _ hw (fun h => p.unit_from_reflection r h.1) hx
  exact ⟨z,v,w,hv,hw,flip hr⟩

omit r in
theorem divide (hx : Radial Q e x) (hn : ¬ Origin Q x) (hz : Radial Q e z) :
    ∃ y, Radial Q e y ∧ Times Q e f x y z ∧
      ∀ w, Times Q e f x w z → w=y := by
  obtain ⟨w,hw⟩ := p.make x z hx hz
  obtain ⟨v,y,hv,hr,eq⟩ := pr _ _ _ _ hw (fun h => hn h.1) (.inl rfl)
  refine ⟨y,hv.2.1,⟨w,v,hw,hv,hr⟩,?_⟩
  rintro t ⟨w',v',hw',hv',hr'⟩
  exact eq _ _ _ hw' hv' hr'

omit pr in
theorem times_one (hx : Radial Q e x) : Times Q e f x e x := by
  obtain ⟨o,ho⟩ := r.origin
  have zero : Times Q e f x o o :=
    ⟨x,e,p.on_axis hx ho,p.on_axis (.inl rfl) ho,hx⟩
  exact p.transport_ray ho (p.commute ho (p.plus_zero (.inl rfl) ho)) (p.plus_zero hx ho) zero

theorem factors_nonzero (h : Times Q e f x y z) (hn : ¬ Origin Q z) :
    ¬ Origin Q x ∧ ¬ Origin Q y := by
  have g := p.full_rays r pr
  obtain ⟨w,v,hw,hv,hr⟩ := h
  have h' : Times Q e f x y z := ⟨w,v,hw,hv,hr⟩
  constructor
  · intro hx
    have t : Times Q e f x y x :=
      ⟨x,v,p.on_axis hw.1 hx,hv,zero_axis hx⟩
    exact hn ((g.single t h') ▸ hx)
  · intro hy
    have t : Times Q e f x y y :=
      ⟨x,e,p.on_axis hw.1 hy,p.on_axis (.inl rfl) hy,hw.1⟩
    exact hn ((g.single t h') ▸ hy)

theorem right_inverse (hx : Radial Q e x) (hn : ¬ Origin Q x) :
    ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ Inverse Q e f x y ∧
      ∀ w, Inverse Q e f x w → w=y := by
  obtain ⟨y,hy,t,unique⟩ := p.divide pr hx hn (.inl rfl)
  exact ⟨y,hy,(p.factors_nonzero r pr t (p.unit_from_reflection r)).2,t,unique⟩

omit pr in
/-- Equality on the radial is stable because its additive difference
has an empty incidence row whenever it cannot be nonzero. -/
theorem axis_stable (hx : Radial Q e x) (hy : Radial Q e y) (h : ¬ x≠y) : x=y := by
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨t,ht⟩ := p.solve ho hx hy
  have hz : Origin Q t := by
    intro z hz
    apply h
    intro eq
    have a := p.cancel ho ht (eq ▸ p.plus_zero hx ho : Plus Q e f x o y)
    exact ho z (a ▸ hz)
  exact p.single ho (p.plus_zero hx hz) ht

private theorem intercept {w : X} (ho : Origin Q o) (ha : Plus Q e f e a o)
    (hw : Grid Q e f o b w) (hn : ¬ Origin Q b) :
    ∃ W v, Grid Q e f e v W ∧ Q b v ∧ Q a W ∧ Q w W := by
  have ar := ((p.vertical ho).mpr ha).axes.2.1
  have br := hw.2.1
  have ae := p.times_one r ar
  obtain ⟨y,hy,t,_⟩ := p.divide pr br hn ar
  obtain ⟨g,ge,_,_,test⟩ := r
  have er : Radial Q e e := .inl rfl
  have hit := (test _ _ er ar).mpr ⟨a,ge.symm ▸ ae,o,ho,ha⟩
  obtain ⟨v,hv⟩ := g.onto y
  have vr := (g.radial e v).mpr (by rw [ge,hv]; exact hy)
  have bv := (test _ _ vr br).mpr ⟨a,hv.symm ▸ t,o,ho,ha⟩
  obtain ⟨W,hW⟩ := p.make _ _ er vr
  obtain ⟨V,hV⟩ := p.make _ _ vr er
  have first := p.grid.reverse _ _ ar ((hW.2.2.1 a ar).mp (p.grid.reverse _ _ er hit))
  have second := p.grid.reverse _ _ br ((hV.2.2.1 b br).mp (p.grid.reverse _ _ vr bv))
  exact ⟨W,v,hW,bv,first,p.grid.swap _ _ _ _ _ _ _ _ (p.on_axis br ho) hV hw hW
    (.inl ho) second⟩

private theorem last_height {W w z : X} (hb : ¬ Box Q) (ho : Origin Q o)
    (ha : Plus Q e f e a o) (hg : Grid Q e f e v W) (hv : Q b v)
    (hw : Grid Q e f o b w) (hz : Grid Q e f o c z) (he : Q a W) (hh : Q z W) : b=c := by
  have cn : ¬ Origin Q c := by
    intro hc
    exact ho _ ((p.grid.strip _ _ _ hc hz) ▸ hh)
  obtain ⟨U,t,hu,ct,au,zu⟩ := p.intercept r pr ho ha hz cn
  have neq : a≠z := by
    rintro rfl
    have ar := ((p.vertical ho).mpr ha).axes.2.1
    have eq := p.grid.strip_eq (fun s hs => (hz.2.2.1 s hs).symm)
      ar ho (p.on_axis (zero_axis ho) ho)
    exact ho _ (eq.symm ▸ he)
  apply p.axis_stable r hw.2.1 hz.2.1
  intro diff
  apply hb
  refine ⟨a,z,W,U,neq,?_,he,hh,au,zu⟩
  intro eq
  have br := hw.2.1
  have er : Radial Q e e := .inl rfl
  obtain ⟨V,hV⟩ := p.make _ _ hg.2.1 er
  obtain ⟨T,hT⟩ := p.make _ _ hu.2.1 er
  have wv := (p.grid.vertical_probe hg hV ho (p.on_axis br ho) hw).mp
    (p.grid.reverse _ _ hg.2.1 hv)
  have tb := (p.grid.vertical_probe hu hT ho (p.on_axis br ho) hw).mpr (eq ▸ wv)
  exact diff (p.radial_neighbor r (p.full_rays r pr) hu.2.1 br hz.2.1 tb
    (p.grid.reverse _ _ hu.2.1 ct))

/-- Scale one chord twice from the opposite unit on the horizontal
axis. The first factor takes (1,b) to (y,c), and the second takes
(y,c) to (1,d). The shared polar forces the two vertical heights to
agree, without presupposing associativity. -/
theorem undo (hb : ¬ Box Q) (inv : Inverse Q e f x y)
    (t : Times Q e f y b c) (u : Times Q e f x c d) : b=d := by
  have g := p.full_rays r pr
  obtain ⟨_,_,t₁,t₂,_⟩ := t
  obtain ⟨_,_,u₁,u₂,_⟩ := u
  have br := t₂.2.1
  have cr := t₁.2.1
  have dr := u₁.2.1
  have yr := t₁.1
  have xr := u₁.1
  apply p.axis_stable r br dr
  intro diff
  have bn : ¬ Origin Q b := by
    intro hz
    have z {s : X} (hs : Radial Q e s) : Times Q e f s b b :=
      ⟨s,e,p.on_axis hs hz,p.on_axis (.inl rfl) hz,hs⟩
    have eq := g.single (z yr) t
    exact diff (g.single (z xr) (eq.symm ▸ u))
  obtain ⟨o,ho⟩ := r.origin
  have er : Radial Q e e := .inl rfl
  obtain ⟨a,ha⟩ := p.solve ho er (zero_axis ho)
  have ar := ((p.vertical ho).mpr ha).axes.2.1
  have A := p.on_axis ar ho
  obtain ⟨w,hw⟩ := p.make o b (zero_axis ho) br
  obtain ⟨W,v,hW,hv,he,_⟩ := p.intercept r pr ho ha hw bn
  obtain ⟨j,hj⟩ := p.sum_exists ho ar yr
  obtain ⟨m,hm⟩ := p.make j c hj.1 cr
  obtain ⟨l,hl⟩ := p.make y c yr cr
  obtain ⟨k,hk⟩ := p.make e d er dr
  obtain ⟨z,hz⟩ := p.make o d (zero_axis ho) dr
  have step := p.commute ho ha
  have left {q : X} (hq : Radial Q e q) := p.commute ho (p.plus_zero hq ho)
  have mw : Q m W := p.grid.lines _ _ _ _ _ _ _ (.inl ar) he
    (by
      obtain ⟨V,hV⟩ := p.make v e hW.2.1 er
      have be := p.grid.reverse _ _ br ((hV.2.2.1 b br).mp (p.grid.reverse _ _ hW.2.1 hv))
      exact p.grid.swap _ _ _ _ _ _ _ _ (p.on_axis br ho) hV hw hW (.inl ho) be)
    ⟨_,_,_,_,_,_,A,t₂,step,left br,hw⟩
    ⟨yr,_,_,_,_,t₂,p.times_one r yr,t,hl⟩
    ⟨_,_,_,_,_,_,A,hl,hj,left cr,hm⟩
  have zw : Q z W := p.grid.lines _ _ _ _ _ _ _ (.inl ar) he mw
    ⟨_,_,_,_,_,_,A,hl,hj,left cr,hm⟩
    ⟨xr,_,_,_,_,hl,inv,u,hk⟩
    ⟨_,_,_,_,_,_,A,hk,step,left dr,hz⟩
  exact diff (p.last_height r pr hb ho ha hW hv hw hz he zw)

theorem inverse_reverse (hb : ¬ Box Q) (h : Inverse Q e f x y) : Inverse Q e f y x := by
  have g := p.full_rays r pr
  have xn := (p.factors_nonzero r pr h g.unit).1
  have h' : Times Q e f x y e := h
  obtain ⟨_,_,hg,hk,_⟩ := h'
  obtain ⟨c,t⟩ := p.product_exists r pr hk.2.1 hg.1
  have cr : Radial Q e c := by obtain ⟨_,_,hc,_⟩ := t; exact hc.2.1
  obtain ⟨d,u⟩ := p.product_exists r pr hg.1 cr
  have eq := p.undo r pr hb h t u
  have ce : c=e := cancel_factor g xn (eq.symm ▸ u) (p.times_one r hg.1)
  exact ce ▸ t

theorem two_sided_inverse (hb : ¬ Box Q) (hx : Radial Q e x) (hn : ¬ Origin Q x) :
    ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ Inverse Q e f x y ∧ Inverse Q e f y x ∧
      ∀ w, Inverse Q e f x w ∨ Inverse Q e f w x → w=y := by
  obtain ⟨y,hy,ny,t,unique⟩ := p.right_inverse r pr hx hn
  exact ⟨y,hy,ny,t,p.inverse_reverse r pr hb t,
    fun w h => h.elim (unique w) (fun h' => unique w (p.inverse_reverse r pr hb h'))⟩

#print axioms product_exists
#print axioms divide
#print axioms times_one
#print axioms factors_nonzero
#print axioms right_inverse
#print axioms axis_stable
#print axioms undo
#print axioms inverse_reverse
#print axioms two_sided_inverse
end Concise.NativeIncidenceDiagram.PencilMoves
