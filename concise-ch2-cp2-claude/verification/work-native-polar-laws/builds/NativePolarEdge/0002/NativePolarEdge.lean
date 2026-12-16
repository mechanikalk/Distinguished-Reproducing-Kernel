import NativePolarRight

/-! Recover all incidences from their pairing. Two intercepts give a
chord meeting each prescribed column. Every point on that chord has
pairing equal to the opposite unit. Conversely the second conjugate
factor cancels, so the pairing recovers the chord height. All cases
are tested on the marked radial. -/
set_option genInjectivity false
set_option maxHeartbeats 2900000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid Plus Times Conjugate Opposite Pairing)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d o u v w m C D : X}

namespace PencilMoves
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
variable (hb : ¬ Box Q)
include p r

/-- Translate to the unit. The radial test distinguishes equality
with the unit from absence of any shared incidence with it. -/
theorem origin_split (hx : Radial Q e x) : Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨o,ho⟩ := r.origin
  have er : Radial Q e e := .inl rfl
  obtain ⟨a,ha⟩ := p.sum_exists ho er hx
  rcases ha.1 with eq|none
  · exact .inl (p.cancel ho (p.plus_zero er ho) (eq.symm ▸ ha) ▸ ho)
  · right
    intro hz
    exact p.unit_from_reflection r (fun t hit => none ⟨t,hit,
      (p.single ho ha (p.plus_zero er hz)).symm ▸ hit⟩)

private theorem star_origin (h : Conjugate Q e f x y) : Origin Q x ↔ Origin Q y := by
  obtain ⟨g,_,_,eq⟩ := p.conj_map r
  exact eq h ▸ g.origin x

omit r in
private theorem opposite_at (ho : Origin Q o) (hm : Opposite Q e f e m) :
    Plus Q e f e m o := by
  obtain ⟨_,hz,h⟩ := hm
  exact p.zero_unique hz ho ▸ h

omit r in
private theorem axis_target (ha : Radial Q e a) (hx : Grid Q e f c d x) (h : Q a c) :
    Q a x :=
  p.grid.reverse _ _ ha ((hx.2.2.1 a ha).mp (p.grid.reverse _ _ hx.1 h))

omit r in
private theorem vertical_edge (ho : Origin Q o) (hx : Grid Q e f o b x)
    (hy : Grid Q e f c d y) (h : Q b d) : Q x y := by
  obtain ⟨t,ht⟩ := p.make d c hy.2.1 hy.1
  exact p.grid.swap _ _ _ _ _ _ _ _ (p.on_axis hx.2.1 ho) ht hx hy (.inl ho)
    (p.axis_target hx.2.1 ht h)

include pr

private theorem radial_pair (hx : Radial Q e x) (hy : Conjugate Q e f y C)
    (ht : Times Q e f x C z) : Q x y ↔ Opposite Q e f e z := by
  refine ⟨fun q => ?_,fun h => (hy.2.2 _ hx).mpr ⟨_,ht,h⟩⟩
  obtain ⟨_,u,g⟩ := (hy.2.2 _ hx).mp q
  exact (p.full_rays r pr).single u ht ▸ g

private theorem empty_factor (ht : Times Q e f a b c) (h : Origin Q a ∨ Origin Q b) :
    Origin Q c := by
  intro t hit
  have f := p.factors_nonzero r pr ht (fun hz => hz t hit)
  exact h.elim f.1 f.2

include hb

private theorem vertical_source (ho : Origin Q o) (hx : Grid Q e f o b x)
    (hy : Grid Q e f c d y) (nc : ¬ Origin Q c) : Q x y ↔ Q b d := by
  refine ⟨fun edge => ?_,p.vertical_edge ho hx hy⟩
  have nb : ¬ Origin Q b := fun h => ho _ (p.grid.strip _ _ _ h hx ▸ edge)
  obtain ⟨s,hs,cs⟩ := p.radial_hit r pr hy.1 nc
  obtain ⟨v,hv,bv⟩ := p.radial_hit r pr hx.2.1 nb
  obtain ⟨Y,hY⟩ := p.make c v hy.1 hv
  have sc := p.grid.reverse _ _ hs cs
  have ne : x≠s := by
    intro eq
    have h := (p.point_labels r (eq ▸ hx : Grid Q e f o b s) (p.on_axis hs ho)).2
    exact nb (h.symm ▸ ho)
  suffices v=d from this ▸ bv
  apply p.axis_stable r hv hy.2.1
  intro diff
  exact hb ⟨x,s,y,Y,ne,fun eq => diff (p.point_labels r hY (eq ▸ hy)).2,
    edge,p.axis_target hs hy sc,p.vertical_edge ho hx hY bv,p.axis_target hs hY sc⟩

private theorem chord_pair (hx : Grid Q e f a b x) (hy : Grid Q e f c d y)
    (na : ¬ Origin Q a) (nc : ¬ Origin Q c) (nd : ¬ Origin Q d)
    (hc : Conjugate Q e f c C) (hd : Conjugate Q e f d D)
    (ac : Times Q e f a C u) (bd : Times Q e f b D v) (sum : Plus Q e f u v z) :
    Q x y ↔ Opposite Q e f e z := by
  obtain ⟨o,ho⟩ := r.origin
  have er : Radial Q e e := .inl rfl
  obtain ⟨m,hm⟩ := p.solve ho er (zero_axis ho)
  have opp : Opposite Q e f e m := ⟨o,ho,hm⟩
  have mr := ((p.vertical ho).mpr hm).axes.2.1
  obtain ⟨l,lr,cl⟩ := p.radial_hit r pr hy.1 nc
  obtain ⟨n,nr,dn⟩ := p.radial_hit r pr hy.2.1 nd
  have lc := p.grid.reverse _ _ lr cl
  have dn' := p.grid.reverse _ _ nr dn
  have polar {g k t : X} (hr : Radial Q e g) (star : Conjugate Q e f k t)
      (hit : Q g k) : Times Q e f g t m := by
    obtain ⟨_,prod,hm'⟩ := (star.2.2 _ hr).mp hit
    exact p.cancel ho (p.opposite_at ho hm') hm ▸ prod
  have lm := polar lr hc lc
  have nm := polar nr hd dn'
  -- The horizontal displacement k from the intercept l to zero
  -- satisfies k*C=1 because l*C is the opposite unit.
  obtain ⟨k,hk⟩ := p.solve ho lr (zero_axis ho)
  have kr := ((p.vertical ho).mpr hk).axes.2.1
  obtain ⟨_,kp⟩ := p.product_exists r pr kr hc.2.1
  obtain ⟨_,op⟩ := p.product_exists r pr (zero_axis ho) hc.2.1
  have zo := p.zero_unique (p.empty_factor r pr op (.inl ho)) ho
  have mk := p.right_dist r pr hb hk lm kp (zo ▸ op)
  have kC : Times Q e f k C e := p.cancel ho mk (p.commute ho hm) ▸ kp
  have Ck := p.inverse_reverse r pr hb kC
  -- To reach column a, take the scale t=j*C, where l+j=a.
  obtain ⟨j,hj⟩ := p.solve ho lr hx.1
  have jr := ((p.vertical ho).mpr hj).axes.2.1
  obtain ⟨t,jC⟩ := p.product_exists r pr jr hc.2.1
  have tr := product_axis jC
  obtain ⟨_,tk⟩ := p.product_exists r pr tr kr
  have tj : Times Q e f t k j := p.mul_assoc r pr hb jC Ck tk (p.times_one r jr) ▸ tk
  obtain ⟨h,tn⟩ := p.product_exists r pr tr nr
  have hr := product_axis tn
  obtain ⟨B,hB⟩ := p.make o n (zero_axis ho) nr
  obtain ⟨K,hK⟩ := p.make k n kr nr
  obtain ⟨J,hJ⟩ := p.make j h jr hr
  have along {P : X} (hP : Grid Q e f a h P) : Q P y := by
    have A := p.on_axis lr ho
    exact p.grid.lines _ _ _ _ _ _ _ (.inl lr) (p.axis_target lr hy lc)
      (p.vertical_edge ho hB hy dn')
      ⟨_,_,_,_,_,_,A,hK,hk,p.commute ho (p.plus_zero nr ho),hB⟩
      ⟨tr,_,_,_,_,hK,tj,tn,hJ⟩
      ⟨_,_,_,_,_,_,A,hJ,hj,p.commute ho (p.plus_zero hr ho),hP⟩
  -- The chord height h=t*n gives h*D=t*m, the opposite of t.
  obtain ⟨w,hD⟩ := p.product_exists r pr hr hd.2.1
  obtain ⟨_,tm⟩ := p.product_exists r pr tr mr
  have tw : Times Q e f t m w := (p.mul_assoc r pr hb tn nm hD tm).symm ▸ tm
  obtain ⟨_,hz,neg⟩ := p.mul_neg_one r pr opp tw
  have mt := p.right_dist r pr hb hj lm jC ac
  obtain ⟨_,uw⟩ := p.sum_exists ho (product_axis ac) (product_axis hD)
  have eq := p.add_assoc r pr hb mt neg uw (p.plus_zero mr hz)
  have total : Plus Q e f u w m := eq ▸ uw
  constructor
  · intro edge
    obtain ⟨_,P⟩ := p.make a h hx.1 hr
    have bh := p.column_height r pr hb hy nd hx P na edge (along P)
    have vw := (p.full_rays r pr).single (bh ▸ bd) hD
    exact (p.single ho (vw ▸ sum) total).symm ▸ opp
  · intro hz'
    have zm := p.cancel ho (p.opposite_at ho hz') hm
    have vw := p.cancel ho (zm ▸ sum) total
    have bh := p.right_cancel r pr hb (fun he => nd ((p.star_origin r hd).mpr he)) (vw ▸ bd) hD
    exact along (bh ▸ hx)

theorem edge_pairing (hz : Pairing Q e f x y z) : Q x y ↔ Opposite Q e f e z := by
  obtain ⟨a,b,c,d,C,D,u,v,hx,hy,hc,hd,ac,bd,sum⟩ := hz
  have vertical (h : Q x y ↔ Q b d) (hu : Origin Q u) : Q x y ↔ Opposite Q e f e z := by
    have eq := p.single hu sum (p.commute hu (p.plus_zero (product_axis bd) hu))
    exact h.trans (p.radial_pair r pr hx.2.1 hd (eq.symm ▸ bd))
  rcases p.origin_split r hy.2.1 with od|nd
  · have ov := p.empty_factor r pr bd (.inr ((p.star_origin r hd).mp od))
    have eq := p.single ov sum (p.plus_zero (product_axis ac) ov)
    obtain rfl := p.grid.strip _ _ _ od hy
    exact (hx.2.2.1 c hc.1).symm.trans (p.radial_pair r pr hx.1 hc (eq.symm ▸ ac))
  rcases p.origin_split r hy.1 with oc|nc
  · obtain ⟨_,hg⟩ := p.make b a hx.2.1 hx.1
    exact vertical (p.grid.vertical_probe hx hg oc (p.on_axis hy.2.1 oc) hy).symm
      (p.empty_factor r pr ac (.inr ((p.star_origin r hc).mp oc)))
  rcases p.origin_split r hx.1 with oa|na
  · exact vertical (p.vertical_source r pr hb oa hx hy nc) (p.empty_factor r pr ac (.inl oa))
  exact p.chord_pair r pr hb hx hy na nc nd hc hd ac bd sum

#print axioms origin_split
#print axioms vertical_source
#print axioms chord_pair
#print axioms edge_pairing
end PencilMoves

theorem LocalBook.Three.edge_pairing (h : LocalBook.Three Q e f i)
    (hz : Pairing Q e f x y z) : Q x y ↔ Opposite Q e f e z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  exact p.edge_pairing r pr h.no_box hz

#print axioms LocalBook.Three.edge_pairing
end Concise.NativeIncidenceDiagram
