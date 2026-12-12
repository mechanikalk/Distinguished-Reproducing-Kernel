import NativePolarLawSolution

/-! Self-incidence on the axis detects a zero of the two-coordinate
form. Self-incidence anywhere detects a zero of the three-coordinate
form. Division by the last nonzero coordinate converts a homogeneous
witness into an affine point, with each operation checked on the grid. -/
set_option genInjectivity false
set_option maxHeartbeats 2900000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Origin Radial Grid Conjugate Pairing Times Plus)
open PencilMoves (zero_axis product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c u v w j o : X}
variable (h : Three Q e f i)
include h

theorem radial_iff_definite :
    (∀ x, Radial Q e x → ¬ Q x x) ↔
      ∀ x z, Pairing Q e f x x z → (Origin Q z ↔ Origin Q x) := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  refine ⟨fun clean _ _ => p.diagonal_origin r s h.no_box h.drawing_comm clean,?_⟩
  intro definite t ht hit
  obtain ⟨_,ct⟩ := p.conjugate_exists r ht
  obtain ⟨_,prod,o,ho,sum⟩ := (ct.2.2 t ht).mp hit
  have er : Radial Q e e := .inl rfl
  obtain ⟨z,g⟩ := p.make e t er ht
  have diag : Pairing Q e f z z o :=
    ⟨_,_,_,_,_,_,_,_,g,g,p.conj_unit r,ct,p.times_one r er,prod,sum⟩
  have hz := (definite z o diag).mp ho
  exact p.unit_from_reflection r ((p.point_labels r (p.on_axis (zero_axis hz) hz) g).1 ▸ hz)

theorem definite_of_no_loop (clean : ∀ x, ¬ Q x x) (hz : Pairing Q e f x x z) :
    Origin Q z ↔ Origin Q x :=
  h.radial_iff_definite.mp (fun t _ => clean t) _ _ hz

theorem compact_zero_iff (hz : SignedForm Q e f true x x z) : Origin Q z ↔ Q x x := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,hp⟩ := p.pairing_exists r s x x
  have test := (p.zero_compact_form r s hp).trans (h.edge_pairing hp).symm
  refine ⟨fun ho => test.mp ⟨z,hz,ho⟩,fun hit => ?_⟩
  obtain ⟨_,hw,ho⟩ := test.mpr hit
  exact p.form_unique r s hw hz ▸ ho

theorem compact_domain (x y : X) :
    MetricDomain Q e f true x y ↔ ¬ Q x x ∧ ¬ Q y y := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  constructor
  · rintro ⟨_,⟨_,ha,_,hb,prod⟩,hn⟩
    obtain ⟨nx,ny⟩ := p.factors_nonzero r s prod hn
    exact ⟨fun hit => nx ((h.compact_zero_iff ha).mpr hit),
      fun hit => ny ((h.compact_zero_iff hb).mpr hit)⟩
  · rintro ⟨nx,ny⟩
    obtain ⟨d,a,ha,b,hb,prod⟩ := p.denominator_exists r s true x y
    exact ⟨d,⟨a,ha,b,hb,prod⟩,(p.product_nonzero r s prod).mpr
      ⟨fun ho => nx ((h.compact_zero_iff ha).mp ho),
        fun ho => ny ((h.compact_zero_iff hb).mp ho)⟩⟩

theorem no_loop_of_compact (tot : ∀ x y, MetricDomain Q e f true x y) : ∀ x, ¬ Q x x :=
  fun x => ((h.compact_domain x x).mp (tot x x)).1

theorem compact_of_no_loop (clean : ∀ x, ¬ Q x x) : ∀ x y, MetricDomain Q e f true x y :=
  fun x y => (h.compact_domain x y).mpr ⟨clean x,clean y⟩

theorem no_loop_iff_compact :
    (∀ x, ¬ Q x x) ↔ ∀ x y, MetricDomain Q e f true x y :=
  ⟨h.compact_of_no_loop,h.no_loop_of_compact⟩

theorem norm_pairing (g : Grid Q e f a b x) (na : NormGraph Q e f a u)
    (nb : NormGraph Q e f b v) (sum : Plus Q e f u v j) : Pairing Q e f x x j := by
  obtain ⟨_,ca,ma⟩ := na
  obtain ⟨_,cb,mb⟩ := nb
  exact ⟨_,_,_,_,_,_,_,_,g,g,ca,cb,h.drawing_comm ma,h.drawing_comm mb,sum⟩

theorem two_norm_zero (clean : ∀ x, Radial Q e x → ¬ Q x x)
    (na : NormGraph Q e f a u) (nb : NormGraph Q e f b v)
    (sum : Plus Q e f u v j) (zero : Origin Q j) : Origin Q a ∧ Origin Q b := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨A,ca,ma⟩ := na
  obtain ⟨B,cb,mb⟩ := nb
  obtain ⟨x,hx⟩ := p.make a b ca.1 cb.1
  have pair := h.norm_pairing hx ⟨A,ca,ma⟩ ⟨B,cb,mb⟩ sum
  have ox := (h.radial_iff_definite.mp clean x j pair).mp zero
  obtain ⟨ea,eb⟩ := p.point_labels r (p.on_axis (zero_axis ox) ox) hx
  exact ⟨ea ▸ ox,eb ▸ ox⟩

/-- Normalize a norm by cancelling the squared scale, retaining the
witness of the coordinate as well as its squared value. -/
theorem norm_ratio (nc : NormGraph Q e f c w) (cn : ¬ Origin Q c)
    (na : NormGraph Q e f a u) :
    ∃ x v, Radial Q e x ∧ NormGraph Q e f x v ∧ Radial Q e v ∧ Times Q e f w v u := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,cc,mc⟩ := nc
  obtain ⟨_,ca,ma⟩ := na
  obtain ⟨x,hx,mx,_⟩ := p.divide s cc.1 cn ca.1
  obtain ⟨_,cx⟩ := p.conjugate_exists r hx
  obtain ⟨_,nx⟩ := p.product_exists r s hx cx.2.1
  exact ⟨x,_,hx,⟨_,cx,h.drawing_comm nx⟩,product_axis nx,
    p.norm_scale r s h.no_box h.drawing_comm cc cx ca mx
      (h.drawing_comm mc) nx (h.drawing_comm ma)⟩

theorem three_norm_zero (clean : ∀ x, ¬ Q x x) (na : NormGraph Q e f a u)
    (nb : NormGraph Q e f b v) (nc : NormGraph Q e f c w)
    (sum : Plus Q e f u v j) (tot : Plus Q e f j w o) (ho : Origin Q o) :
    Origin Q a ∧ Origin Q b ∧ Origin Q c := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  have copy := nc
  obtain ⟨_,cc,mc⟩ := copy
  have zero := p.norm_zero r s cc (h.drawing_comm mc)
  have rw' := product_axis mc
  have oc : Origin Q c := by
    intro y hit
    have cn : ¬ Origin Q c := fun z => z _ hit
    have wn : ¬ Origin Q w := fun z => cn (zero.mp z)
    obtain ⟨A,U,rA,nA,rU,mU⟩ := h.norm_ratio nc cn na
    obtain ⟨B,V,rB,nB,rV,mV⟩ := h.norm_ratio nc cn nb
    obtain ⟨x,hx⟩ := p.make A B rA rB
    obtain ⟨k,hk⟩ := p.sum_exists ho rU rV
    have pair := h.norm_pairing hx nA nB hk
    obtain ⟨_,prod⟩ := p.product_exists r s rw' hk.1
    have eq := p.single ho (p.left_dist r s h.no_box hk mU mV prod) sum
    obtain ⟨l,hl⟩ := p.sum_exists ho (.inl rfl) hk.1
    obtain ⟨_,ml⟩ := p.product_exists r s rw' hl.1
    have eq' := p.single ho (p.left_dist r s h.no_box hl
      (p.times_one r rw') (eq ▸ prod) ml) (p.commute ho tot)
    have wo : Times Q e f w o o :=
      ⟨w,e,p.on_axis rw' ho,p.on_axis (.inl rfl) ho,rw'⟩
    have eo := cancel_factor (p.full_rays r s) wn (eq' ▸ ml) wo
    exact clean x ((h.edge_pairing pair).mpr ⟨o,ho,eo ▸ hl⟩)
  have oj := p.single ho (p.plus_zero sum.1 (zero.mpr oc)) tot
  have gz := h.two_norm_zero (fun t _ => clean t) na nb sum (oj.symm ▸ ho)
  exact ⟨gz.1,gz.2,oc⟩

#print axioms radial_iff_definite
#print axioms definite_of_no_loop
#print axioms compact_zero_iff
#print axioms compact_domain
#print axioms no_loop_of_compact
#print axioms compact_of_no_loop
#print axioms no_loop_iff_compact
#print axioms norm_pairing
#print axioms two_norm_zero
#print axioms norm_ratio
#print axioms three_norm_zero
end Concise.NativeIncidenceDiagram.LocalBook.Three
