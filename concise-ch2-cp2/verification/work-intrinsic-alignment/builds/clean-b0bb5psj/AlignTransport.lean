import AlignBase

/- A marked comparison transports both signs of each table on every
   related triple. A scalar has only one representative in its row
   by the grid strip rule. No choice of point images is needed. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)

open NativeIncidenceDiagram (SignedForm Metric MetricDomain Quadrance Spread)
variable {G : X → Y → Prop} {T : Y → Y → Y → Prop}

theorem related_axial (h : Three Q e f i) (k : Three R l m j')
    (g : Profile.Compares Q e f i R l m j' G) (xp : G x p) (rx : Radial Q e x) :
    Axial Q e R l G x p := by
  obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
  obtain ⟨s,u⟩ := g.1.ray g.2.1 rx
  obtain ⟨_,v⟩ := g.1.ray g.2.1 (zero_axis ho)
  have grid := g.1.grid g.2.1 g.2.2.1 u v xp (h.ground.2.moves.on_axis rx ho)
  have eq := k.ground.2.moves.grid.strip _ _ _ ((g.1.origin v.1).mp ho) grid
  exact eq.symm ▸ u

theorem transfer_signed_forward (h : Three Q e f i) (k : Three R l m j')
    (g : Profile.Compares Q e f i R l m j' G) (xp : G x p) (yq : G y q) (zt : G z t')
    (sign : Bool) (value : Dual Q e sign x y z) : Dual R l sign p q t' := by
  obtain ⟨_,ra,_,uniq⟩ := (panel_of_three h).dual_value sign x y
  have u := related_axial h k g zt ((uniq _ value).symm ▸ ra)
  exact transfer_signed h k (g.covers h k) (g.matches h k xp) (g.matches h k yq)
    ⟨u.2.1,u.2.2,g.tests h k u⟩ sign value

theorem transfer_signed_all (h : Three Q e f i) (k : Three R l m j')
    (g : Profile.Compares Q e f i R l m j' G) (xp : G x p) (yq : G y q) (zt : G z t')
    (sign : Bool) : Dual Q e sign x y z ↔ Dual R l sign p q t' :=
  ⟨transfer_signed_forward h k g xp yq zt sign,transfer_signed_forward k h g.flip xp yq zt sign⟩

theorem realized_kernel_all (h : RealizesKernel Q e f i K) (k : RealizesKernel R l m j' T)
    (g : Profile.Compares Q e f i R l m j' G) (xp : G x p) (yq : G y q) (zt : G z t') :
    K x y z ↔ T p q t' :=
  (h.2 x y z).trans (((panel_of_three h.1).dual_iff true x y z).symm.trans
    ((transfer_signed_all h.1 k.1 g xp yq zt true).trans
      (((panel_of_three k.1).dual_iff true p q t').trans (k.2 p q t').symm)))

/-- The compact table detects both the incidence and the first mark.
    Only the other two marks need to be specified. -/
theorem realized_kernel_comparison_iff (h : RealizesKernel Q e f i K)
    (k : RealizesKernel R l m j' T) :
    Profile.Compares Q e f i R l m j' G ↔
      (∀ x, ∃ p, G x p) ∧ (∀ p, ∃ x, G x p) ∧ G f m ∧ G i j' ∧
      ∀ x y z p q t, G x p → G y q → G z t → (K x y z ↔ T p q t) := by
  constructor
  · intro g
    exact ⟨g.1.left,g.1.right,g.2.2.1,g.2.2.2,fun _ _ _ _ _ _ => realized_kernel_all h k g⟩
  rintro ⟨left,right,gf,gi,keep⟩
  obtain ⟨o,ho⟩ := h.1.ground.2.reflection.origin
  obtain ⟨v,ov⟩ := left o
  obtain ⟨a,ea⟩ := left e
  have row : Profile.ConstantRow T v a := by
    intro y
    obtain ⟨x,xy⟩ := right y
    exact (keep _ _ _ _ _ _ ov xy ea).mp ((h.constant o e).mpr ⟨ho,rfl⟩ x)
  obtain ⟨hv,eq⟩ := (k.constant v a).mp row
  refine ⟨⟨left,right,?_⟩,eq ▸ ea,gf,gi⟩
  intro x y p q xp yq
  exact (zero_entry h ho x y).symm.trans
    ((keep _ _ _ _ _ _ xp yq ov).trans (zero_entry k hv p q))

#print axioms related_axial
#print axioms transfer_signed_forward
#print axioms transfer_signed_all
#print axioms realized_kernel_all
#print axioms realized_kernel_comparison_iff

theorem transfer_form_forward (h : Three Q e f i) (k : Three R l m j')
    (g : Profile.Compares Q e f i R l m j' G) (xp : G x p) (yq : G y q) (zt : G z t')
    {sign : Bool} (form : SignedForm Q e f sign x y z) : SignedForm R l m sign p q t' := by
  have az := related_axial h k g zt (signed_axis form)
  have unit : Axial Q e R l G e l := ⟨g.2.1,.inl rfl,.inl rfl⟩
  obtain ⟨a,pair,add⟩ := form
  obtain ⟨r,ar⟩ := g.1.ray g.2.1 (gram_axis pair)
  refine ⟨r,(g.covers h k).map_pair h k (g.matches h k xp) (g.matches h k yq) pair
    ⟨ar.2.1,ar.2.2,g.tests h k ar⟩,?_⟩
  cases sign with
  | true => exact g.1.plus g.2.1 g.2.2.1 unit ar az add
  | false => exact g.1.plus g.2.1 g.2.2.1 ar az unit add

theorem transfer_metric_forward (h : Three Q e f i) (k : Three R l m j')
    (g : Profile.Compares Q e f i R l m j' G) (xp : G x p) (yq : G y q)
    (gu : G u u') (gv : G v v') {sign : Bool} (read : Metric Q e f sign x y u v) :
    Metric R l m sign p q u' v' := by
  have panel := panel_of_three h
  have unit : Axial Q e R l G e l := ⟨g.2.1,.inl rfl,.inl rfl⟩
  obtain ⟨_,⟨_,xx,_,yy,den⟩,_,inv,_,form,_,star,_,norm,prod,diff⟩ := read
  obtain ⟨_,ax⟩ := g.1.ray g.2.1 (signed_axis xx)
  obtain ⟨_,ay⟩ := g.1.ray g.2.1 (signed_axis yy)
  obtain ⟨_,ad⟩ := g.1.ray g.2.1 (product_axis den)
  obtain ⟨_,ai⟩ := g.1.ray g.2.1 ((panel.times_iff _ _ _).mpr inv).2.1
  obtain ⟨_,af⟩ := g.1.ray g.2.1 star.1
  obtain ⟨_,ac⟩ := g.1.ray g.2.1 star.2.1
  obtain ⟨_,an⟩ := g.1.ray g.2.1 (product_axis norm)
  have av := related_axial h k g gv (product_axis prod)
  have au := related_axial h k g gu ((panel.plus_iff _ _ _).mpr diff).2.1
  exact ⟨_,⟨_,transfer_form_forward h k g xp xp ax.1 xx,
      _,transfer_form_forward h k g yq yq ay.1 yy,g.1.times g.2.1 g.2.2.1 ax ay ad den⟩,
    _,g.1.times g.2.1 g.2.2.1 ad ai unit inv,
    _,transfer_form_forward h k g xp yq af.1 form,
    _,g.1.conjugate g.2.1 g.2.2.1 af ac star,_,g.1.times g.2.1 g.2.2.1 af ac an norm,
    g.1.times g.2.1 g.2.2.1 an ai av prod,g.1.plus g.2.1 g.2.2.1 av au unit diff⟩

theorem transfer_metric_all (h : Three Q e f i) (k : Three R l m j')
    (g : Profile.Compares Q e f i R l m j' G) (xp : G x p) (yq : G y q)
    (gu : G u u') (gv : G v v') (sign : Bool) :
    Metric Q e f sign x y u v ↔ Metric R l m sign p q u' v' :=
  ⟨transfer_metric_forward h k g xp yq gu gv,transfer_metric_forward k h g.flip xp yq gu gv⟩

theorem transfer_quadrance_all (h : Three Q e f i) (k : Three R l m j')
    (g : Profile.Compares Q e f i R l m j' G) (xp : G x p) (yq : G y q) (zt : G z t')
    (sign : Bool) : Quadrance Q e f sign x y z ↔ Quadrance R l m sign p q t' := by
  constructor
  · rintro ⟨v,read⟩
    obtain ⟨_,gv⟩ := g.1.left v
    exact ⟨_,(transfer_metric_all h k g xp yq zt gv sign).mp read⟩
  rintro ⟨v,read⟩
  obtain ⟨_,gv⟩ := g.1.right v
  exact ⟨_,(transfer_metric_all h k g xp yq zt gv sign).mpr read⟩

theorem transfer_spread_all (h : Three Q e f i) (k : Three R l m j')
    (g : Profile.Compares Q e f i R l m j' G) (xp : G x p) (yq : G y q) (zt : G z t')
    (sign : Bool) : Spread Q e f sign x y z ↔ Spread R l m sign p q t' := by
  constructor
  · rintro ⟨u,read⟩
    obtain ⟨_,gu⟩ := g.1.left u
    exact ⟨_,(transfer_metric_all h k g xp yq gu zt sign).mp read⟩
  rintro ⟨u,read⟩
  obtain ⟨_,gu⟩ := g.1.right u
  exact ⟨_,(transfer_metric_all h k g xp yq gu zt sign).mpr read⟩

theorem transfer_domain_all (h : Three Q e f i) (k : Three R l m j')
    (g : Profile.Compares Q e f i R l m j' G) (xp : G x p) (yq : G y q)
    (sign : Bool) : MetricDomain Q e f sign x y ↔ MetricDomain R l m sign p q := by
  obtain ⟨_,a,b,c,_⟩ := h.ground
  obtain ⟨_,d,r,s,_⟩ := k.ground
  apply (a.quadrance_iff b c sign x y).trans
  apply Iff.trans _ (d.quadrance_iff r s sign p q).symm
  constructor
  · rintro ⟨z,read⟩
    obtain ⟨_,zt⟩ := g.1.left z
    exact ⟨_,(transfer_quadrance_all h k g xp yq zt sign).mp read⟩
  rintro ⟨t,read⟩
  obtain ⟨_,zt⟩ := g.1.right t
  exact ⟨_,(transfer_quadrance_all h k g xp yq zt sign).mpr read⟩

theorem realized_measures_all {B : X → X → X → X → Prop} {C : Y → Y → Y → Y → Prop}
    (h : RealizesMeasures Q e f i B) (k : RealizesMeasures R l m j' C)
    (g : Profile.Compares Q e f i R l m j' G) (xp : G x p) (yq : G y q)
    (gu : G u u') (gv : G v v') :
    B x y u v ↔ C p q u' v' :=
  (h.2 _ _ _ _).trans ((transfer_metric_all h.1 k.1 g xp yq gu gv true).trans (k.2 _ _ _ _).symm)

#print axioms transfer_form_forward
#print axioms transfer_metric_forward
#print axioms transfer_metric_all
#print axioms transfer_quadrance_all
#print axioms transfer_spread_all
#print axioms transfer_domain_all
#print axioms realized_measures_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
