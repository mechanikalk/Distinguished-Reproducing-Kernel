import NativeUnitCompare
import NativeUnitGap

/-! Reverse metric inequality, equality, and detection of the interior from any interior base point. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b c r z w k n : X}

variable {h d : X} (p : Spine Q e f o)

include p

theorem square_remove (cent : NormsCentral Q e f) (su : SquareValue Q e f u)
    (nu : ¬ Origin Q u) (mul : Times Q e f u v h) (sh : SquareValue Q e f h) :
    SquareValue Q e f v := by
  obtain ⟨_,_,_,ui,iu,_⟩ := p.two_sided_inverse (product_axes mul).1 nu
  exact square_product p cent (square_inverse p cent su ui) sh (p.inverse_undo iu mul)

theorem hyperbolic_order (c : Abelian Q e f) (sh : SquareValue Q e f h) (nh : ¬ Origin Q h)
    (mul : Times Q e f t h k) : NormBelow Q e f e t ↔ NormBelow Q e f h k :=
  (norm_mul_iff p (unit_central c) sh nh (p.unit_right (product_axes mul).2) (c mul)).symm

theorem hyperbolic_equal_unit (nh : ¬ Origin Q h) (mul : Times Q e f t h k)
    (sum : Plus Q e f t q e) : (Origin Q q ↔ t=e) ∧ (t=e ↔ h=k) := by
  have m := p.unit_left (product_axes mul).2
  exact ⟨(norm_equal p sum).symm,fun b => p.incidence.rays.single m (b ▸ mul),
    fun b => p.cancel_right nh mul (b ▸ m)⟩

variable (anc : Anchor Q e)
include anc

theorem interior_factor (i : UnitInterior Q x) (v : Projective.form Q e false x x u) :
    SquareValue Q e f u ∧ ¬ Origin Q u := by
  obtain ⟨_,w,g⟩ := (unit_interior_iff p anc _).mp i
  obtain ⟨_,_,_,single⟩ := form_value p false x x
  exact ((single _ w).trans (single _ v).symm) ▸ g

theorem hyperbolic_detect (c : Abelian Q e f) (ix : UnitInterior Q x)
    (xx : Projective.form Q e false x x u) (yy : Projective.form Q e false y y v)
    (prod : Times Q e f u v h) (nh : ¬ Origin Q h) (mul : Times Q e f t h k)
    (sk : SquareValue Q e f k) (gap : NormBelow Q e f h k) :
    UnitInterior Q y ↔ NormBelow Q e f e t := by
  have cent : NormsCentral Q e f := unit_central c
  obtain ⟨su,nu⟩ := interior_factor p anc ix xx
  constructor
  · intro iy
    have sh := square_product p cent su (interior_factor p anc iy yy).1 prod
    exact (hyperbolic_order p c sh nh mul).mpr gap
  rintro ⟨_,sr,sum⟩
  have st := square_sum p anc (unit_square p) sr sum
  have sh := square_remove p cent st (exterior_live p sr sum) mul sk
  have nv := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr prod) nh).2
  exact (unit_interior_iff p anc y).mpr ⟨_,yy,square_remove p cent su nu prod sh,nv⟩

def HyperbolicReading (Q : X → X → Prop) (e o x y q t : X) :=
  (UnitInterior Q y ↔ NormTest Q e e t) ∧
  (UnitInterior Q y ↔ NormTest Q e q o) ∧
  (Origin Q q ↔ SameRow Q x y) ∧ (t=e ↔ SameRow Q x y)

theorem hyperbolic_reading (c : Abelian Q e f) (ix : UnitInterior Q x)
    (v : Projective.metric Q e false x y q t) : HyperbolicReading Q e o x y q t := by
  obtain ⟨_,_,_,_,_,_,xx,yy,xy,yx,u,nh,w,m,s⟩ :=
    (read_gram p anc (A:=Projective.form Q e false) (sign:=false)
      (fun _ _ _ => Iff.rfl) x y q t).mpr v
  have times := p.incidence.projective_times p.moves
  have conv := fun a b d => (centre_mul p a b d).trans (times a b d)
  have prod := (conv _ _ _).mp u
  have cross := (conv _ _ _).mp w
  have mul := (conv _ _ _).mp m
  have sum := (p.incidence.projective_plus p.moves _ _ _).mp ((shift_add p _ _ _).mp s)
  obtain ⟨gap,eq⟩ := hyperbolic_estimate p anc c ix xx yy xy yx prod cross
  have read := hyperbolic_detect p anc c ix xx yy prod nh mul
    ⟨_,_,form_hermitian p xy yx,cross⟩ gap
  have zero := (Seed.moves p.incidence p.moves).plus_zero (product_axes mul).1 p.origin
  have add := norm_add_iff p sum zero
  obtain ⟨qt,tk⟩ := hyperbolic_equal_unit p nh mul sum
  exact ⟨read.trans (norm_test p anc _ _).symm,read.trans (add.trans (norm_test p anc _ _).symm),
    qt.trans (tk.trans eq),tk.trans eq⟩

theorem hyperbolic_from (c : Abelian Q e f) (ix : UnitInterior Q x) (y : X) :
    UnitInterior Q y ↔ ∃ q t, Projective.metric Q e false x y q t ∧ NormTest Q e e t := by
  constructor
  · intro iy
    obtain ⟨_,_,g,_⟩ := (signed_domains p anc x y).2.mpr
      ⟨unit_no_contact p anc ix,unit_no_contact p anc iy⟩
    exact ⟨_,_,g,(hyperbolic_reading p anc c ix g).1.mp iy⟩
  rintro ⟨_,_,g,r⟩
  exact (hyperbolic_reading p anc c ix g).1.mpr r

#print axioms square_remove
#print axioms hyperbolic_order
#print axioms hyperbolic_equal_unit
#print axioms interior_factor
#print axioms hyperbolic_detect
#print axioms HyperbolicReading
#print axioms hyperbolic_reading
#print axioms hyperbolic_from
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
