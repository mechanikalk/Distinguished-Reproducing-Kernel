import RHReciprocalAxis
import RHReciprocalPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Both orders of the two projections agree precisely when each split
    pairs adjoints. No condition on the size or phase of either root. -/
theorem reciprocal_projectors (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ee : IntrinsicSum Q e e n) (nt : IntrinsicSum Q n e t)
    (nn : ¬ SameRow Q n o) (mm : ¬ SameRow Q m o)
    (pn : NormAt Q e o p n) (km : NormAt Q e o k m)
    (rv : Aligned Q e v) (rs : Aligned Q e s)
    (uv : am_mul Q e o u v n) (hj : am_mul Q e o h s m) :
    ∃ a b c d x y, am_mul Q e o a p u ∧ am_mul Q e o b k h ∧
      (∃ l, am_star Q e o v l ∧ am_mul Q e o c p l) ∧
      (∃ l, am_star Q e o s l ∧ am_mul Q e o d k l) ∧
      hp_coords Q e o f (e,a,b) x ∧ hp_coords Q e o f (e,c,d) y ∧
      hs_pair Q e o true e x e y t ∧ ¬ hs_pair Q e o true e x e y o ∧
      (ProjectorsCommute Q e o true (e,x) (e,y) ↔ BracketSpread Q e o f true (e,x) (e,y) o) ∧
      (ProjectorsCommute Q e o true (e,x) (e,y) ↔
        CarrierTrace Q e o f (Chain (Projector Q e o true (e,x)) (Projector Q e o true (e,y))) e) ∧
      (ProjectorsCommute Q e o true (e,x) (e,y) ↔ am_star Q e o u v ∧ am_star Q e o h s) := by
  obtain ⟨a,c,ra,rc,ap,cp,ac,eq⟩ := reciprocal_axis w nn pn rv uv
  obtain ⟨b,d,rb,rd,bk,dk,bd,eq'⟩ := reciprocal_axis w mm km rs hj
  obtain ⟨x,ax⟩ := hp_coords_total w (A:=(e,a,b)) ⟨am_unit,ra,rb⟩
  obtain ⟨y,cy⟩ := hp_coords_total w (A:=(e,c,d)) ⟨am_unit,rc,rd⟩
  obtain ⟨three,live,polar⟩ := reciprocal_pair w ee nt ax cy ac bd
  obtain ⟨q,r,read⟩ := hs_affine_compact w x y
  obtain ⟨comm,alt⟩ := compact_commute (A:=(e,x)) (B:=(e,y)) w pin read
  have zero : ProjectorsCommute Q e o true (e,x) (e,y) ↔ q = o :=
    (comm.trans alt).trans ⟨fun h => h.resolve_left live,fun h => .inr h⟩
  have pair := ((gram_read (A₁:=(e,x)) (A₂:=(e,y)) w).mp read).1
  have unit := gram_unit (A₁:=(e,x)) (A₂:=(e,y)) w pin read
  have trace : q = o ↔ e = r := by
    constructor
    · exact fun z => gram_unique w pin (unit.mpr z) pair
    intro z
    cases z
    exact unit.mp pair
  exact ⟨a,b,c,d,x,y,ap,bk,cp,dk,ax,cy,three,live,comm,
    zero.trans (trace.trans (projector_pair_trace w pin pair).symm),
    ((zero.trans (exact_column_iff w pin read)).trans polar).trans
      ⟨fun h => ⟨eq.mp h.1,eq'.mp h.2⟩,fun h => ⟨eq.mpr h.1,eq'.mpr h.2⟩⟩⟩

#print axioms reciprocal_projectors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
