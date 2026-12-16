import OrderedBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

variable {D M N : X → X → Prop}

/-- A difference of two rows specified by its comparisons against
    every probe. This definition needs no subtraction on the points. -/
def ordered_delta (Q : X → X → Prop) (e f x z a : X) :=
  ∀ v i j k, Projective.pairing Q e z v i → Projective.pairing Q e a v j →
    Projective.pairing Q e x v k → Plus Q e f i j k

theorem ordered_chord (p : Spine Q e f o) (xz : ¬ SameRow Q x z) :
    ∃ a, ¬ Origin Q a ∧ ordered_delta Q e f x z a := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gz⟩ := p.cover z
  obtain ⟨c,ac⟩ := op.solve p.origin gz.1 gx.1
  obtain ⟨d,bd⟩ := op.solve p.origin gz.2.1 gx.2.1
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨a,ga⟩ := p.incidence.make p.moves ((plus _ _ _).mpr ac).2.1 ((plus _ _ _).mpr bd).2.1
  have sum : IntrinsicSum Q z a x :=
    (p.incidence.intrinsic_sum p.moves _ _ _).mp ⟨_,_,_,_,_,_,gz,ga,ac,bd,gx⟩
  refine ⟨a,?_,?_⟩
  · intro zero
    obtain rfl := p.pin zero
    apply xz
    intro t
    obtain ⟨_,_,zt,_⟩ := pair_value p z t
    exact (pair_hit p (add_first p sum zt (pair_zero_left p t)
      (op.plus_zero zt.1 p.origin))).trans (pair_hit p zt).symm
  intro v i j k zi aj xk
  obtain ⟨_,s⟩ := op.sum_exists p.origin zi.1 aj.1
  exact pair_unique p (add_first p sum zi aj s) xk ▸ s

theorem ordered_delta_move (r : ReturnsAt K e f o) (tr : Transport K D)
    (xy : D x y) (zt : D z t) (ab : D a b) (g : ordered_delta (Links K) e f x z a) :
    ordered_delta (Links K) e f y t b := by
  have h := (r.source.transport_probes D).mp tr
  intro v i j k ti bj yk
  obtain ⟨w,wv⟩ := tr.2.1 v
  exact g w i j k ((probe_pair r.spine (h.2.2 zt wv) i).mpr ti)
    ((probe_pair r.spine (h.2.2 ab wv) j).mpr bj)
    ((probe_pair r.spine (h.2.2 xy wv) k).mpr yk)

#print axioms ordered_delta
#print axioms ordered_chord
#print axioms ordered_delta_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
