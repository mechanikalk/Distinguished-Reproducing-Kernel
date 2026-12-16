import OrderedGeometryPhase
import OrderedProducts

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

variable {C : polar_code_carrier Q e} {A : polar_code_carrier (Links K) e} {D : X → X → Prop}

/-- Use every code for each input row. In particular, the graph
    can be formed before knowing whether a direction map respects
    equality of codes. -/
def ordered_geometry_image (p : Spine Q e f o) (d : Sc × Sc → Sc × Sc) (x u : X) : Prop :=
  ∃ V, ordered_eq2 (ordered_geometry_point p x) V ∧
       ordered_eq2 (ordered_geometry_point p u) (d V)

theorem ordered_geometry_image_scale (p : Spine Q e f o) (d : Sc × Sc → Sc × Sc)
    (eq : ∀ V, ordered_eq2 (d V) (ordered_scale p C V)) (x u : X) :
    ordered_geometry_image p d x u ↔ ordered_geometry_action p C x u := by
  have P := ordered_pair Q e
  have R := polar_code_equivalence Q e
  constructor
  · rintro ⟨V,hx,hu⟩
    exact P.trans hu (P.trans (eq V) (ordered_scale_congr p (R.refl _) (P.symm hx)))
  intro sc
  exact ⟨_,P.refl _,P.trans sc (P.symm (eq _))⟩

/-- Both product identities imply a central square root on the
    original carrier. This uses the actual graph on all representatives. -/
theorem ordered_geometry_to_rows (r : ReturnsAt K e f o) {d : Rc × Rc → Rc × Rc}
    (good : ordered_products r.spine d) :
    let T := ordered_geometry_image r.spine d
    CentralMotion K T ∧ SquaresTo K T (HalfTurn (Links K)) := by
  intro T
  have p := r.spine
  obtain ⟨A,ph,all⟩ := (ordered_products_iff r d).mp good
  have graph := ordered_geometry_image_scale p d all
  have tr := ordered_geometry_phase_motion r ph
  have image : Transport K T := by
    refine ⟨fun x => (tr.1 x).imp fun u => (graph x u).mpr,
      fun u => (tr.2.1 u).imp fun x => (graph x u).mpr,?_⟩
    intro x y u v xu yv
    exact tr.2.2 ((graph x u).mp xu) ((graph y v).mp yv)
  obtain ⟨i,_,ai,_⟩ := A.property
  have sq := (ordered_geometry_phase_turn r ph).2.1
  refine ⟨rows_turn_scale_central r image (a:=i) (fun x u xu =>
    (ordered_geometry_scale p ai x u).mp ((graph x u).mp xu)),?_⟩
  intro x y z w xy yz xw
  exact sq ((graph x y).mp xy) ((graph y z).mp yz) xw

/-- Conversely, exact central motion and the half-turn square on
    the point graph recover both product identities on every code.
    No choice of a representative for each row is involved. -/
theorem ordered_geometry_products_iff (r : ReturnsAt K e f o) (d : Rc × Rc → Rc × Rc) :
    let T := ordered_geometry_image r.spine d
    ordered_products r.spine d ↔ CentralMotion K T ∧ SquaresTo K T (HalfTurn (Links K)) := by
  intro T
  refine ⟨ordered_geometry_to_rows r,?_⟩
  rintro ⟨central,sq⟩
  have p := r.spine
  obtain ⟨i,ei⟩ := central.1.1 e
  have ph := (central_image r.source i).mpr ⟨T,central,sq,ei⟩
  obtain ⟨j,h⟩ := (Cycle.phase_iff r).mpr ph
  obtain ⟨ij,_,opp⟩ := (Cycle.output_iff r).mp h
  let A := polar_code_of i ij.radial
  have ai : A.val i := rfl
  have phase := (ordered_phase_read r ai ((polar_code_neg_read p ai).mpr opp)).mpr h
  have P := ordered_pair (Links K) e
  have R := polar_code_equivalence (Links K) e
  refine (ordered_products_iff r d).mpr ⟨A,phase,?_⟩
  intro V
  obtain ⟨x,hx⟩ := (ordered_geometry_coordinates p).2.1 V
  obtain ⟨u,hu⟩ := (ordered_geometry_coordinates p).2.1 (d V)
  have xu : T x u := ⟨V,hx,hu⟩
  have sc := move_scale p (central_parallel r.source central)
    (p.bridge_pin (Transport.links central.1)) ei xu
  have turn := (ordered_geometry_scale p ai x u).mpr sc
  exact P.trans (P.symm hu) (P.trans turn (ordered_scale_congr p (R.refl A) hx))

/-- Once transport is established, only a marked triangle of the
    image graph and one compact zero are needed to decide both products. -/
theorem ordered_geometry_marked_iff (r : ReturnsAt K e f o) (d : Rc × Rc → Rc × Rc) :
    let T := ordered_geometry_image r.spine d
    ordered_products r.spine d ↔ Transport K T ∧
      ∃ a b t, T e a ∧ T f b ∧ T a t ∧ Area (Links K) e f a b t ∧ K e t o := by
  intro T
  refine (ordered_geometry_products_iff r d).trans ?_
  constructor
  · rintro ⟨c,sq⟩
    obtain ⟨a,ea⟩ := c.1.1 e
    obtain ⟨b,fb⟩ := c.1.1 f
    obtain ⟨t,at',ar,pole⟩ := (rows_turn_mark_iff r c.1 ea fb).mpr ⟨c,sq⟩
    exact ⟨c.1,a,b,t,ea,fb,at',ar,pole⟩
  rintro ⟨tr,a,b,t,ea,fb,at',ar,pole⟩
  exact (rows_turn_mark_iff r tr ea fb).mp ⟨t,at',ar,pole⟩

#print axioms ordered_geometry_image
#print axioms ordered_geometry_image_scale
#print axioms ordered_geometry_to_rows
#print axioms ordered_geometry_products_iff
#print axioms ordered_geometry_marked_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
