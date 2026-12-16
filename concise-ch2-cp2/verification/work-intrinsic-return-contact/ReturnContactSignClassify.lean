import ReturnContactSignForce


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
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
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg
local notation "Sc" => polar_code_carrier Q e
local notation "Wc" => (Sc × Sc × Sc)

/-- The orientation of both adjoint laws is inferred together.
    The equivalence holds for total relations on scalar codes. -/
theorem ct_classify (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    (total : ∀ x, ∃ a, A x a) {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    (s t : Bool) :
    ct_samples r.spine A v s t ↔
      t = !s ∧ ∀ x a, A x a → ordered_eq3 a (joint_generator r.spine s v x) := by
  constructor
  · intro obs
    rcases ct_cross r obs with h|h
    · exact (live h).elim
    subst t
    exact ⟨rfl,ct_force r obs⟩
  rintro ⟨h,map⟩
  subst t
  let p := r.spine
  let z := Zc p
  obtain ⟨b,ab⟩ := total (Ec,z,z)
  obtain ⟨d,ad⟩ := total (z,Ec,z)
  obtain ⟨j,aj⟩ := total (z,z,Ec)
  obtain ⟨g,ag⟩ := total (z,b.2)
  have bv := (ordered_pair (Links K) e).trans (map _ _ ab).2 (joint_at_base r s v).2
  have both {x a y c : Vec3} (xa : A x a) (yc : A y c) :
      ct_law p (joint_positive p) s x a y c ∧ ct_law p (joint_negative p) (!s) x a y c := by
    have read := joint_all_pairs r map xa yc
    cases s <;> exact read
  exact ⟨b,d,j,g,ab,bv,ad,aj,ag,
    fun _ _ xa => ⟨(both xa ab).1,(both xa ad).1,(both xa aj).1⟩,
    (both ab ab).2,(both ad ad).2,(both ad aj).2,(both aj ad).2,(both aj aj).2,(both ag ab).2⟩

/-- The two candidates differ on the measured spatial direction itself. -/
theorem ct_identify (r : ReturnsAt K e f o) {v : Vec}
    (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) (s t : Bool) :
    let p := r.spine
    let q := (Zc p,v)
    ordered_eq3 (joint_generator p s v q) (joint_generator p t v q) ↔ s=t := by
  intro p q
  have R := polar_code_equivalence (Links K) e
  constructor
  · intro same
    cases s <;> cases t
    · rfl
    · exact (joint_nonzero r live (joint_no_double p same.1)).elim
    · exact (joint_nonzero r live (joint_no_double p (R.symm same.1))).elim
    · rfl
  intro h
  subst t
  exact (ordered_triple (Links K) e).refl _

/-- Neither sign can be changed while the displacement remains fixed. -/
theorem ct_unique (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    (total : ∀ x, ∃ a, A x a) {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    {s t : Bool} (obs : ct_samples r.spine A v s t) (i j : Bool) :
    ct_samples r.spine A v i j ↔ i=s ∧ j=t := by
  constructor
  · intro test
    obtain ⟨hs,a⟩ := (ct_classify r total live s t).mp obs
    obtain ⟨hi,b⟩ := (ct_classify r total live i j).mp test
    obtain ⟨z,h⟩ := total (Zc r.spine,v)
    have T := ordered_triple (Links K) e
    have eq := (ct_identify r live i s).mp (T.trans (T.symm (b _ _ h)) (a _ _ h))
    subst i
    exact ⟨rfl,hi.trans hs.symm⟩
  rintro ⟨rfl,rfl⟩
  exact obs

#print axioms ct_classify
#print axioms ct_identify
#print axioms ct_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

