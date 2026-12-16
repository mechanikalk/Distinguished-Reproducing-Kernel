import JointBlocks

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
variable {e f o : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode Ordered Positive ScriptSign
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

local notation "V" => (Rc × Rc)
local notation "W" => (Rc × Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "mul" => polar_code_mul
local notation "add" => polar_code_add
local notation "neg" => polar_code_neg
local notation "star" => polar_code_star

variable {c : Bool}

/-- Identification from three populated columns, even when other
    inputs may have no image. Every arrow lies on the unique recovered graph. -/
theorem joint_force (r : ReturnsAt K e f o) {D : W → W → Prop}
    (test : joint_tests r.spine c D) {b d j : W}
    (base : D (E,Z r.spine,Z r.spine) b)
    (left : D (Z r.spine,E,Z r.spine) d)
    (right : D (Z r.spine,Z r.spine,E) j) :
    ∀ x a, D x a → ordered_eq3 a (joint_generator r.spine c b.2 x) := by
  intro x a xa
  let G := joint_generator r.spine c b.2
  have R := polar_code_equivalence (Links K) e
  have first := joint_spatial_block r test base left right left
  have last := joint_spatial_block r test base left right right
  have u := joint_compare r (test _ _ _ _ xa left (.inr (.inl rfl))) first
  have v := joint_compare r (test _ _ _ _ xa right (.inr (.inr rfl))) last
  obtain ⟨_,s,t⟩ := joint_axes r a
  obtain ⟨_,i,k⟩ := joint_axes r (G x)
  exact ⟨joint_top r test base xa,
    R.trans (R.symm s) (R.trans u i),R.trans (R.symm t) (R.trans v k)⟩

theorem joint_all_pairs (r : ReturnsAt K e f o) {D : W → W → Prop} {v : V}
    (onGraph : ∀ x a, D x a → ordered_eq3 a (joint_generator r.spine c v x))
    {x a y b : W} (xa : D x a) (yb : D y b) : joint_read r.spine c x a y b := by
  have R := polar_code_equivalence (Links K) e
  have T := ordered_triple (Links K) e
  obtain ⟨p,n⟩ := joint_congr r.spine (onGraph _ _ xa) (T.refl y)
  obtain ⟨q,m⟩ := joint_congr r.spine (T.refl x) (onGraph _ _ yb)
  obtain ⟨u,w⟩ := joint_realize r c v x y
  refine ⟨R.trans p (R.trans u ?_),R.trans n (R.trans w ?_)⟩
  · cases c
    · exact R.symm q
    · exact polar_code_opposite r.spine (R.symm q)
  cases c
  · exact polar_code_opposite r.spine (R.symm m)
  · exact R.symm m

/-- The direction is unique in the recovered equality. All pairs
    satisfy both adjoint identities, including untested columns. -/
theorem joint_classify (r : ReturnsAt K e f o) (c : Bool) (D : W → W → Prop)
    (total : ∀ x, ∃ a, D x a) :
    joint_tests r.spine c D ↔
      ∃ v, (∀ w, (∀ x a, D x a → ordered_eq3 a (joint_generator r.spine c w x)) ↔
        ordered_eq2 w v) ∧
        ∀ x a y b, D x a → D y b → joint_read r.spine c x a y b := by
  constructor
  · intro test
    let z := Z r.spine
    obtain ⟨b,base⟩ := total (E,z,z)
    obtain ⟨d,l⟩ := total (z,E,z)
    obtain ⟨j,h⟩ := total (z,z,E)
    have forced := joint_force r test base l h
    have P := ordered_pair (Links K) e
    have T := ordered_triple (Links K) e
    refine ⟨b.2,?_,fun _ _ _ _ xa yb => joint_all_pairs r forced xa yb⟩
    intro w
    constructor
    · intro hw
      exact P.symm (P.trans (hw _ _ base).2 (joint_at_base r c w).2)
    intro eq x a xa
    apply T.trans (forced _ _ xa)
    have R := polar_code_equivalence (Links K) e
    have u := ordered_h_congr r.spine (P.refl x.2) (P.symm eq)
    have v := ordered_scale_congr r.spine (R.refl x.1) (P.symm eq)
    cases c
    · exact ⟨u,v⟩
    · exact ⟨polar_code_opposite r.spine u,v⟩
  rintro ⟨_,_,all⟩ x a y b xa yb _
  exact all x a y b xa yb

#print axioms joint_force
#print axioms joint_all_pairs
#print axioms joint_classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
