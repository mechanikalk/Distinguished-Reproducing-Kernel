import SignedDiagRaw
import JointLinear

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "V" => (Rc × Rc)
local notation "W" => (Rc × Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "neg" => polar_code_neg

variable {s : Bool}

/-- Restrict the skew-adjoint test to the generator's own geometry. -/
def sd_native (p : Spine Q e f o) (s : Bool) (x a y b : Sc × Sc × Sc) :=
  let H := cond s (joint_positive p) (joint_negative p)
  eqc (H a y) (neg p (H x b))

theorem sd_native_read (p : Spine Q e f o) {x a y b : Sc × Sc × Sc}
    (h : joint_read p s x a y b) : sd_native p s x a y b := by
  cases s
  · exact h.2
  · exact h.1

theorem sd_native_compare (r : ReturnsAt K e f o) {x a y b : W} {v : V}
    (read : sd_native r.spine s x a y b)
    (col : y=(E,Z r.spine,Z r.spine) ∨ ∃ w, y=(Z r.spine,w))
    (same : ordered_eq3 b (joint_generator r.spine s v y)) :
    eqc (joint_positive r.spine a y)
      (joint_positive r.spine (joint_generator r.spine s v x) y) := by
  let p := r.spine
  let G := joint_generator p s v
  have R := polar_code_equivalence (Links K) e
  have T := ordered_triple (Links K) e
  have ref := sd_native_read p (joint_realize r s v x y)
  have L : eqc ((cond s (joint_positive p) (joint_negative p)) x b)
      ((cond s (joint_positive p) (joint_negative p)) x (G y)) := by
    cases s
    · exact (joint_congr p (T.refl x) same).2
    · exact (joint_congr p (T.refl x) same).1
  have U := R.trans read (R.trans (polar_code_opposite p L) (R.symm ref))
  cases s
  · rcases col with rfl|⟨w,rfl⟩
    · exact R.trans (R.symm (joint_time r a).1) (R.trans U (joint_time r (G x)).1)
    have h := R.trans (R.symm (joint_spatial r a w).1) (R.trans U (joint_spatial r (G x) w).1)
    exact R.trans (R.symm (polar_code_neg_neg r _))
      (R.trans (polar_code_opposite p h) (polar_code_neg_neg r _))
  exact U

/-- A total relation is determined by own-form skew comparisons
    against the three axes, provided it exchanges the base and
    spatial sectors there. No linearity or other form is tested. -/
theorem sd_native_iff (r : ReturnsAt K e f o) (s : Bool) {F : W → W → Prop}
    (total : ∀ x, ∃ a, F x a) :
    let z := Z r.spine
    joint_tests r.spine s F ↔
      (∀ b, F (E,z,z) b → eqc b.1 z) ∧
      (∀ y b, F y b → (y=(z,E,z) ∨ y=(z,z,E)) → ordered_eq2 b.2 (z,z)) ∧
      ∀ x a y b, F x a → F y b → (y=(E,z,z) ∨ y=(z,E,z) ∨ y=(z,z,E)) →
        sd_native r.spine s x a y b := by
  intro z
  let p := r.spine
  have R := polar_code_equivalence (Links K) e
  have T := ordered_triple (Links K) e
  have P := ordered_pair (Links K) e
  constructor
  · intro test
    obtain ⟨v,h,_⟩ := (joint_classify r s F total).mp test
    have g := (h v).mpr (P.refl _)
    refine ⟨fun _ hb => R.trans (g _ _ hb).1 (joint_at_base r s v).1,?_,
      fun _ _ _ _ xa yb col => sd_native_read p (test _ _ _ _ xa yb col)⟩
    rintro _ _ yb (rfl|rfl)
    · exact P.trans (g _ _ yb).2 (joint_at_space r s v _)
    · exact P.trans (g _ _ yb).2 (joint_at_space r s v _)
  rintro ⟨b0,space,test⟩
  obtain ⟨b,base⟩ := total (E,z,z)
  obtain ⟨d,l⟩ := total (z,E,z)
  obtain ⟨j,h⟩ := total (z,z,E)
  let G := joint_generator p s b.2
  have B : ordered_eq3 b (G (E,z,z)) :=
    T.trans (show ordered_eq3 b (z,b.2) from ⟨b0 b base,P.refl b.2⟩) (T.symm (joint_at_base r s b.2))
  have top {x a : W} (xa : F x a) : eqc a.1 (G x).1 :=
    R.trans (R.symm (joint_axes r a).1)
      (R.trans (sd_native_compare r (test _ _ _ _ xa base (.inl rfl)) (.inl rfl) B)
        (joint_axes r (G x)).1)
  have L : ordered_eq3 d (G (z,E,z)) := ⟨top l,P.trans (space _ _ l (.inl rfl))
    (P.symm (joint_at_space r s b.2 _))⟩
  have H : ordered_eq3 j (G (z,z,E)) := ⟨top h,P.trans (space _ _ h (.inr rfl))
    (P.symm (joint_at_space r s b.2 _))⟩
  have force (x a : W) (xa : F x a) : ordered_eq3 a (G x) := by
    have left := sd_native_compare r (test _ _ _ _ xa l (.inr (.inl rfl))) (.inr ⟨_,rfl⟩) L
    have right := sd_native_compare r (test _ _ _ _ xa h (.inr (.inr rfl))) (.inr ⟨_,rfl⟩) H
    obtain ⟨_,u,w⟩ := joint_axes r a
    obtain ⟨_,i,k⟩ := joint_axes r (G x)
    exact ⟨top xa,R.trans (R.symm u) (R.trans left i),R.trans (R.symm w) (R.trans right k)⟩
  exact fun _ _ _ _ xa yb _ => joint_all_pairs r force xa yb

#print axioms sd_native
#print axioms sd_native_read
#print axioms sd_native_compare
#print axioms sd_native_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
