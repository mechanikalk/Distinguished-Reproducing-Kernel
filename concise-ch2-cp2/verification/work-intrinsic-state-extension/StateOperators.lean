import StatePhase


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
local notation "V" => (Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "eqc" => polar_code_eq
local notation "neg" => polar_code_neg

/-- A single incident reversal on the first set of copies is
    equivalent to the paired product laws with the observed phase.
    The two generators have opposite signs on each fixed form. -/
theorem st_operators (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    st_turn K y v ↔ ∃ I : Rc, ordered_phase p I ∧
      (∃ w s t, SameProbes (Links K) y y w y ∧ K w v s ∧ K v w t ∧ I.val s ∧ (neg p I).val t) ∧
      ordered_products p (ordered_scale p I) ∧
      ∀ a : V, ¬ ordered_eq2 a (Z p,Z p) →
        let B := ordered_boost p a
        let C := ordered_compact p (ordered_scale p I a)
        let b := (E,Z p,Z p)
        (¬ eqc (N (B (B b)) b) (N (B b) (B b))) ∧
        (¬ eqc (P (C (C b)) b) (P (C b) (C b))) ∧
        (∀ x, ordered_eq3 (C (C x)) (ordered_act p (neg p E) (B (B x)))) ∧
        ∀ x z,
          eqc (P (B x) z) (P x (B z)) ∧ eqc (P (C x) z) (neg p (P x (C z))) ∧
          eqc (N (B x) z) (neg p (N x (B z))) ∧ eqc (N (C x) z) (N x (C z)) ∧
          eqc (N (B (B x)) z) (N x (B (B z))) ∧ eqc (P (C (C x)) z) (P x (C (C z))) := by
  intro p P N
  constructor
  · intro test
    obtain ⟨w,_,s,t,I,sw,_,wv,vw,_,_,_,si,nt,_,_,cls,prod,_⟩ := (st_both r ny sv fresh).mp test
    have ph := (cls I).mpr (.inl si)
    refine ⟨I,ph,⟨w,s,t,sw,wv,vw,si,nt⟩,prod,?_⟩
    intro a live B C b
    let d := ordered_scale p I a
    have S := ordered_pair (Links K) e
    obtain ⟨_,_,norm⟩ := (mf_orthogonal r live).mpr ⟨I,ph,S.refl d⟩
    have nd : ¬ ordered_eq2 d (Z p,Z p) := by
      intro z
      have nil := ordered_h_congr p z z
      have R := polar_code_equivalence (Links K) e
      exact (joint_nonzero r live) (R.trans (R.symm norm) (R.trans nil (by
        obtain ⟨_,_,add0,_⟩ := polar_code_laws r
        exact R.trans (polar_code_sum p (joint_mul_zero p _).2 (joint_mul_zero p _).2) (add0 _))))
    have bs := st_sign r false a live
    have cs := st_sign r true d nd
    refine ⟨fun h => Bool.false_ne_true (bs.2.2.2.1.mp h),
      fun h => Bool.false_ne_true (cs.2.1.mp h).symm,prod.2 a a,?_⟩
    intro x z
    exact ⟨(bs.1 x z).1,(cs.1 x z).1,(bs.1 x z).2,(cs.1 x z).2,
      (pp_self_square r false a x z).2,(pp_self_square r true d x z).1⟩
  rintro ⟨I,_,_,prod,_⟩
  exact (st_products r ny sv fresh).mpr ⟨_,prod⟩

#print axioms st_operators
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
