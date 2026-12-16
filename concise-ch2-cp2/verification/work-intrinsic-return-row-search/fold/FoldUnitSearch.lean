import FoldTable
import FoldUnit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

open Drk.Logicality.NativeArithmetic
open Concise.ConstructiveScope
open Concise.ConstructiveTraceChecker (infer)

variable {X : Type} {Q : X → X → Prop} {e o f : X} {K L : X → X → X → Prop}
variable {φ : NFormula}

/-- For a true sentence, the reconstructed graph can lose no entry
    detectably. Reproducing the original blank's unit at its original
    position is equivalent to producing a checked arithmetic proof. -/
theorem sr_fold_unit (r : ReturnsAt K e f o) (h : hs_exact_exchange (Links K) e o)
    (hs : Supported φ) (hc : formulaRegisters φ = []) (ρ : Nat → Nat) (t : numberFormula ρ φ) :
    let Y := {x // Aligned (Links K) e x ∨ scThreshold_hit φ}
    let U := fun x y z : Y => K x.val y.val z.val
    let a : Y := ⟨e,.inl am_unit⟩
    let b : Y := ⟨o,.inl (hs_axis_zero r.spine.origin e)⟩
    let R := hs_exact_slice (Links K) e (scThreshold_hit φ)
    ConstantRow U b a ∧
    (∀ x y, Aligned R a x → (am_mul R a b a x y ↔ y=x) ∧ (am_mul R a b a y x ↔ y=x)) ∧
    (¬ ¬ ∀ x y z, hs_rebuild U x y z ↔ U x y z) ∧
    (∀ x y z, hs_rebuild U x y z ↔ U x y z ∧ ∃ p : TraceProof, infer p = some φ) ∧
    (hs_rebuild U b b a ↔ ∃ p : TraceProof, infer p = some φ) := by
  intro Y U a b R
  obtain ⟨i,j,ie,jo,u,neutral,graph,nn,blank,_⟩ :=
    hs_one_slice r h (scThreshold_possible φ hs hc ρ t)
  have ia : i=a := Subtype.ext ie
  have jb : j=b := Subtype.ext jo
  subst i
  subst j
  have cert := scThreshold_trace φ hs hc
  refine ⟨u,neutral,nn,?_,blank.trans cert⟩
  exact fun x y z => (graph x y z).trans
    ⟨fun v => ⟨v.1,cert.mp v.2⟩,fun v => ⟨v.1,cert.mpr v.2⟩⟩

/-- The same blank, unit and position for every formula. The
    unrestricted proof-search rule asks for this single positive
    reconstruction on every truth-generated restriction. -/
theorem sr_fold_unit_rule (r : ReturnsAt K e f o) (h : hs_exact_exchange (Links K) e o) :
    scOne_complete ↔
    ∀ φ, Supported φ → formulaRegisters φ = [] → ∀ ρ, numberFormula ρ φ →
      let Y := {x // Aligned (Links K) e x ∨ scThreshold_hit φ}
      let U := fun x y z : Y => K x.val y.val z.val
      let b : Y := ⟨o,.inl (hs_axis_zero r.spine.origin e)⟩
      hs_rebuild U b b ⟨e,.inl am_unit⟩ := by
  apply scOne_agree.symm.trans
  exact ⟨fun solve φ s c ρ t => (sr_fold_unit r h s c ρ t).2.2.2.2.mpr (solve φ s c ρ t),
    fun restore φ s c ρ t => (sr_fold_unit r h s c ρ t).2.2.2.2.mp (restore φ s c ρ t)⟩

/-- Start at the constructed geometry. Record the exact strength of
    the single-entry requirement together with the rule for reading
    this comparison and all its subsequent recordings. -/
theorem sr_fold_unit_model :
    ∃ (Y : Type) (F : Y → Y → Y → Prop) (i j z : Y) (r : ReturnsAt F i j z),
      let L := hs_dual F
      let Q := Links F
      let claim := Concise.ContactInput.datum Q ∧ rax_solution Q i F L ∧
        sr_recovery Q i z F L ∧
        (scOne_complete ↔
          ∀ φ, Supported φ → formulaRegisters φ = [] → ∀ ρ, numberFormula ρ φ →
            let W := {x // Aligned Q i x ∨ scThreshold_hit φ}
            let U := fun x y t : W => F x.val y.val t.val
            let b : W := ⟨z,.inl (hs_axis_zero r.spine.origin i)⟩
            hs_rebuild U b b ⟨i,.inl am_unit⟩) ∧
        ∀ Z T, pure_chain F L Z T → (VerifiedBit F T ↔ Z) ∧ (VerifiedBit L T ↔ Z)
      claim ∧ pure_record F (pure_record L claim) ∧
        ∀ T, pure_chain F L claim T → VerifiedBit F T ∧ VerifiedBit L T := by
  obtain ⟨Y,F,i,j,z,r,h,recovery,_⟩ := sr_fold_model
  refine ⟨Y,F,i,j,z,r,?_⟩
  intro L Q claim
  have datum := hs_exact_exchange_datum.mpr ⟨i,z,h⟩
  have sol := (hs_exact_admission r).mp datum
  have built : claim := ⟨datum,sol,recovery,sr_fold_unit_rule r h,hs_exact_readback sol⟩
  exact ⟨built,(au_both (rax_solution_iff.mp sol)).mpr built,hs_exact_register claim built Y Q i F L sol⟩

#print axioms sr_fold_unit
#print axioms sr_fold_unit_rule
#print axioms sr_fold_unit_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
