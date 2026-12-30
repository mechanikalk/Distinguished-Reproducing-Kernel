import FoldReturn
import SignedExactTableSlice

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

/-- An ordinary truth proof already supplies the restricted table
    with the original unit and exactly the original values. On that
    table a single ray comparison suffices to extract a checked proof. -/
theorem sr_fold_table (r : ReturnsAt K e f o) (h : hs_exact_exchange (Links K) e o)
    (hs : Supported φ) (hc : formulaRegisters φ = []) (ρ : Nat → Nat) (t : numberFormula ρ φ) :
    let Y := {x // Aligned (Links K) e x ∨ scThreshold_hit φ}
    let R := hs_exact_slice (Links K) e (scThreshold_hit φ)
    let U := fun x y z : Y => K x.val y.val z.val
    let V := fun x y z : Y => hs_dual K x.val y.val z.val
    let accepts := ∃ p : TraceProof, infer p = some φ
    ∃ a b : Y, a.val=e ∧ b.val=o ∧ hs_exact_local R a b ∧
      Equivalent R (Links U) ∧ ConstantRow U b a ∧ Thin (Links U) ∧ DistinctAxis (Links U) a ∧
      (∀ x y : Y, ∃ z : Y, Aligned R a z ∧
        (∀ u : X, K x.val y.val u ↔ u=z.val) ∧ (∀ u : Y, U x y u ↔ u=z)) ∧
      ((∃ j, Same R j b a) ↔ accepts) ∧ (WholeComparison U ↔ accepts) ∧
      (rax_solution (Links U) a U V ↔ accepts) ∧ (Concise.ContactInput.datum R ↔ accepts) ∧
      (accepts ↔ pure_record U (pure_record V (accepts ∧ Concise.ContactInput.datum R ∧
        ∀ Z T, pure_chain U V Z T → (VerifiedBit U T ↔ Z) ∧ (VerifiedBit V T ↔ Z)))) := by
  intro Y R U V accepts
  obtain ⟨a,b,ea,ob,test,links,row,thin,pin,_,total,ray,whole,pair,_⟩ :=
    hs_exact_table_restrict r h (scThreshold_possible φ hs hc ρ t)
  have proof := scThreshold_trace φ hs hc
  have datum := (hs_exact_slice_truth h (scThreshold_hit φ)).trans proof
  refine ⟨a,b,ea,ob,test,links,row,thin,pin,total,ray.trans proof,whole.trans proof,
    pair.trans proof,datum,?_,fun out => (pure_record_read (pure_record_read out)).1⟩
  intro p
  have s := pair.mpr (proof.mpr p)
  exact (au_both (rax_solution_iff.mp s)).mpr ⟨p,datum.mpr p,hs_exact_readback s⟩

/-- One fixed ambient table suffices. Only its restrictions generated
    by the original arithmetic tests are involved. No truth proof,
    proof tree, or decision principle occurs on the right. -/
theorem sr_fold_rule (r : ReturnsAt K e f o) (h : hs_exact_exchange (Links K) e o) :
    scOne_derivation ↔
    ∀ φ, Supported φ → formulaRegisters φ = [] →
      let Y := {x // Aligned (Links K) e x ∨ scThreshold_hit φ}
      let R := hs_exact_slice (Links K) e (scThreshold_hit φ)
      let U := fun x y z : Y => K x.val y.val z.val
      (∃ a b, hs_exact_local R a b) → WholeComparison U := by
  apply scThreshold_exact.trans
  constructor
  · intro find ψ s c Y R U localTest
    have nn := (hs_exact_slice_possible h (scThreshold_hit ψ)).mp localTest
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,whole,_⟩ := hs_exact_table_restrict r h nn
    exact whole.mpr (find ψ s c nn)
  intro extend ψ s c nn
  obtain ⟨a,b,_,_,test,_,_,_,_,_,_,_,whole,_⟩ := hs_exact_table_restrict r h nn
  exact whole.mp (extend ψ s c ⟨a,b,test⟩)

/-- On a single selected pair, record the recovery of proofs from
    measured first returns along with the criterion for completeness.
    The full search rule occurs inside an equivalence only. -/
theorem sr_fold_record (r : ReturnsAt K e f o) (h : hs_exact_exchange (Links K) e o) :
    let Q := Links K
    let L := hs_dual K
    let result := Concise.ContactInput.datum Q ∧ rax_solution Q e K L ∧
      sr_recovery Q e o K L ∧
      (∀ φ, Supported φ → formulaRegisters φ = [] → ∀ d, ro_positive Q e o d →
        ∀ n x, rnum_at Q e o n x →
          let R := fun k => hs_exact_slice Q e (scThreshold (fun _ => 0) φ k = true)
          (sr_motion Q e o K L φ d x x e e ↔
            Concise.ContactInput.datum (R n) ∧ ∀ m, Concise.ContactInput.datum (R m) → n ≤ m)) ∧
      (scOne_complete ↔
        ∀ φ, Supported φ → formulaRegisters φ = [] →
          let Y := {x // Aligned Q e x ∨ scThreshold_hit φ}
          let R := hs_exact_slice Q e (scThreshold_hit φ)
          let U := fun x y z : Y => K x.val y.val z.val
          (∃ a b, hs_exact_local R a b) → WholeComparison U) ∧
      ∀ Z T, pure_chain K L Z T → (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z)
    result ∧ pure_record K (pure_record L result) ∧
      ∀ T, pure_chain K L result T → VerifiedBit K T ∧ VerifiedBit L T := by
  intro Q L result
  have datum := hs_exact_exchange_datum.mpr ⟨e,o,h⟩
  have s := (hs_exact_admission r).mp datum
  have pin : DistinctAxis Q e := fun {_ _} rx yx => r.spine.axis rx yx
  obtain ⟨z,g,M,D,P,w⟩ := (rax_recover.mp s).1
  have zo := r.spine.pin (ra_origin w)
  subst z
  have read := sr_ratio_readings s
  have built : result :=
    ⟨datum,s,sr_recovery_build w read pin,
      fun _ hs hc _ pd _ _ v => (sr_fold_motion w read pin hs hc pd v).2,
      scOne_agree.symm.trans (sr_fold_rule r h),hs_exact_readback s⟩
  exact ⟨built,(au_both (rax_solution_iff.mp s)).mpr built,hs_exact_register result built X Q e K L s⟩

/-- Select one table before choosing the formula or the budget. -/
theorem sr_fold_model :
    ∃ (Y : Type) (F : Y → Y → Y → Prop) (i j z : Y),
      ReturnsAt F i j z ∧ hs_exact_exchange (Links F) i z ∧
      sr_recovery (Links F) i z F (hs_dual F) ∧
      ∀ φ, Supported φ → formulaRegisters φ = [] →
        let R := hs_exact_slice (Links F) i (scThreshold_hit φ)
        (Concise.ContactInput.datum R ↔ ∃ p : TraceProof, infer p = some φ) ∧
        (∀ ρ, numberFormula ρ φ → hs_exact_table_slice F i z (scThreshold_hit φ)) := by
  obtain ⟨_,_,i,U,V,s,pin⟩ := hs_exact_geometry_entry
  have input := hs_exact_criterion.mpr ⟨i,U,V,s,pin⟩
  obtain ⟨_,_,_,Y,F,_,a,_,_,_,_,_,_,_,_,_,whole,point,j,z,r⟩ := hs_exact_separate input
  have datum := (hs_exact_admission_point whole).mpr point
  have axis : DistinctAxis (Links F) a := fun {_ _} rx yx => r.spine.axis rx yx
  have scan := hs_exact_scan_build (hs_exact_rows_identity.mp datum).1 r.spine.unit axis r.spine.origin
  have full := hs_exact_exchange_iff.mpr ⟨scan,r.spine.unit⟩
  exact ⟨Y,F,a,j,z,r,full,(sr_fold_record r full).1.2.2.1,
    fun φ hs hc => ⟨(hs_exact_slice_truth full _).trans (scThreshold_trace φ hs hc),
      fun ρ t => hs_exact_table_restrict r full (scThreshold_possible φ hs hc ρ t)⟩⟩

#print axioms sr_fold_table
#print axioms sr_fold_rule
#print axioms sr_fold_record
#print axioms sr_fold_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
