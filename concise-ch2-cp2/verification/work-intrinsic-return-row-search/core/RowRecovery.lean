import RowMotion
import ReturnRowLiteral
import ReturnOneLiteral
import ReturnSingleLiteral
import RowAreaResults

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Drk.Logicality.NativeArithmetic
open Concise.ConstructiveScope

variable {X : Type} {Q R M D P : X → X → Prop}
variable {e o f x y z : X} {K L : X → X → X → Prop}

open Concise.ConstructiveTraceChecker (infer)

variable {φ ψ : NFormula} {d : X}

/-- The two old readings are extremal. They are realized by actual
    closed formulas, with exactly the same possible movements, at
    every positive target, even when compared on different faces. -/
theorem sr_motion_extremes (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pin : DistinctAxis Q e)
    (hs : Supported φ) (hc : formulaRegisters φ = []) :
    ∃ low high, scFin_Wide low ∧ formulaRegisters low = [] ∧
      Supported high ∧ formulaRegisters high = [] ∧
      (∀ d, ro_positive Q e o d → ∀ x y a b,
        (sr_motion Q e o K L low d x y a b ↔ sr_motion Q e o K L φ d x y a b) ∧
        (sr_motion Q e o K L high d x y a b ↔ sr_motion Q e o K L φ d x y a b)) ∧
      ∀ R, sr_agree R Q → ∀ σ,
        (sr_formula R e o σ low ↔ sr_positive R e o σ φ) ∧
        (sr_formula R e o σ high ↔ ¬ ¬ sr_positive R e o σ φ) := by
  obtain ⟨j,row,u,fin,cl,ok,cu,run⟩ := scCut_extremes hs hc
  have wide := scFin_Wide.existsReg j (scFin_widen fin)
  obtain ⟨lower,upper,same⟩ := run (fun _ => 0)
  refine ⟨_,u,wide,cl,ok,cu,?_,?_⟩
  · intro d pd x y a b
    exact ⟨(sr_motion_profile w read pin pd (scFin_supported wide) cl hs hc).mpr
        (fun n => (same n).1) x y a b,
      (sr_motion_profile w read pin pd ok cu hs hc).mpr (fun n => (same n).2) x y a b⟩
  intro R g σ
  have t := sr_positive_trace w g hs hc σ
  exact ⟨(sr_closed w g _ cl σ _).trans (lower.trans t.symm),
    (sr_closed w g _ cu σ _).trans (upper.trans
      ⟨fun nn no => nn (fun p => no (t.mpr p)),fun nn no => nn (fun p => no (t.mp p))⟩)⟩

/-- A local form of the open question. The condition on the right
    uses only the original truth interpretation and observations of
    the four entries of a movement. There are no proof objects there. -/
theorem sr_motion_local (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pin : DistinctAxis Q e)
    (pd : ro_positive Q e o d) (hs : Supported φ) (hc : formulaRegisters φ = []) :
    (∀ σ, sr_formula (Links K) e o σ φ → sr_positive (Links K) e o σ φ) ↔
    ∀ ψ, Supported ψ → formulaRegisters ψ = [] →
      (∀ x y a b, sr_motion Q e o K L φ d x y a b ↔ sr_motion Q e o K L ψ d x y a b) →
      ∀ σ τ, sr_formula (Links K) e o σ φ → sr_formula (Links L) e o τ ψ := by
  obtain ⟨k,l⟩ := (tl_formula w).mp read
  obtain ⟨u,v⟩ := sr_faces w k l
  let zero : Nat → Nat := fun _ => 0
  constructor
  · intro get ψ s c same σ τ h
    obtain ⟨p,t⟩ := (sr_positive_trace w u hs hc σ).mp (get σ h)
    have stages := (sr_motion_profile w read pin pd hs hc s c).mp same
    obtain ⟨q,r,_⟩ := scCut_transfer hs hc s c zero stages p t
    exact (sr_closed w v _ c τ zero).mpr (Concise.ConstructiveSoundness.trace_sound q ψ r zero)
  intro preserve σ h
  obtain ⟨low,_,wide,cl,_,_,same,meaning⟩ := sr_motion_extremes w read pin hs hc
  have r := preserve low (scFin_supported wide) cl (fun x y a b => (same d pd x y a b).1.symm) σ σ h
  have pos := (meaning _ v σ).1.mp r
  exact (sr_positive_trace w u hs hc σ).mpr ((sr_positive_trace w v hs hc σ).mp pos)

/-- Every test uses the original syntax and both tables at one mark.
    Completeness for the direct universal reading and for the earlier
    guarded fragment is unconditional given the pair. For arbitrary
    old readings the exact missing preservation rule is displayed. -/
def sr_recovery (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  ∀ d, ro_positive Q e o d →
    (∀ φ, Supported φ → formulaRegisters φ = [] →
      (∀ x, rc_count Q e o x → ∃ y a b, sr_motion Q e o K L φ d x y a b) ∧
      (∀ x y a b, sr_motion Q e o K L φ d x y a b → (a=b ↔ a=e) ∧ (a=b ↔ x=y)) ∧
      (∀ σ, (sr_positive (Links K) e o σ φ ↔ ∃ p : TraceProof, infer p = some φ) ∧
        (sr_positive (Links L) e o σ φ ↔ ∃ x y a, sr_motion Q e o K L φ d x y a a) ∧
        (sr_positive (Links K) e o σ φ ↔ sr_positive (Links L) e o σ φ) ∧
        (scFin_Wide φ → sr_formula (Links K) e o σ φ →
          ∃ p : TraceProof, infer p = some φ))) ∧
    (scOne_complete ↔ ∀ φ ψ, Supported φ → formulaRegisters φ = [] →
      Supported ψ → formulaRegisters ψ = [] →
      (∀ x y a b, sr_motion Q e o K L φ d x y a b ↔ sr_motion Q e o K L ψ d x y a b) →
      ∀ σ τ, sr_formula (Links K) e o σ φ ↔ sr_formula (Links L) e o τ ψ)

theorem sr_recovery_build (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pin : DistinctAxis Q e) :
    sr_recovery Q e o K L := by
  obtain ⟨k,l⟩ := (tl_formula w).mp read
  obtain ⟨u,v⟩ := sr_faces w k l
  intro d pd
  constructor
  · intro φ hs hc
    refine ⟨?_,?_,?_⟩
    · intro x c
      obtain ⟨n,p⟩ := rnum_cover c
      exact (sr_motion_read w read pin pd hs hc p).1
    · intro x y a b m
      obtain ⟨n,p⟩ := rnum_cover ((sr_count u e o x).mp m.1.1)
      have law := (sr_motion_read w read pin pd hs hc p).2 y a b m
      exact ⟨law.1,law.2.1⟩
    intro σ
    have left := sr_positive_trace w u hs hc σ
    have right := sr_positive_trace w v hs hc σ
    exact ⟨left,right.trans (sr_motion_trace w read pin pd hs hc).symm,left.trans right.symm,
      fun wide h => scFin_derivation (fun _ => 0) φ wide hc ((sr_closed w u _ hc σ _).mp h)⟩
  apply scOne_agree.symm.trans
  constructor
  · intro solve φ ψ s c t r same σ τ
    have both {A : X → X → Prop} (g : sr_agree A Q) {χ : NFormula}
        (h : Supported χ) (closed : formulaRegisters χ = []) (env : Nat → X → Prop) :
        sr_formula A e o env χ ↔ ∃ x y a, sr_motion Q e o K L χ d x y a a := by
      apply Iff.trans _ (sr_motion_trace w read pin pd h closed).symm
      have val := sr_closed w g χ closed env (fun _ => 0)
      exact ⟨fun x => solve χ h closed _ (val.mp x),
        fun ⟨p,ok⟩ => val.mpr (Concise.ConstructiveSoundness.trace_sound p χ ok _)⟩
    apply (both u s c σ).trans
    apply Iff.trans _ (both v t r τ).symm
    exact ⟨fun ⟨x,y,a,h⟩ => ⟨x,y,a,(same x y a a).mp h⟩,
      fun ⟨x,y,a,h⟩ => ⟨x,y,a,(same x y a a).mpr h⟩⟩
  intro keep φ s c ρ truth
  let σ : Nat → X → Prop := fun _ _ => False
  have lift := (sr_motion_local w read pin pd s c).mpr
    (fun ψ t r same α β => (keep φ ψ s c t r same α β).mp)
  exact (sr_positive_trace w u s c σ).mp (lift σ ((sr_closed w u φ c σ ρ).mpr truth))

/-- Select the original observation pair once, before the formula,
    count, target, direction of reading or length of record is chosen. -/
theorem sr_recovery_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧ ro_positive Q e o e ∧
      Concise.ContactInput.observe Q e K L ∧
      (∀ U V, Concise.ContactInput.observe Q e U V →
        (∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z)) ∧
      sr_recovery Q e o K L ∧ pure_record K (pure_record L (sr_recovery Q e o K L)) ∧
      ∀ T, pure_chain K L (sr_recovery Q e o K L) T → T := by
  obtain ⟨e,⟨o,f,M,D,P,w⟩,pin⟩ := rw_comparison.mp (op_prior.mpr h)
  obtain ⟨K,L,p⟩ := rax_exists w
  have s : rax_solution Q e K L := rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,p⟩
  have built := sr_recovery_build w (sr_ratio_readings s) pin
  exact ⟨e,o,K,L,s,pin,ro_unit w,(rax_literal w).mpr p,
    fun _ _ t => rax_rigid w p ((rax_literal w).mp t),built,
    (au_both (rax_solution_iff.mp s)).mpr built,rax_register _ built X Q e K L s⟩

theorem sr_recovery_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Concise.ContactInput.datum Q ∧ rax_solution Q e K L ∧ ro_positive Q e o e ∧
      sr_recovery Q e o K L ∧ pure_record K (pure_record L (sr_recovery Q e o K L)) := by
  obtain ⟨X,Q,h⟩ := sgl_exists
  obtain ⟨e,o,K,L,s,_,unit,_,_,laws,record,_⟩ := sr_recovery_datum h
  exact ⟨X,Q,e,o,K,L,h,s,unit,laws,record⟩

#print axioms sr_motion_extremes
#print axioms sr_motion_local
#print axioms sr_recovery
#print axioms sr_recovery_build
#print axioms sr_recovery_datum
#print axioms sr_recovery_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
