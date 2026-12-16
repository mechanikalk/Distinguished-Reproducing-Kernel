import ReturnTransverseLabGeometry

/-! Verify the exact contact input on a skew Hermitian plane. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.TransverseLab
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {F : Type} [Skew F]

/-- This implication uses no model assumptions. The old test on
simultaneous motions propagates to all paired motions, on the original
incidence relation, regardless of which mark was used. -/
theorem all_orders {X : Type} {R A B C D : X → X → Prop} {x y z : X}
    (ok : cpx_datum R) (a : sc_pair R A B) (c : sc_pair R C D)
    (ac : Chain A C x y) (ca : Chain C A x z) : SameRow R y z := by
  have k := cpx_exact.mp ok
  obtain ⟨e,o,M,h⟩ := k.2
  have frame := rdr_marked.mp h
  obtain ⟨symm,T,G,t,g⟩ := cf_marked.mp ⟨M,oc_forward frame⟩
  have process := (uc_before symm t g).mp
    ((oc_products frame).mp ((rdr_products frame).mp k.1))
  exact (lm_twist_row symm t).mp (uc_pairs process ((phl_pair symm t g).mp c)
    ((phl_pair symm t g).mp a) ac ca)

/-- Evaluate two left scalar actions on the first basis vector.
The conclusion applies even if the solution uses different marks. -/
theorem forces_commutation (ok : cpx_datum (Q (F:=F))) (a b : F) : a*b=b*a := by
  rcases Skew.dec a 𝟬 with rfl|na
  · rw [zero_mul,mul_zero]
  rcases Skew.dec b 𝟬 with rfl|nb
  · rw [zero_mul,mul_zero]
  have eq : sm a (sm b pe) = sm b (sm a pe) :=
    row_eq (all_orders ok (scalar_pair nb) (scalar_pair na)
      (x:=pe) ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl⟩)
  rw [sm_mul,sm_mul] at eq
  have k : (a*b)*𝟭=(b*a)*𝟭 := congrArg Prod.fst eq
  rw [mul1,mul1] at k
  exact k

/-- Every skew model passes all pre-cycle tests. A single witness of
noncommutation excludes the full datum for all possible marks. -/
theorem obstruction (ab : ∃ a b : F, Skew.mul a b ≠ Skew.mul b a) :
    cpx_base (Q (F:=F)) pe po (act shift) ∧ rg_recur Q (act (shift (F:=F))) ∧
    ¬ cpx_datum (Q (F:=F)) := by
  obtain ⟨a,b,ne⟩ := ab
  exact ⟨contact_base,no_fixed,fun ok => ne (forces_commutation ok a b)⟩

/-- A noncommuting model refutes a universal derivation of the cycle
from the base and recurrence. -/
theorem separation (ab : ∃ a b : F, Skew.mul a b ≠ Skew.mul b a) :
    ∃ (X : Type) (R : X → X → Prop) (e o : X) (M : X → X → Prop),
      cpx_base R e o M ∧ rg_recur R M ∧ ¬ cpx_datum R :=
  ⟨Pt F,Q,pe,po,act shift,obstruction ab⟩

#print axioms all_orders
#print axioms forces_commutation
#print axioms obstruction
#print axioms separation
end Concise.TransverseLab
