import BalanceChart

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionBalance
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)

open PhaseGrowth
variable {A : (Pt F → F) → F}

/-- Termwise equality, before summation, of the original and two
    differently normalized section factors at a single chart node. -/
theorem column_product (x v y : Pt F) (n : Nat) :
    let K := compactPoint (F:=F)
    let s := limitsAt (invDiag v) n
    (K v v).1*((K x v).1*s.1)*(s.2*(K v y).1) = (K x v).1*(K v y).1 := by
  intro K s
  obtain ⟨hq,_,_,inv⟩ := inv_data v
  have prod : s.1*s.2=invDiag v := (slope_facts hq n).2.2.2.2.2
  have bal : (K v v).1*(s.1*s.2)=𝟙 := by rw [prod]; exact inv
  calc
    _ = ((K v v).1*(s.1*s.2))*((K x v).1*(K v y).1) := by fring
    _ = _ := by rw [bal,one_mul]

/-- Each node may even use a different number of doublings. The
    original averaging rule reproduces every original comparison. -/
theorem section_reproduction (pos : Design.Positive A)
    (avg : Design.AverageLaw compactPoint A) (stages : Pt F → Nat) (x y : Pt F) :
    let K := compactPoint (F:=F)
    K x y = (A (fun v => let s := limitsAt (invDiag v) (stages v)
      (K v v).1*((K x v).1*s.1)*(s.2*(K v y).1)),𝟘) := by
  intro K
  refine (avg x y).trans (pair_eq ?_ rfl)
  exact Design.respects pos _ _ (fun v => (column_product x v y (stages v)).symm)

/-- Replacing the two columns by a common reading is legitimate when
    that reading exists. The normalization is exact at each old pair. -/
theorem folded_product (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (x v y : Pt F) (fit : Between (invDiag v) p) :
    let K := compactPoint (F:=F)
    (K v v).1*((K x v).1*p)*(p*(K v y).1) = (K x v).1*(K v y).1 ∧
    (K v v).1*(p*p†)=𝟙 := by
  intro K
  obtain ⟨cp,bal⟩ := (chart_meet uniq v p).mp fit
  have id : (K v v).1*(p*p)=𝟙 := bal
  refine ⟨?_,by rw [cone_fixed cp,id]⟩
  calc
    _ = ((K v v).1*(p*p))*((K x v).1*(K v y).1) := by fring
    _ = _ := by rw [id,one_mul]

#print axioms column_product
#print axioms section_reproduction
#print axioms folded_product
end Concise.FieldModel.SectionBalance
