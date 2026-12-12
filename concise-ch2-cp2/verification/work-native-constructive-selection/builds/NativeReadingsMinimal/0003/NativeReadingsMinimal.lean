import NativeSevenReadings
import NativeDimensionOmissions

/-! Within these seven readings, every single omission permits a fixed
assignment and a chart that agree on the remaining six but fail to agree
everywhere. Minimality here is under inclusion. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace Concise.NativeReadingsMinimal
open NativeIncidenceClaims
open NativeSelection (Vec)
open NativeRelationSelection (Relation orthogonal)
open NativeIncidence (line)
open NativeDirectUpdate (Fixed)
open NativeIndependentChecks
open NativeGeometricClaims (Represents)
open NativeConstructiveBridge (Seven seven_iff)
variable {m : Nat} {u v : Vec m} {P : Relation m} {b : Nat → Bool}

def slots : List Nat := [11,12,15,25,3,0,2]

def Agrees (xs : List Nat) (u v : Vec m) (P : Relation m) (b : Nat → Bool) :=
  ∀ j, j ∈ xs → (b j=true ↔ holds u v P j)

theorem sufficient (hf : Fixed b) : Agrees slots u v P b ↔ Represents u v P b := by
  constructor
  · intro h
    exact (seven_iff hf).mp ⟨⟨h 11 (by decide),h 12 (by decide),h 15 (by decide),
      h 25 (by decide),h 3 (by decide)⟩,h 0 (by decide),h 2 (by decide)⟩
  · exact fun h j _ => h j

def Omission (i : Nat) := ∃ (m : Nat) (u v : Vec m) (P : Relation m) (b : Nat → Bool),
  Fixed b ∧ ∀ j, j ∈ slots → ((b j=true ↔ holds u v P j) ↔ j≠i)

private theorem dim0 : holds u v P 11 ↔ m≠0 := Iff.rfl
private theorem dim1 : holds u v P 12 ↔ m≠1 := Iff.rfl
private theorem dim2 : holds u v P 15 ↔ m≤2 := Iff.rfl

private theorem atOne : Omission 11 ∧ Omission 15 := by
  obtain ⟨u,v,P,hm,hr,hl⟩ := NativeDimensionOmissions.one
  have hz : ¬ ∀ t, orthogonal (line u v t) u := fun h => hl (h 1)
  change holds u v P 0 at hm
  change holds u v P 2 at hr
  change ¬ holds u v P 3 at hl
  change ¬ holds u v P 25 at hz
  refine ⟨⟨1,u,v,P,withoutA,fixedA,?_⟩,⟨1,u,v,P,withoutB,fixedB,?_⟩⟩
  all_goals simp [slots,or_imp,forall_and,hm,hr,hl,hz,dim0,dim1,dim2]
  all_goals decide

private theorem atZero : Omission 12 := by
  obtain ⟨u,v,P,hm,hr,hl⟩ := NativeDimensionOmissions.zero
  have hz : ¬ ∀ t, orthogonal (line u v t) u := fun h => hl (h 1)
  change holds u v P 0 at hm
  change holds u v P 2 at hr
  change ¬ holds u v P 3 at hl
  change ¬ holds u v P 25 at hz
  refine ⟨0,u,v,P,withoutA,fixedA,?_⟩
  simp [slots,or_imp,forall_and,hm,hr,hl,hz,dim0,dim1,dim2]
  decide

private theorem relations : Omission 0 ∧ Omission 2 := by
  obtain ⟨u,v,P,Q,hf,h₅,_,hp,hn,hr,hq⟩ := NativeConstructiveBridge.controls
  have hl := (NativeConstructiveBridge.five_iff.mp ⟨hf,h₅⟩).2.2
  have hz (R : Relation 2) : holds u v R 25 := hl
  have ht (R : Relation 2) : holds u v R 3 := hl 1
  change holds u v P 0 at hp
  change ¬ holds u v P 2 at hn
  change holds u v Q 2 at hr
  change ¬ holds u v Q 0 at hq
  refine ⟨⟨2,u,v,Q,fullBits,hf,?_⟩,⟨2,u,v,P,fullBits,hf,?_⟩⟩
  · simp [slots,or_imp,forall_and,hr,hq,ht,hz,dim0,dim1,dim2]
    decide
  · simp [slots,or_imp,forall_and,hp,hn,ht,hz,dim0,dim1,dim2]
    decide

end Concise.NativeReadingsMinimal
