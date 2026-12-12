import NativeSevenReadings
import NativeDimensionOmissions
import NativeLineOmissions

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

private theorem missing25 : Omission 25 := by
  obtain ⟨u,v,P,hm,hr,hl⟩ := NativeLineOmissions.miss
  have hz : ¬ ∀ t, orthogonal (line u v t) u := fun h => hl (h 1)
  change ¬ holds u v P 0 at hm
  change ¬ holds u v P 2 at hr
  change ¬ holds u v P 3 at hl
  change ¬ holds u v P 25 at hz
  refine ⟨2,u,v,P,withoutC,fixedC,?_⟩
  simp [slots,or_imp,forall_and,hm,hr,hl,hz,dim0,dim1,dim2]
  decide

private theorem missing3 : Omission 3 := by
  obtain ⟨u,v,P,hm,hr,hz⟩ := NativeLineOmissions.whole
  have hl : holds u v P 3 := hz 1
  change ¬ holds u v P 0 at hm
  change ¬ holds u v P 2 at hr
  change holds u v P 25 at hz
  refine ⟨2,u,v,P,withoutC,fixedC,?_⟩
  simp [slots,or_imp,forall_and,hm,hr,hl,hz,dim0,dim1,dim2]
  decide

theorem independent (i : Nat) (hi : i ∈ slots) : Omission i := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact atOne.1
  · exact atZero
  · exact atOne.2
  · exact missing25
  · exact missing3
  · exact relations.1
  · exact relations.2

def Determines (xs : List Nat) : Prop :=
  ∀ {n : Nat} (x y : Vec n) (Q : Relation n) (c : Nat → Bool),
    Fixed c → Agrees xs x y Q c → Represents x y Q c

theorem minimal (xs : List Nat) (hsub : ∀ i, i ∈ xs → i ∈ slots) :
    Determines xs ↔ ∀ i, i ∈ slots → i ∈ xs := by
  constructor
  · intro hd i hi
    obtain ⟨n,x,y,Q,c,hc,hx⟩ := independent i hi
    by_cases hm : i ∈ xs
    · exact hm
    · have agree : Agrees xs x y Q c :=
        fun j hj => (hx j (hsub j hj)).mpr (fun e => hm (e ▸ hj))
      exact False.elim (((hx i hi).mp (hd x y Q c hc agree i)) rfl)
  · intro hall n x y Q c hc ha
    exact (sufficient hc).mp (fun i hi => ha i (hall i hi))

#print axioms minimal
end Concise.NativeReadingsMinimal
