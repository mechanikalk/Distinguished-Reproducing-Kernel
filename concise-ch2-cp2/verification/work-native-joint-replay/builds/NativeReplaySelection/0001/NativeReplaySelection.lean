import NativeReplayStores

/-! The two criteria on actual point functions. One tests local
point diagrams. The other asks that the interpreted claims be
inhabited and each be provable from other true claims. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeRelationSelection (orthogonal)
open NativeFourFamilySearch (Candidate Search)
open NativeClaimRecovery (Recoverable)
variable {X : Type} {Q : X → X → Prop} {e f i : X}
universe u

def SelfSupporting (k j : X → X → X) :=
  let Q := Incidence k
  ∃ e f i, Recoverable rules (meaning Q e f i) ∧
    (∃ n, meaning Q e f i n) ∧ Secants Q e f k j

theorem live_point : Live Q e f i ↔ PointGround Q e f i :=
  live_iff.trans point_ground_iff.symm

theorem support_iff (k j : X → X → X) : SelfSupporting k j ↔ PointPair k j := by
  constructor
  · rintro ⟨e,f,i,h,x,a⟩
    exact ⟨e,f,i,(recoverable_iff.mp ⟨h,x⟩).point,a⟩
  · rintro ⟨e,f,i,h,a⟩
    obtain ⟨r,x⟩ := recoverable_iff.mpr h.ground
    exact ⟨e,f,i,r,x,a⟩

theorem exact_iff (Q : X → X → Prop) :
    (∃ e f i, Live Q e f i) ↔ ∃ k j, SelfSupporting k j ∧ Incidence k=Q := by
  simp only [live_point,support_iff,point_return]

def PointReturn (m : Nat) := ∃ k j, PointPair k j ∧ Incidence k=(@orthogonal m)

theorem point_dimension (m : Nat) : PointReturn m ↔ m=2 := by
  simpa only [PointReturn,HasReturn,point_pair_iff] using return_dimension m

theorem selection (c : Candidate) : Search.{u} PointReturn c ↔ c=.complex 2 := by
  rw [NativeFourFamilySearch.only_complex]
  constructor
  · rintro ⟨m,rfl,h⟩
    exact congrArg Candidate.complex ((point_dimension _).mp h)
  · rintro rfl
    exact ⟨2,rfl,(point_dimension _).mpr rfl⟩

theorem support_witness (s t : Bool) :
    ∃ (X : Type) (k j : X → X → X), SelfSupporting k j ∧
      (Negative k ↔ s=false) ∧ (Negative j ↔ t=false) := by
  obtain ⟨X,k,j,h,hs,ht⟩ := point_witness s t
  exact ⟨X,k,j,(support_iff _ _).mpr h,hs,ht⟩

#print axioms support_iff
#print axioms exact_iff
#print axioms point_dimension
#print axioms selection
#print axioms support_witness
end Concise.NativeIncidenceDiagram.Journal
