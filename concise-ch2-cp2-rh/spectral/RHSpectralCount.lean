import RHSpectralIndex


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C U V W : X × X} {R S T Z : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ u₃ u₄ : ι → X}

variable {κ : Type} {J : κ → Prop} {G : (κ → X → Prop) → X → Prop}
variable {F : κ → ι → X} {vals : κ → X} {α β γ δ : κ}

variable {S : κ → Prop}

/-- Finite search is constructive. Equality is needed only on the
    enumerated labels, where bi_cases supplies it. -/
theorem spectral_find (enum : IndexSum Q o J G)
    (test : ∀ i, J i → S i ∨ ¬ S i) :
    (∃ i, J i ∧ S i) ∨ ∀ i, J i → ¬ S i := by
  refine enum (fun B _ => (∀ i, B i → S i ∨ ¬ S i) →
    (∃ i, B i ∧ S i) ∨ ∀ i, B i → ¬ S i) (fun _ => .inr (fun _ h => h.elim)) ?_ test
  intro B H i ih _ dec
  rcases ih (fun j hj => dec j (.inl hj)) with ⟨j,hj,t⟩|no
  · exact .inl ⟨j,.inl hj,t⟩
  rcases dec i (.inr rfl) with hit|gone
  · exact .inl ⟨i,.inr rfl,hit⟩
  right
  rintro j (hj|rfl)
  · exact no j hj
  exact gone

theorem spectral_skip (enum : IndexSum Q o J G)
    (test : ∀ i, J i → S i ∨ ¬ S i) (ha : J α) :
    ∀ i, J i → (S i ∧ α ≠ i) ∨ ¬ (S i ∧ α ≠ i) := by
  intro i hi
  rcases test i hi with s|ns
  · rcases bi_cases enum ha hi with eq|ne
    · exact .inr (fun h => h.2 eq)
    exact .inl ⟨s,ne⟩
  exact .inr (fun h => ns h.1)

theorem spectral_cover_one (enum : IndexSum Q o J G)
    (test : ∀ i, J i → S i ∨ ¬ S i)
    (exclude : ∀ {a b}, (J a ∧ S a) → (J b ∧ S b) →
      a ≠ b → False) :
    (∀ i, J i → ¬ (S i)) ∨
    ∃ a, (J a ∧ (S a)) ∧
      ∀ i, J i → (S i) → a = i := by
  rcases spectral_find enum test with ⟨a,ha⟩|no
  · right
    refine ⟨a,ha,?_⟩
    intro i hi si
    exact (bi_cases enum ha.1 hi).resolve_right (exclude ha ⟨hi,si⟩)
  exact .inl no

theorem spectral_cover_two (enum : IndexSum Q o J G)
    (test : ∀ i, J i → S i ∨ ¬ S i)
    (exclude : ∀ {a b c}, (J a ∧ S a) → (J b ∧ S b) → (J c ∧ S c) →
      a ≠ b → a ≠ c → b ≠ c → False) :
    (∀ i, J i → ¬ (S i)) ∨
    ∃ a b, (J a ∧ (S a)) ∧ (J b ∧ (S b)) ∧
      ∀ i, J i → (S i) → a = i ∨ b = i := by
  rcases spectral_find enum test with ⟨a,ha⟩|no
  · right
    rcases spectral_find enum (spectral_skip enum test ha.1) with ⟨b,hb,sb,ab⟩|rest
    · refine ⟨a,b,ha,⟨hb,sb⟩,?_⟩
      intro i hi si
      rcases bi_cases enum ha.1 hi with eq|ai
      · exact .inl eq
      exact .inr ((bi_cases enum hb hi).resolve_right (exclude ha ⟨hb,sb⟩ ⟨hi,si⟩ ab ai))
    exact ⟨a,a,ha,ha,fun i hi si =>
      .inl ((bi_cases enum ha.1 hi).resolve_right (fun ai => rest i hi ⟨si,ai⟩))⟩
  exact .inl no

theorem spectral_cover_three (enum : IndexSum Q o J G)
    (test : ∀ i, J i → S i ∨ ¬ S i)
    (exclude : ∀ {a b c d}, (J a ∧ S a) → (J b ∧ S b) → (J c ∧ S c) → (J d ∧ S d) →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False) :
    (∀ i, J i → ¬ (S i)) ∨
    ∃ a b c, (J a ∧ (S a)) ∧ (J b ∧ (S b)) ∧ (J c ∧ (S c)) ∧
      ∀ i, J i → (S i) → a = i ∨ b = i ∨ c = i := by
  rcases spectral_find enum test with ⟨a,ha⟩|no
  · right
    have next := spectral_skip enum test ha.1
    rcases spectral_find enum next with ⟨b,hb,sb,ab⟩|rest
    · rcases spectral_find enum (spectral_skip enum next hb) with ⟨c,hc,⟨sc,ac⟩,bc⟩|last
      · refine ⟨a,b,c,ha,⟨hb,sb⟩,⟨hc,sc⟩,?_⟩
        intro i hi si
        rcases bi_cases enum ha.1 hi with eq|ai
        · exact .inl eq
        rcases bi_cases enum hb hi with eq|bi
        · exact .inr (.inl eq)
        exact .inr (.inr ((bi_cases enum hc hi).resolve_right
          (exclude ha ⟨hb,sb⟩ ⟨hc,sc⟩ ⟨hi,si⟩ ab ac ai bc bi)))
      refine ⟨a,b,b,ha,⟨hb,sb⟩,⟨hb,sb⟩,?_⟩
      intro i hi si
      rcases bi_cases enum ha.1 hi with eq|ai
      · exact .inl eq
      exact .inr (.inl ((bi_cases enum hb hi).resolve_right (fun bi => last i hi ⟨⟨si,ai⟩,bi⟩)))
    exact ⟨a,a,a,ha,ha,ha,fun i hi si =>
      .inl ((bi_cases enum ha.1 hi).resolve_right (fun ai => rest i hi ⟨si,ai⟩))⟩
  exact .inl no

#print axioms spectral_find
#print axioms spectral_skip
#print axioms spectral_cover_one
#print axioms spectral_cover_two
#print axioms spectral_cover_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
