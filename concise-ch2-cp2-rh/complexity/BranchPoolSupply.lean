import BranchPoolInclude

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Use the one-mark signal and scan only a set
    meeting every multiple marking. The same product is read
    on the original union even when the signal is negative. -/
theorem branch_pool_supply (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let delivers := fun C J h L => ∃ V, inquiries C J h V ∧ ∀ F, C F → agreeable L F (V F)
    let returnBit := fun d R F (T : X → X → Prop) => T e e ↔ finds d R F
    let poolTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let poolTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W i j, poolTerm d R W ∧ ∀ F, binary d R F → (W F i j ↔ B F)
    let poolBound := fun d R (C : ((X → X → Prop) → Prop) → Prop) h =>
      ¬ ro_less Q e o h d ∨ ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧
        rc_count Q e o k ∧ indexed k H ∧ ro_less Q e o k h ∧
        ∀ F, C F → (∀ A, H A → ¬ F A) → sparse d R F
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C, (∀ F, C F → binary d R F) →
        ∀ h, rc_count Q e o h → poolBound d R C h → delivers C (poolTests d R) h (returnBit d R) := by
  intro equal move stage level stable binary finds indexed blank named
  intro sparse raw flip inquiries agreeable delivers returnBit poolTerm poolTests poolBound
  let markTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ A, level d R A ∧ ∀ F, B F ↔ F A
  intro t n d two power R r C inputs h hh bound
  have tests := branch_inquiry_parents Q e o d R C inputs
  have keep := branch_pool_include w ee back face sq miss turn t n d two power R r C
  obtain ⟨labels,zero,_⟩ := branch_inquiry_bit Q e o ee d R C
  rcases bound with room|⟨H,k,test,inside,hk,idx,low,quiet⟩
  · exact keep h _ (branch_inquiry_supply w ee d R C _ inputs tests h hh _
      (branch_inquiry_full w ee t n d two power R r C h _ labels zero room))
  rcases rc_cases hh with eq|⟨i,hi,step⟩
  · exact ((branch_bounds w k hk).1.2 (ro_lt_rows w low am_refl eq)).elim
  have room : ¬ ro_less Q e o i k := by
    intro bad
    rcases branch_cut_successor w hi step hk low with lt|eq
    · exact ro_reverse w lt bad
    exact ro_strict w bad (am_rev eq)
  let B := fun F => sparse d R F ∧ finds d R F
  let later := fun F U => ¬ B F → returnBit d R F U
  obtain ⟨T,no⟩ := zero
  have scan : delivers C (markTests d R) i later := by
    refine branch_inquiry_supply w ee d R C _ inputs tests i hi later
      ⟨H,k,T,test,inside,hk,room,idx,?_,?_⟩
    · intro F f none U eq off
      exact no F f (fun yes => off ⟨quiet F f none,yes⟩) U eq
    intro A a
    obtain ⟨U,label⟩ := labels A (inside A a)
    exact ⟨U,fun F f hit Y eq _ => label F f hit Y eq⟩
  obtain ⟨Z,path,last⟩ := keep _ _ scan
  obtain ⟨_,ask,bit⟩ := branch_pool_tests w ee back face sq miss turn t n d two power R r
  let W := fun F u v => (B F ∧ Q u v) ∨ (¬ B F ∧ Z F u v)
  have gate (F : (X → X → Prop) → Prop) := branch_gate X (B F) (B F) Q (Z F) Q (Z F)
  refine ⟨W,?_,?_⟩
  · intro P leaf split
    exact split i h B (fun _ => Q) Z W hi step ask (leaf i Q hi) (path P leaf split)
      (fun F _ => ⟨(gate F).1,(gate F).2.1⟩)
  intro F f U eq
  rcases bit F (inputs F f) with yes|absent
  · exact ⟨fun _ => yes.2,fun _ => (eq e e).mp (((gate F).1 yes e e).mpr ee)⟩
  exact last F f U (fun x y => ((gate F).2.1 absent x y).symm.trans (eq x y)) absent

#print axioms branch_pool_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
