import BranchSparsePrice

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

/-- One orientation works on every recovered level. Compare
    the input supplied by a table, the input with a reserve and the
    independent marks. The two maximal-domain criteria concern every
    table satisfying the entry rule on the admitted inputs alone. -/
theorem branch_sparse_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let skip := fun A (F : (X → X → Prop) → Prop) U => F U ∧ ¬ equal A U
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let answersAny := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → appears d R F (unpack (W F))
    let saysYes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, C F → C G → equal (unpack (W F)) (unpack (W G)) → (finds d R F ↔ finds d R G)
    let reserve := fun (A T : X → X → Prop) i j => T i j ∨ blank T ∧ A i j
    let sendsChild := fun d m R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop)
        (get : (X → X → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ T, equal (unpack (W F)) T → level m R (get T) ∧
        (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let withReserve := fun d R A F => binary d R F ∧ sparse d R (skip A F)
    let canDecide := fun d R C => ∃ W, takes d R C W ∧ saysYes d R C W
    let canPick := fun d m R C => ∃ W get, takes d R C W ∧ sendsChild d m R C W get
    let agreesThere := fun (C : ((X → X → Prop) → Prop) → Prop)
        (Y Z : ((X → X → Prop) → Prop) → X → X → Prop) => ∀ F, C F → equal (Y F) (Z F)
    ∃ t lift, IntrinsicSum Q e e t ∧ orients lift ∧
      ∀ n d, rpow_at Q e o t n d → ∃ p m, rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
        IntrinsicSum Q d d m ∧ ∀ R, SameViews Q R →
          (∃ A, level d R A ∧ takes d R (oneSource d R) (stream d R lift) ∧
            answersAny d R (oneSource d R) (stream d R lift) ∧
            saysYes d R (oneSource d R) (stream d R lift) ∧
            sendsChild d m R (oneSource d R) (stream d R lift) (fun T => lift (reserve A T))) ∧
          (∀ C, basic d R C → (∀ F, C F → binary d R F) →
            (canDecide d R C ↔ ∀ F, C F → oneSource d R F) ∧
            (canPick d m R C ↔ ∃ A, level d R A ∧ ∀ F, C F → withReserve d R A F)) ∧
          (∀ A, level d R A → canPick d m R (withReserve d R A) ∧
            (canDecide d R (withReserve d R A) ↔ ¬ ro_less Q e o e d)) ∧
          (canDecide d R (binary d R) ↔ ¬ ro_less Q e o e d) ∧
          (canPick d m R (binary d R) ↔ ¬ ro_less Q e o e p) ∧
          ∀ h W, direct d R h W →
            (agreesThere (oneSource d R) W (fun F => unpack (stream d R lift F)) →
              ¬ ro_less Q e o h d) ∧
            (∀ A, level d R A →
              agreesThere (oneSource d R) W (fun F => reserve A (unpack (stream d R lift F))) →
                ¬ ro_less Q e o h p) := by
  intro equal move stage level stable binary finds opposite cross paired
  intro query target forbid avoids blank named root orients direct off
  intro point stream sparse basic localCells skip unpack contact appears takes
  intro answersAny saysYes reserve sendsChild oneSource withReserve canDecide canPick agreesThere
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨lift,up⟩ := branch_orientation w ee face turn
  refine ⟨t,lift,two,up,?_⟩
  intro n d power
  obtain ⟨m,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨hd,nz,_⟩ := branch_count w two power
  rcases rc_cases hd with zero|⟨p,hp,pd⟩
  · exact (nz zero).elim
  refine ⟨p,m,hp,pd,dd,?_⟩
  intro R r
  have dom := branch_sparse_domain w ee back face sq miss turn t n d two power R r
  obtain ⟨A,a⟩ := dom.2.2.2.2
  obtain ⟨entry,all,test,get⟩ :=
    branch_sparse_together w ee back face sq miss turn t n d m two power dd R r lift up
  obtain ⟨full,small,res⟩ :=
    branch_sparse_limits w ee back face sq miss turn t n d m p two power dd hp pd R r
  refine ⟨⟨A,a,entry,all,test,get A a⟩,?_,res,full,small,
    branch_sparse_price w ee back face sq miss turn t n d p two power hp pd R r lift up⟩
  intro C base inputs
  have check := (branch_sparse_decision w ee back face sq miss turn t n d
    two power R r C base inputs).1
  have solve := (branch_sparse_witness w ee back face sq miss turn t n d m
    two power dd R r C base inputs).1
  have native := branch_sparse_native w ee back face sq miss turn t n d two power R r
  refine ⟨check.trans ⟨?_,fun h F z => dom.2.2.1 F (h F z)⟩,solve.trans ⟨?_,?_⟩⟩
  · exact fun h F z => ⟨inputs F z,(native F (inputs F z)).1.mp (h F z)⟩
  · rintro ⟨U,u,h⟩
    exact ⟨U,u,fun F z => ⟨inputs F z,h F z⟩⟩
  rintro ⟨U,u,h⟩
  exact ⟨U,u,fun F z => (h F z).2⟩

#print axioms branch_sparse_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
