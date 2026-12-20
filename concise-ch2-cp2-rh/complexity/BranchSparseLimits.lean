import BranchSparseDomain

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

/-- On free markings the one-table thresholds are one parent
    for deciding and two for returning a witness. With a fixed
    reserve, a single additional independent mark separates the tasks. -/
theorem branch_sparse_limits (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let skip := fun A (F : (X → X → Prop) → Prop) U => F U ∧ ¬ equal A U
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let saysYes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, C F → C G → equal (unpack (W F)) (unpack (W G)) → (finds d R F ↔ finds d R G)
    let sendsChild := fun d m R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop)
        (get : (X → X → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ T, equal (unpack (W F)) T → level m R (get T) ∧
        (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    let withReserve := fun d R A F => binary d R F ∧ sparse d R (skip A F)
    let canDecide := fun d R C => ∃ W, takes d R C W ∧ saysYes d R C W
    let canPick := fun d m R C => ∃ W get, takes d R C W ∧ sendsChild d m R C W get
    ∀ t n d m p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      IntrinsicSum Q d d m → rc_count Q e o p → IntrinsicSum Q p e d →
      ∀ R, SameViews Q R →
        (canDecide d R (binary d R) ↔ ¬ ro_less Q e o e d) ∧
        (canPick d m R (binary d R) ↔ ¬ ro_less Q e o e p) ∧
        ∀ A, level d R A → canPick d m R (withReserve d R A) ∧
          (canDecide d R (withReserve d R A) ↔ ¬ ro_less Q e o e d) := by
  intro equal move stage level stable binary finds opposite cross paired
  intro query target forbid avoids blank named sparse localCells skip unpack
  intro takes saysYes sendsChild withReserve canDecide canPick
  intro t n d m p two power dd hp step R r
  obtain ⟨base,_,_,extra,A,a⟩ := branch_sparse_domain w ee back face sq miss turn t n d two power R r
  have decision := branch_sparse_decision w ee back face sq miss turn t n d two power R r
  have witness := branch_sparse_witness w ee back face sq miss turn t n d m two power dd R r
  have first := branch_sparse_index w d (level d R) (rc_succ hp step)
    (branch_index_level w ee t n d two power R r)
  have one (low : ¬ ro_less Q e o e d) (F : (X → X → Prop) → Prop) : sparse d R F :=
    fun U V u v _ _ => first.mpr low U V u v
  have pos : binary d R (fun _ => Q e e) :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩
  have rest (B : X → X → Prop) (b : level d R B) :
      ((∀ F, binary d R F → sparse d R (skip B F)) ↔ ¬ ro_less Q e o e p) := by
    obtain ⟨q,hq,qd,idx⟩ := branch_omit w ee t n d two power R B b
    have pq := rc_injective w step qd am_refl
    have bound := branch_sparse_index w q _ hq idx
    constructor
    · intro law lt
      apply bound.mp _ (ro_lt_rows w lt am_refl pq)
      exact fun U V u v => law _ pos U V u.1 v.1 ⟨ee,u.2⟩ ⟨ee,v.2⟩
    intro no F _ U V u v x y
    exact bound.mpr (fun lt => no (ro_lt_rows w lt am_refl (am_rev pq)))
      U V ⟨u,x.2⟩ ⟨v,y.2⟩
  refine ⟨(decision _ base (fun _ f => f)).1.trans ?_,
    (witness _ base (fun _ f => f)).1.trans ?_,?_⟩
  · exact ⟨fun law => first.mp (fun U V u v => law _ pos U V u v ee ee),fun h F _ => one h F⟩
  · constructor
    · rintro ⟨B,b,law⟩
      exact (rest B b).mp law
    exact fun h => ⟨A,a,(rest A a).mpr h⟩
  intro B b
  obtain ⟨ok,_,both⟩ := extra B b
  refine ⟨(witness _ ok (fun _ f => f.1)).1.mpr ⟨B,b,fun _ h => h.2⟩,
    (decision _ ok (fun _ f => f.1)).1.trans ⟨?_,fun h F _ => one h F⟩⟩
  intro law
  have pin (U : X → X → Prop) (u : level d R U) : equal B U :=
    law _ (both U u) B U b u (.inl (fun _ _ => Iff.rfl)) (.inr (fun _ _ => Iff.rfl))
  exact first.mp (fun U V u v i j => (pin U u i j).symm.trans (pin V v i j))

#print axioms branch_sparse_limits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
