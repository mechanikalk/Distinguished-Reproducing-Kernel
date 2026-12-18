import RHAxisReadMotion
import RHRecoveryTests
import RHNormalizeFour

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q : X → X → Prop} {e f : X}

/-- The old step premise already says that the step is total and
    preserves and reflects every directional comparison. -/
theorem checkpoint_step :
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ↔
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    ∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v) := by
  constructor
  · intro rule
    have self (k x : X) := (rule k x x).mp (fun _ _ => Iff.rfl)
    have same (k x u v : X) (xu : LocalStep Q e f x u) (xv : LocalStep Q e f x v) :
        Contact.Agree Q k u v := by
      obtain ⟨_,_,all⟩ := self k x
      exact fun t ht => (all u xu t ht).symm.trans (all v xv t ht)
    constructor
    · intro x
      obtain ⟨u,xu,_⟩ := self e x
      exact ⟨u,xu⟩
    intro k x y u v xu yv
    constructor
    · intro h
      obtain ⟨w,xw,all⟩ := (rule k x y).mp h
      exact fun t ht => (same k x u w xu xw t ht).trans (all v yv t ht)
    intro h
    exact (rule k x y).mpr ⟨u,xu,fun w yw t ht =>
      (h t ht).trans (same k y v w yv yw t ht)⟩
  rintro ⟨total,compare⟩ k x y
  constructor
  · intro h
    obtain ⟨u,xu⟩ := total x
    exact ⟨u,xu,fun v yv => (compare k x y u v xu yv).mp h⟩
  rintro ⟨u,xu,all⟩
  obtain ⟨v,yv⟩ := total y
  exact (compare k x y u v xu yv).mpr (all v yv)

/-- The shared-output premise in the December 17 proof supplies a
    perpendicular comparison at x by testing x against itself. -/
theorem checkpoint_turn (point : ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
    ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) :
    ∀ x, ∃ u, TestAt Q f e x u := by
  intro x
  obtain ⟨u,h,_⟩ := (point x x).mp ⟨.inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl⟩
  exact ⟨u,h⟩

/-- Same table, same unit. Compare recovery_tests at a8c003292 with
    the current equation, making the self-contact explicit. The proof
    compares the two characterizations via the normalized solution. -/
theorem checkpoint_same_unit :
    ((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ↔
    Q e e ∧ ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) := by
  refine recovery_tests.symm.trans ?_
  constructor
  · rintro ⟨ee,K,L,s⟩
    exact ⟨ee,(axisread_criterion.mp ⟨e,K,L,ee,s⟩).2⟩
  rintro ⟨ee,eq⟩
  exact normalize_criterion.mpr ((axisread_inputs ⟨⟨e,e,ee⟩,eq⟩).2 e ee)

/-- Even allowing both marks to vary, boxed recognition and its exact
    iteration need not give the three conclusions at any common frame. -/
theorem checkpoint_point_limit :
    ∃ (Q : Bool × Bool → Bool × Bool → Prop) (e o : Bool × Bool),
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Origin Q o ∧ Normalizes Q ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    ¬ ∃ i j, Q i i ∧ Q j j ∧
    (∀ x, ∃ u v, LocalStep Q i j x u ∧ PathTurn Q j i x v) ∧
    (∀ k x a u v, Q k i → Contact.A Q i a → Contact.Agree Q k x a →
      LocalStep Q i j x u → LocalStep Q i j a v → Contact.Agree Q k u v) := by
  obtain ⟨Q,e,_,o,_,sym,ee,norm,_,zero,fixed,_,_,_,_,_,_,_,none,_⟩ := normalize_four
  refine ⟨Q,e,o,sym,ee,zero,norm,normalize_point sym norm,fixed,?_⟩
  rintro ⟨i,j,ii,jj,both,agree⟩
  obtain ⟨_,K,L,s⟩ := normalize_criterion.mpr ⟨sym,ii,norm,j,jj,both,agree⟩
  exact none ⟨i,K,L,s⟩

#print axioms checkpoint_step
#print axioms checkpoint_turn
#print axioms checkpoint_same_unit
#print axioms checkpoint_point_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
