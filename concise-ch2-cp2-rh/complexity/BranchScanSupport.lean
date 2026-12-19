import BranchTableRead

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

/-- Follow the route of the empty input. Each comparison adds at
    most one parent to a support preserving the returned table. -/
theorem branch_scan_support (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let viaTable := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∃ W, supplied d R W ∧ cells d R W ∧
        ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → (B F ↔ B G)
    let scans := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          viaTable d R B → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ d R h W, scans d R h W → rc_count Q e o h ∧
      ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧
        (∀ F, binary d R F → (∀ U, level d R U → H U → ¬ F U) → equal (W off) (W F)) ∧
        ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H := by
  intro equal move stage level stable binary off blank named cells supplied viaTable scans indexed
  intro d R h W path
  let held := fun h (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
    rc_count Q e o h ∧ ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧
      (∀ F, binary d R F → (∀ U, level d R U → H U → ¬ F U) → equal (W off) (W F)) ∧
      ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun p => p ee)⟩
  refine path held ?_ ?_
  · intro j T hj
    have bound := (branch_bounds w j hj).1
    refine ⟨hj,off,zero,fun _ p => (p ee).elim,fun _ _ _ _ _ => Iff.rfl,
      o,bound.1,bound.2,fun _ U => off U,?_,?_,?_⟩
    · intro i hi lt
      exact ((branch_bounds w i hi).1.2 lt).elim
    · intro U
      refine ⟨fun p => ⟨o,p⟩,?_⟩
      rintro ⟨_,p⟩
      exact p
    exact fun _ _ p => (p ee).elim
  intro i j B Y Z V hi step read left right route
  obtain ⟨A,a,one⟩ := (branch_table_read w ee back face sq miss d R B read.1).1.mp read
  have descend (D : ((X → X → Prop) → Prop) → X → X → Prop) (sub : held i D)
      (take : ∀ F, binary d R F → (B off ↔ B F) → equal (V F) (D F)) : held j V := by
    obtain ⟨_,H,test,inside,keep,k,hk,bound,size⟩ := sub
    obtain ⟨ok,count⟩ := branch_extend_support w ee d R A a i j hi step H test k hk bound size
    refine ⟨rc_succ hi step,fun U => H U ∨ equal A U,ok,?_,?_,count⟩
    · rintro U (u|eq)
      · exact inside U u
      exact branch_change Q e o d R A U a eq
    intro F f silent
    have no := silent A a (.inr (fun _ _ => Iff.rfl))
    have same := one off F zero f ⟨fun p => (p ee).elim,fun p => (no p).elim⟩
    have mid := keep F f (fun U u p => silent U u (.inl p))
    exact fun x y => (take off zero Iff.rfl x y).trans
      ((mid x y).trans (take F f same x y).symm)
  rcases read.1 off zero with yes|no
  · exact descend Y left (fun F f same => (route F f).1 (same.mp yes))
  exact descend Z right (fun F f same => (route F f).2 (fun p => no (same.mpr p)))

#print axioms branch_scan_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
