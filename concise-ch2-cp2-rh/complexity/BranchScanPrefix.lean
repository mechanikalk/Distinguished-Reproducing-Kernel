import BranchScanSupport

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

/-- Each new parent supplies one definite table reading. A hit
    returns that parent's label, and a miss keeps the preceding
    scan, including the fallback if the prefix is empty. -/
theorem branch_scan_prefix (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let nested := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → F U → G U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let chain := fun d R (Z : X → (X → X → Prop) → Prop) =>
      (∀ i, within d i → binary d R (Z i)) ∧
      (∀ U, level d R U → ¬ Z o U) ∧ (∀ U, level d R U → Z d U) ∧
      (∀ i j, within d i → within d j →
        ((sameOn d R (Z i) (Z j) ↔ SameRow Q i j) ∧
        (ro_less Q e o i j → nested d R (Z i) (Z j) ∧ ∃ A, level d R A ∧ Z j A ∧ ¬ Z i A))) ∧
      ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
        ∃ A, level d R A ∧ ¬ Z i A ∧
          ∀ U, level d R U → (Z j U ↔ Z i U ∨ equal A U)
    ∀ d, rc_count Q e o d → ∀ R Z, chain d R Z → ∀ k, within d k →
      ∀ T (out : (X → X → Prop) → X → X → Prop),
        ∃ W, scans d R k W ∧ ∀ F, binary d R F →
          (∃ U, level d R U ∧ Z k U ∧ F U ∧ equal (W F) (out U)) ∨
          ((∀ U, level d R U → Z k U → ¬ F U) ∧ equal (W F) T) := by
  intro equal move stage level stable binary blank named cells supplied viaTable scans
  intro within nested sameOn chain d hd R Z path k bk T out
  let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
  obtain ⟨lo,_,prev⟩ := branch_bounds w d hd
  obtain ⟨_,none,_,ordered,next⟩ := path
  refine rc_induct bk.1 (fun j => within d j →
    ∃ W, scans d R j W ∧ ∀ F, binary d R F →
      (∃ U, level d R U ∧ Z j U ∧ F U ∧ equal (W F) (out U)) ∨
      ((∀ U, level d R U → Z j U → ¬ F U) ∧ equal (W F) T)) ?_ ?_ bk
  · intro i io bi
    have empty := (ordered i o bi lo).1.mpr io
    refine ⟨fun _ => T,fun _ fixed _ => fixed i T bi.1,?_⟩
    exact fun _ _ => .inr ⟨fun U u z => (none U u ((empty U u).mp z)).elim,fun _ _ => Iff.rfl⟩
  intro i j hi ih step bj
  obtain ⟨A,a,_,add⟩ := next i j hi step bj
  obtain ⟨Y,y,read⟩ := ih (prev i j hi step bj).1
  let test := fun F : (X → X → Prop) → Prop => F A
  have via : viaTable d R test :=
    (branch_table_read w ee back face sq miss d R test (fun _ f => f.2 A a)).1.mpr
      ⟨A,a,fun _ _ _ _ eq => eq⟩
  let W := fun F => choose (test F) (out A) (Y F)
  have gate (F : (X → X → Prop) → Prop) := branch_gate X (test F) (test F) (out A) (Y F) Q Q
  refine ⟨W,?_,?_⟩
  · intro P fixed ask
    exact ask i j test _ Y W hi step via (fixed i (out A) hi) (y P fixed ask)
      (fun F _ => ⟨(gate F).1,(gate F).2.1⟩)
  intro F f
  rcases f.2 A a with yes|no
  · exact .inl ⟨A,a,(add A a).mpr (.inr (fun _ _ => Iff.rfl)),yes,(gate F).1 yes⟩
  have same := (gate F).2.1 no
  rcases read F f with ⟨U,u,z,p,eq⟩|⟨absent,eq⟩
  · exact .inl ⟨U,u,(add U u).mpr (.inl z),p,fun x y => (same x y).trans (eq x y)⟩
  refine .inr ⟨?_,fun x y => (same x y).trans (eq x y)⟩
  intro U u z p
  rcases (add U u).mp z with old|au
  · exact absent U u old p
  exact no ((f.1 A U au).mpr p)

#print axioms branch_scan_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
