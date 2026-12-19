import BranchCommonCheck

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

/-- A support contained in a chain prefix gives both kinds of reading
    at that prefix length. Fixing the new parent's answer on every
    name leaves a support contained in the preceding prefix. -/
theorem branch_support_prefix (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    ∀ d, rc_count Q e o d → ∀ R Z, chain d R Z → ∀ k, within d k →
      ∀ W, supports d R (Z k) W → ∃ Y, scans d R k Y ∧ asks d R k Y ∧
        ∀ F, binary d R F → equal (Y F) (W F) := by
  intro equal move stage level stable binary blank named cells supplied viaTable scans
  intro within nested sameOn chain supports asks d hd R Z path k bk
  obtain ⟨lo,_,prev⟩ := branch_bounds w d hd
  obtain ⟨_,none,_,ordered,next⟩ := path
  refine rc_induct bk.1 (fun j => within d j →
    ∀ W, supports d R (Z j) W → ∃ Y, scans d R j Y ∧ asks d R j Y ∧
      ∀ F, binary d R F → equal (Y F) (W F)) ?_ ?_ bk
  · intro i io bi W keep
    have empty := (ordered i o bi lo).1.mpr io
    let off := fun _ : X → X → Prop => ¬ Q e e
    have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
    refine ⟨fun _ => W off,fun _ fixed _ => fixed i (W off) bi.1,
      fun _ fixed _ => fixed i (W off) io,?_⟩
    exact fun F f => keep off F zero f (fun U u z => (none U u ((empty U u).mp z)).elim)
  intro i j hi ih step bj W keep
  obtain ⟨A,a,_,add⟩ := next i j hi step bj
  have bi := (prev i j hi step bj).1
  have pin := branch_table_test w ee d R A a
  have under (p : Prop) (bit : p ∨ ¬ p) :
      ∃ Y, scans d R i Y ∧ asks d R i Y ∧
        ∀ F, binary d R F → (F A ↔ p) → equal (W F) (Y F) := by
    let lock := fun (F : (X → X → Prop) → Prop) U =>
      (equal A U ∧ p) ∨ (¬ equal A U ∧ F U)
    have here (F : (X → X → Prop) → Prop) (U : X → X → Prop) (au : equal A U) :
        lock F U ↔ p :=
      ⟨fun z => (z.resolve_right (fun q => q.1 au)).2,fun z => .inl ⟨au,z⟩⟩
    have away (F : (X → X → Prop) → Prop) (U : X → X → Prop) (ne : ¬ equal A U) :
        lock F U ↔ F U :=
      ⟨fun z => (z.resolve_left (fun q => ne q.1)).2,fun z => .inr ⟨ne,z⟩⟩
    have valid (F : (X → X → Prop) → Prop) (f : binary d R F) : binary d R (lock F) := by
      constructor
      · intro U V uv
        have h := pin.1 U V uv
        have g := f.1 U V uv
        constructor
        · rintro (y|n)
          · exact .inl ⟨h.mp y.1,y.2⟩
          exact .inr ⟨fun v => n.1 (h.mpr v),g.mp n.2⟩
        rintro (y|n)
        · exact .inl ⟨h.mpr y.1,y.2⟩
        exact .inr ⟨fun u => n.1 (h.mp u),g.mpr n.2⟩
      intro U u
      rcases pin.2 U u with au|ne
      · rcases bit with yes|no
        · exact .inl ((here F U au).mpr yes)
        exact .inr (fun z => no ((here F U au).mp z))
      rcases f.2 U u with yes|no
      · exact .inl ((away F U ne).mpr yes)
      exact .inr (fun z => no ((away F U ne).mp z))
    have prior : supports d R (Z i) (fun F => W (lock F)) := by
      intro F G f g same
      apply keep (lock F) (lock G) (valid F f) (valid G g)
      intro U u z
      rcases pin.2 U u with au|ne
      · exact (here F U au).trans (here G U au).symm
      have old := ((add U u).mp z).resolve_right ne
      exact (away F U ne).trans ((same U u old).trans (away G U ne).symm)
    obtain ⟨Y,scan,ask,read⟩ := ih bi _ prior
    refine ⟨Y,scan,ask,?_⟩
    intro F f eq
    have same : equal (W F) (W (lock F)) := by
      apply keep F (lock F) f (valid F f)
      intro U u _
      rcases pin.2 U u with au|ne
      · exact (f.1 A U au).symm.trans (eq.trans (here F U au).symm)
      exact (away F U ne).symm
    exact fun x y => (same x y).trans (read F f x y).symm
  obtain ⟨Y,sy,ay,yes⟩ := under (Q e e) (.inl ee)
  obtain ⟨N,sn,an,no⟩ := under (¬ Q e e) (.inr (fun h => h ee))
  let test := fun F : (X → X → Prop) → Prop => F A
  have via : viaTable d R test :=
    (branch_table_read w ee back face sq miss d R test (fun _ f => f.2 A a)).1.mpr
      ⟨A,a,fun _ _ _ _ eq => eq⟩
  have answer (F : (X → X → Prop) → Prop) (f : binary d R F) :
      (test F → equal (W F) (Y F)) ∧ (¬ test F → equal (W F) (N F)) :=
    ⟨fun h => yes F f ⟨fun _ => ee,fun _ => h⟩,
      fun h => no F f ⟨fun v => (h v).elim,fun v => (v ee).elim⟩⟩
  refine ⟨W,?_,?_,fun _ _ _ _ => Iff.rfl⟩
  · intro P fixed ask
    exact ask i j test Y N W hi step via (sy P fixed ask) (sn P fixed ask) answer
  intro P fixed ask
  exact ask i j test Y N W hi step via.1 (ay P fixed ask) (an P fixed ask) answer

#print axioms branch_support_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
