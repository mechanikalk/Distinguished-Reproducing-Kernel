import BranchScanPrefix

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

/-- Leave the last parent untested. It is a valid fallback both
    on failure and when it is the only passing parent. -/
theorem branch_scan_witness (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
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
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
    ∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      rc_count Q e o p → IntrinsicSum Q p e d →
      ∀ R, SameViews Q R → ∃ A W, level d R A ∧ scans d R p W ∧ selects d R W ∧
        (∀ F, binary d R F → level d R (W F)) ∧ equal (W off) (W (equal A)) ∧
        ¬ separates d R W := by
  intro equal move stage level stable binary finds off blank named cells supplied viaTable scans
  intro selects separates t n d p two power hp step R r
  have hd := (branch_power_cancel w two power).1
  obtain ⟨Z,path⟩ := branch_input_chain w ee t n d two power R r
  have last := (branch_bounds w d hd).2.1
  obtain ⟨A,a,fresh,add⟩ := path.2.2.2.2 p d hp step last
  have prev := ((branch_bounds w d hd).2.2 p d hp step last).1
  obtain ⟨W,route,law⟩ :=
    branch_scan_prefix w ee back face sq miss d hd R Z path p prev A (fun U => U)
  have good (F : (X → X → Prop) → Prop) (f : binary d R F) :
      level d R (W F) ∧ (finds d R F → F (W F)) := by
    rcases law F f with ⟨U,u,_,ok,wu⟩|⟨none,wa⟩
    · exact ⟨branch_change Q e o _ _ _ _ u (fun i j => (wu i j).symm),
        fun _ => (f.1 _ _ wu).mpr ok⟩
    refine ⟨branch_change Q e o _ _ _ _ a (fun i j => (wa i j).symm),?_⟩
    rintro ⟨U,u,ok⟩
    have au := ((add U u).mp (path.2.2.1 U u)).resolve_left (fun b => none U u b ok)
    exact (f.1 _ _ wa).mpr ((f.1 _ _ au).mpr ok)
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have one := branch_table_test w ee d R A a
  have base : equal (W off) A := by
    refine ((law off zero).resolve_left ?_).2
    rintro ⟨_,_,_,h,_⟩
    exact h ee
  have only : equal (W (equal A)) A := by
    refine ((law (equal A) one).resolve_left ?_).2
    rintro ⟨U,_,z,au,_⟩
    exact fresh (((path.1 p prev).1 A U au).mpr z)
  have eq : equal (W off) (W (equal A)) := fun i j => (base i j).trans (only i j).symm
  refine ⟨A,W,a,route,⟨fun T => T,?_⟩,fun F f => (good F f).1,eq,
    fun no => no _ one eq ⟨A,a,fun _ _ => Iff.rfl⟩⟩
  intro F f T h
  exact ⟨branch_change Q e o _ _ _ _ (good F f).1 h,fun yes => (f.1 _ _ h).mp ((good F f).2 yes)⟩

#print axioms branch_scan_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
