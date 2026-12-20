import BranchSparseCollision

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

/-- A witness separates all singleton inputs at the predecessor
    depth. A report also distinguishes the empty input at the full
    depth. Direct readings obey both lower bounds. -/
theorem branch_sparse_sharp (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let choosesParent := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let point := fun A => fun V => equal A V
    let separatesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A B, level d R A → level d R B → equal (W (point A)) (W (point B)) → equal A B
    let seesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A, level d R A → ¬ equal (W off) (W (point A))
    ∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      rc_count Q e o p → IntrinsicSum Q p e d →
      ∀ R, SameViews Q R →
        (∃ W, scans d R p W ∧ choosesParent d R W ∧ separatesPoints d R W) ∧
        (∃ W, scans d R d W ∧ choosesParent d R W ∧ detects d R W ∧
          seesPoints d R W ∧ separatesPoints d R W) ∧
        ∀ h W, direct d R h W →
          (separatesPoints d R W → ¬ ro_less Q e o h p) ∧
          (seesPoints d R W → ¬ ro_less Q e o h d) := by
  intro equal move stage level stable binary finds off blank named cells supplied viaTable scans
  intro choosesParent detects direct point separatesPoints seesPoints t n d p two power hp step R r
  have hit (A : X → X → Prop) (a : level d R A) : finds d R (point A) :=
    ⟨A,a,fun _ _ => Iff.rfl⟩
  have distinguish : ∀ W, choosesParent d R W → separatesPoints d R W := by
    rintro W ⟨get,rule⟩ A B a b eq
    have left : equal A (get (W (point B))) :=
      (rule (point A) (branch_table_test w ee d R A a) (W (point B)) eq).2 (hit A a)
    have right : equal B (get (W (point B))) :=
      (rule (point B) (branch_table_test w ee d R B b) (W (point B))
        (fun _ _ => Iff.rfl)).2 (hit B b)
    exact fun i j => (left i j).trans (right i j).symm
  obtain ⟨A,Y,a,short,choose,_⟩ :=
    branch_scan_witness w ee back face sq miss t n d p two power hp step R r
  obtain ⟨Z,full,pick,report,_⟩ :=
    branch_scan_report w ee back face sq miss turn t n d two power R r A a
  refine ⟨⟨Y,short,choose,distinguish Y choose⟩,
    ⟨Z,full,pick,report,?_,distinguish Z pick⟩,?_⟩
  · intro B b eq
    exact (report (point B) (branch_table_test w ee d R B b)).mp eq (hit B b)
  intro h W path
  have paired := branch_direct_pair w ee back face sq miss d R h W path
  exact branch_sparse_bound w ee back face sq miss turn t n d p two power hp step R r h W
    ((branch_scan_cross w ee back face sq miss d R h W).mpr paired)

#print axioms branch_sparse_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
