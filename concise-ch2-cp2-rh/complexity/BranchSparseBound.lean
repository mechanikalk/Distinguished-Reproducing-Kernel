import BranchHeightReturn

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

/-- Every unqueried singleton gives the response of the empty input.
    Distinguishing the singletons leaves at most one such parent.
    Distinguishing each from the empty input leaves none. -/
theorem branch_sparse_bound (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let point := fun A => fun V => equal A V
    let separatesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A B, level d R A → level d R B → equal (W (point A)) (W (point B)) → equal A B
    let seesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A, level d R A → ¬ equal (W off) (W (point A))
    ∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      rc_count Q e o p → IntrinsicSum Q p e d →
      ∀ R, SameViews Q R → ∀ h W, scans d R h W →
        (separatesPoints d R W → ¬ ro_less Q e o h p) ∧
        (seesPoints d R W → ¬ ro_less Q e o h d) := by
  intro equal move stage level stable binary off blank named cells supplied viaTable scans
  intro point separatesPoints seesPoints t n d p two power hp step R r h W path
  obtain ⟨hh,H,test,_,keep,k,hk,bound,idx⟩ :=
    branch_scan_support w ee back face sq miss d R h W path
  have hidden (A : X → X → Prop) (a : level d R A) (no : ¬ H A) :
      equal (W off) (W (point A)) :=
    keep (point A) (branch_table_test w ee d R A a)
      (fun V _ v eq => no ((test.1 A V eq).mpr v))
  have lower (i : X) (lt : ro_less Q e o h i) : ro_less Q e o k i := by
    rcases ro_total w (rc_self w hk) (rc_self w hh) with eq|low|high
    · exact ro_lt_rows w lt (am_rev eq) am_refl
    · exact ro_trans w low lt
    exact (bound high).elim
  constructor
  · intro sep lt
    obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
    let A := pick R (fun U => ¬ H U)
    obtain ⟨a,law,_⟩ := rule R (fun U => ¬ H U) r (branch_negate Q e o d R H test)
    have rest (U : X → X → Prop) (u : level d R U) (apart : ¬ equal A U) : H U := by
      refine (test.2 U u).resolve_right ?_
      intro no
      have first := hidden A a (law.mpr ⟨U,u,no⟩)
      have other := hidden U u no
      exact apart (sep A U a u (fun i j => (first i j).symm.trans (other i j)))
    obtain ⟨q,hq,next,others⟩ := branch_omit w ee t n d two power R A a
    have pq := rc_injective w step next am_refl
    exact branch_size_mono w q k hq hk _ H others idx (fun U u => rest U u.1 u.2)
      (ro_lt_rows w (lower p lt) am_refl pq)
  intro sees lt
  have full (U : X → X → Prop) (u : level d R U) : H U :=
    (test.2 U u).resolve_right (fun no => sees U u (hidden U u no))
  exact branch_size_mono w d k (rc_succ hp step) hk _ H
    (branch_index_level w ee t n d two power R r) idx full (lower d lt)

#print axioms branch_sparse_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
