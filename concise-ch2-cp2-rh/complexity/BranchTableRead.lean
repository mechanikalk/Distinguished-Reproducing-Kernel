import BranchSuppliedCells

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

/-- Even a reading of the entire supplied table can recover only
    what one parent determines. Conversely the actual return at the
    common unit recovers every such definite reading. -/
theorem branch_table_read (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let viaTable := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∃ W, supplied d R W ∧ cells d R W ∧
        ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → (B F ↔ B G)
    let usesOne := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ A, level d R A ∧ ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → (B F ↔ B G)
    let viaUnit := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W, cells d R W ∧ ∀ F, binary d R F → SameViews Q (W F) ∧ (query Q e e (W F) ↔ B F)
    ∀ d R B, (∀ F, binary d R F → B F ∨ ¬ B F) →
      (viaTable d R B ↔ usesOne d R B) ∧ (usesOne d R B ↔ viaUnit d R B) := by
  intro equal move stage level stable binary blank named query cells supplied viaTable usesOne viaUnit
  intro d R B dec
  have forward : viaTable d R B → usesOne d R B := by
    rintro ⟨_,W,form,each,read⟩
    obtain ⟨A,a,h⟩ := (branch_supplied_cells w ee d R W form).mp each
    exact ⟨A,a,fun F G f g same => read F G f g (h F G f g same)⟩
  have make : usesOne d R B → viaUnit d R B := by
    rintro ⟨A,a,h⟩
    obtain ⟨D,_,tag⟩ := branch_unit_bit w ee back face sq miss
    refine ⟨fun F i j => (B F ∧ Q i j) ∨ (¬ B F ∧ D i j),?_,?_⟩
    · intro F f i j
      refine ⟨A,a,?_⟩
      intro G g same
      exact ((tag (B F) (dec F f)).2.2 (B G) (dec G g)).mpr (h F G f g same) i j
    exact fun F f => ⟨(tag _ (dec F f)).1,(tag _ (dec F f)).2.1⟩
  have read : viaUnit d R B → viaTable d R B := by
    rintro ⟨W,each,test⟩
    refine ⟨dec,W,fun F f => .inl (test F f).1,each,?_⟩
    intro F G f g same
    have self : ∀ i j, Q i j ↔ Q i j := fun _ _ => Iff.rfl
    have eq := branch_product_congr (Q:=Q) same (branch_product_congr (Q:=Q) self same) e e
    exact (test F f).2.symm.trans (eq.trans (test G g).2)
  exact ⟨⟨forward,fun h => read (make h)⟩,⟨make,fun h => forward (read h)⟩⟩

#print axioms branch_table_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
