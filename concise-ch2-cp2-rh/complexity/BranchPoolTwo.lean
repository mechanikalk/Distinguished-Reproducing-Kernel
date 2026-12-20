import BranchPoolEntry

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

/-- No single product observation reads an arbitrary
    pair on the independent domain. The marked pair itself and
    both singletons have to be compared to the same empty input. -/
theorem branch_pool_two (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let poolTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let poolTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W i j, poolTerm d R W ∧ ∀ F, binary d R F → (W F i j ↔ B F)
    let lowerMarks := fun (F : (X → X → Prop) → Prop) A => ∃ U, root A U ∧ F U
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R A, level d R A →
      ¬ poolTests m R (fun F => lowerMarks F A) := by
  intro equal move stage level stable binary blank named root raw
  intro flip poolTerm poolTests lowerMarks
  rintro d m hd step R A a ⟨W,i,j,tree,read⟩
  have hm := branch_add w hd hd step
  obtain ⟨U,V,u,v,x,y,ne,_⟩ := (branch_pool_children w ee face sq miss turn d m hd step R).1 A a
  have zero : binary m R (fun _ => ¬ Q e e) :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun no => no ee)⟩
  have no : ¬ W (fun _ => ¬ Q e e) i j := by
    intro p
    obtain ⟨_,_,bad⟩ := (read _ zero).mp p
    exact bad ee
  have first := branch_table_test w ee m R U u
  have other := branch_table_test w ee m R V v
  have one := (read _ first).mpr ⟨U,x,fun _ _ => Iff.rfl⟩
  have two := (read _ other).mpr ⟨V,y,fun _ _ => Iff.rfl⟩
  rcases branch_pool_normal w ee m R W tree with ⟨_,_,eq⟩|⟨_,cells⟩|only
  · exact no ((eq _ i j).mpr ((eq _ i j).mp one))
  · obtain ⟨b,c,hit⟩ := cells i j
    rcases branch_pool_cell w ee m hm R a.1 b c with absent|⟨B,_,law⟩
    · exact absent _ ((hit _).mp one)
    have left := (law _ first.1).mp ((hit _).mp one)
    have right := (law _ other.1).mp ((hit _).mp two)
    exact ne (fun l k => (left l k).trans (right l k).symm)
  let pair := fun T => equal U T ∨ equal V T
  have valid : binary m R pair := by
    constructor
    · intro B C eq
      have l := first.1 B C eq
      have r := other.1 B C eq
      constructor
      · rintro (p|p)
        · exact .inl (l.mp p)
        exact .inr (r.mp p)
      rintro (p|p)
      · exact .inl (l.mpr p)
      exact .inr (r.mpr p)
    intro B b
    rcases first.2 B b with p|p
    · exact .inl (.inl p)
    rcases other.2 B b with q|q
    · exact .inl (.inr q)
    exact .inr (fun yes => q (yes.resolve_left p))
  have l : pair U := .inl (fun _ _ => Iff.rfl)
  have r : pair V := .inr (fun _ _ => Iff.rfl)
  exact ne ((only pair i j ((read pair valid).mpr ⟨U,x,l⟩)).1 U V u v l r)

#print axioms branch_pool_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
