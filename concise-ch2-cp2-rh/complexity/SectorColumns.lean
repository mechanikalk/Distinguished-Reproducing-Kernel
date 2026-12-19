import SectorFamilies

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X I J : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c m n : X}

/-- Both input and witness can now have many independently observable
    rows. A single probe still reads just one row of one of the two. -/
def SectorWordTest (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop)
    (n : X) (V : (I → X) → (J → X) → Prop) :=
  SectorTree (I := I → X) (Y := J → X) Q e o L
    (fun p => (∃ i, p = fun x _ => x i) ∨ (∃ j, p = fun _ y => y j)) n V

/-- The column of a witness is its entire answer relation on inputs.
    Generate a support by adjoining columns, counting each adjunction.
    Repetition is allowed. No equality test on functions is needed. -/
def SectorColumns (Q : X → X → Prop) (e o : X)
    (V : (I → X) → (J → X) → Prop) (k : X) (S : (J → X) → Prop) :=
  ∀ C : X → ((J → X) → Prop) → Prop,
    C o (fun _ => False) →
    (∀ a b U y, C a U → IntrinsicSum Q a e b →
      C b (fun z => U z ∨ ∀ x, V x y ↔ V x z)) →
    C k S

variable {V : (I → X) → (J → X) → Prop}

/-- Specializing an arbitrary supplied word removes all its queries. -/
theorem sector_word_slice (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x)
    (test : SectorWordTest Q e o L n V) (y : J → X) :
    SectorFind Q e o L n (fun x => V x y) := by
  refine test (fun k U => SectorFind Q e o L k (fun x => U x y)) ?_ ?_
  · rintro _ _ count (yes|no)
    · exact sector_leaf count (.inl (fun x _ => yes x y))
    exact sector_leaf count (.inr (fun x _ => no x y))
  rintro _ _ p A B U step (⟨i,rfl⟩|⟨j,rfl⟩) left right yes no
  · exact sector_node (p:=fun (x : I → X) _ => x i) step ⟨i,rfl⟩ left right
      (fun x _ => yes x y) (fun x _ => no x y)
  rcases read (y j) with hit|miss
  · exact sector_congr (sector_spare left step) (fun x _ => yes x y hit)
  exact sector_congr (sector_spare right step) (fun x _ => no x y miss)

/-- For k generated columns the existential decision costs at most
    c times k, where c bounds verification on all inputs and words. -/
theorem sector_column_cost (w : rw_marked Q e o f M D P)
    (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x)
    {S : (J → X) → Prop} (test : SectorWordTest Q e o L c V)
    (cols : SectorColumns Q e o V n S) :
    ∃ d, am_mul Q e o c n d ∧ SectorFind Q e o L d (fun x => ∃ y, S y ∧ V x y) := by
  have axis := am_star_axis w (rc_self w (sector_count test))
  refine cols (fun k U => ∃ d, am_mul Q e o c k d ∧
    SectorFind Q e o L d (fun x => ∃ y, U y ∧ V x y)) ?_ ?_
  · refine ⟨o,am_zero_right w axis,sector_leaf (rc_null am_refl) (.inr ?_)⟩
    exact fun _ _ ⟨_,h,_⟩ => h
  rintro i j U y ⟨a,mul,tree⟩ step
  obtain ⟨d,prod,_⟩ := am_total w axis j
  have sum := ag_distrib w step mul (am_one_right w axis) prod
  have both := sector_union w tree (sector_word_slice read test y) (an_swap w sum)
  refine ⟨d,prod,sector_congr both ?_⟩
  intro x _
  constructor
  · rintro ⟨z,old|same,h⟩
    · exact .inl ⟨z,old,h⟩
    exact .inr ((same x).mpr h)
  rintro (⟨z,old,h⟩|h)
  · exact ⟨z,.inl old,h⟩
  exact ⟨y,.inr (fun _ => Iff.rfl),h⟩

#print axioms SectorWordTest
#print axioms SectorColumns
#print axioms sector_word_slice
#print axioms sector_column_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
