import BVHit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- Mark both coordinates, so only the selected sign is removed.
    Replacement by names of the same rows does not change the marks. -/
def BVInsert (Q : X → X → Prop) (F : X → X → Prop) (x y a b : X) : Prop :=
  F a b ∨ (SameRow Q a x ∧ SameRow Q b y)

def BVFresh (Q : X → X → Prop) (F : X → X → Prop) (x : X) : Prop :=
  ∀ a b, F a b → ¬ SameRow Q x a

/-- Any successive choices of rational points at distinct positions.
    No independence test enters this count. -/
def BVList (Q : X → X → Prop) (e o A B s : X) (F : X → X → Prop) : Prop :=
  ∀ R : X → (X → X → Prop) → Prop,
    (∀ i, SameRow Q i o → R i (fun _ _ => False)) →
    (∀ i j H x y, R i H → IntrinsicSum Q i e j → BUPoint Q e o A B x y →
      BVFresh Q H x → R j (BVInsert Q H x y)) → R s F

theorem bv_empty (so : SameRow Q s o) :
    BVList Q e o A B s (fun _ _ => False) :=
  fun _ base _ => base s so

theorem bv_insert (prev : BVList Q e o A B s F) (st : IntrinsicSum Q s e t)
    (pt : BUPoint Q e o A B x y) (new : BVFresh Q F x) :
    BVList Q e o A B t (BVInsert Q F x y) :=
  fun R base step => step s t F x y (prev R base step) st pt new

/-- The marked cells and the part of the original grid still counted. -/
def BVMarked (Q : X → X → Prop) (e o p : X) (F : X → X → Prop) (t : X) : Prop :=
  ∃ x y, F x y ∧ BVCell Q e o p x y t

def BVLeft (Q : X → X → Prop) (e o A B p : X) (F : X → X → Prop) (t : X) : Prop :=
  BUHit Q e o A B p t ∧ ¬ BVMarked Q e o p F t

theorem bv_left_move (w : rw_marked Q e o f M D P)
    (left : BVLeft Q e o A B p F t) (ts : SameRow Q t s) :
    BVLeft Q e o A B p F s := by
  refine ⟨bu_hit_move w left.1 am_refl ts,?_⟩
  rintro ⟨x,y,hit,cell⟩
  exact left.2 ⟨x,y,hit,bv_cell_move w cell am_refl am_refl (am_rev ts)⟩

/-- Exclude all earlier positions at once. The exception count can
    depend on the chosen rational points but never on the prime. -/
theorem bv_avoid (w : rw_marked Q e o f M D P)
    (path : BVList Q e o A B s F) (hx : ZRational Q e o x) (new : BVFresh Q F x) :
    BVOutside Q e o (fun p => ∀ y t, BVCell Q e o p x y t → ¬ BVMarked Q e o p F t) := by
  refine path (fun _ G => BVFresh Q G x →
      BVOutside Q e o (fun p => ∀ y t, BVCell Q e o p x y t → ¬ BVMarked Q e o p G t))
    ?_ ?_ new
  · intro _ _ _
    refine bv_all w ?_
    rintro _ _ _ _ _ ⟨_,_,bad,_⟩
    exact bad
  intro i j G a b ih _ pt _ fresh
  have before := ih (fun u v hit => fresh u v (.inl hit))
  have last := bv_apart w hx pt.1 (fresh a b (.inr ⟨am_refl,am_refl⟩))
  refine bv_map (bv_join w before last) ?_
  rintro p _ ⟨earlier,apart⟩ y t cell ⟨u,v,old|⟨ua,vb⟩,other⟩
  · exact earlier y t cell ⟨u,v,old,other⟩
  exact apart y b t cell (bv_cell_move w other ua vb am_refl)

#print axioms BVInsert
#print axioms BVFresh
#print axioms BVList
#print axioms bv_empty
#print axioms bv_insert
#print axioms BVMarked
#print axioms BVLeft
#print axioms bv_left_move
#print axioms bv_avoid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
