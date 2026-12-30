import BVList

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

/-- Two lists mark the same cells away from one positive count.
    No correspondence between the rational pairs is requested. -/
def BVSight (Q : X → X → Prop) (e o : X) (F H : X → X → Prop) : Prop :=
  BVOutside Q e o (fun p => ∀ t, BVMarked Q e o p F t ↔ BVMarked Q e o p H t)

/-- Either both coordinates agree or the cells separate. In particular
    one can distinguish the two signs at a nonzero ordinate. -/
theorem bv_pair (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (other : BUPoint Q e o A B u v) :
    (SameRow Q x u ∧ SameRow Q y v) ∨
      BVOutside Q e o (fun p => ∀ t, BVCell Q e o p x y t → BVCell Q e o p u v t → False) := by
  rcases hs_row_cases w x u with xu|nx
  · rcases hs_row_cases w y v with yv|ny
    · exact .inl ⟨xu,yv⟩
    refine .inr (bv_map (bv_separate w pt.2.1 other.2.1 ny) ?_)
    rintro p hp sep t ⟨a,b,first,_,_,_,yb⟩ ⟨c,d,second,_,_,_,vd⟩
    exact sep d (bv_at_move w yb am_refl (bq_cell_unique w hp.1 first second am_refl).2) vd
  exact .inr (bv_map (bv_apart w pt.1 other.1 nx) (fun _ _ diff => diff y v))

/-- A fixed point either belongs to the list or misses every marked
    cell outside a common exception count for the whole list. -/
theorem bv_miss (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (marks : BVList Q e o A B s F) :
    F x y ∨ BVOutside Q e o (fun p => ∀ t, BVCell Q e o p x y t → ¬ BVMarked Q e o p F t) := by
  refine marks (fun _ H => H x y ∨
    BVOutside Q e o (fun p => ∀ t, BVCell Q e o p x y t → ¬ BVMarked Q e o p H t)) ?_ ?_
  · intro _ _
    refine .inr (bv_all w ?_)
    rintro _ _ _ _ ⟨_,_,bad,_⟩
    exact bad
  intro i j H u v prev _ other _
  rcases prev with hit|miss
  · exact .inl (.inl hit)
  rcases bv_pair w pt other with same|apart
  · exact .inl (.inr same)
  refine .inr (bv_map (bv_join w miss apart) ?_)
  rintro _ _ ⟨old,last⟩ t cell ⟨a,b,prior|⟨au,bv⟩,seen⟩
  · exact old t cell ⟨a,b,prior,seen⟩
  exact last t cell (bv_cell_move w seen au bv am_refl)

theorem bv_copy (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (left : BVList Q e o A B s F) (right : BVList Q e o A B r H)
    (sub : BVOutside Q e o (fun p => ∀ t, BVMarked Q e o p F t → BVMarked Q e o p H t)) :
    ∀ x y, F x y → H x y := by
  have move : ∀ a b x y, H a b → SameRow Q x a → SameRow Q y b → H x y := by
    refine right (fun _ G => ∀ a b x y, G a b → SameRow Q x a → SameRow Q y b → G x y)
      (fun _ _ _ _ _ _ bad => bad.elim) ?_
    rintro _ _ _ _ _ ih _ _ _ a b x y (hit|⟨au,bv⟩) xa yb
    · exact .inl (ih a b x y hit xa yb)
    exact .inr ⟨am_trans xa au,am_trans yb bv⟩
  refine left (fun _ G =>
    BVOutside Q e o (fun p => ∀ t, BVMarked Q e o p G t → BVMarked Q e o p H t) →
    ∀ x y, G x y → H x y) (fun _ _ _ _ _ bad => bad.elim) ?_ sub
  rintro _ _ G u v ih _ pt _ all x y (hit|⟨xu,yv⟩)
  · refine ih (bv_map all ?_) x y hit
    rintro p _ include' t ⟨a,b,marked,cell⟩
    exact include' t ⟨a,b,.inl marked,cell⟩
  rcases bv_miss w pt right with yes|no
  · exact move u v x y yes xu yv
  obtain ⟨p,_,hp,_,inc,miss,seen⟩ :=
    bv_witness w (bv_join w all (bv_join w no (bv_seen w hA hB pt)))
  obtain ⟨m,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨t,cell,_⟩ := seen m pp
  exact (miss t cell (inc t ⟨u,v,.inr ⟨am_refl,am_refl⟩,cell⟩)).elim

theorem bv_sight (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (left : BVList Q e o A B s F) (right : BVList Q e o A B r H) :
    BVSight Q e o F H ↔ ∀ x y, F x y ↔ H x y := by
  constructor
  · intro eq x y
    exact ⟨bv_copy w hA hB left right (bv_map eq (fun _ _ same t => (same t).mp)) x y,
      bv_copy w hA hB right left (bv_map eq (fun _ _ same t => (same t).mpr)) x y⟩
  intro eq
  refine bv_all w ?_
  intro p _ t
  constructor
  · rintro ⟨x,y,hit,cell⟩
    exact ⟨x,y,(eq x y).mp hit,cell⟩
  rintro ⟨x,y,hit,cell⟩
  exact ⟨x,y,(eq x y).mpr hit,cell⟩

#print axioms BVSight
#print axioms bv_pair
#print axioms bv_miss
#print axioms bv_copy
#print axioms bv_sight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
