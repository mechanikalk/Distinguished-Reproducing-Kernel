import BATake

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Keep both outputs of the existing grid scan after marking F.
    Infinity is outside this affine scan. -/
def BARead (Q : X → X → Prop) (e o A B p : X) (F : X → X → Prop) (a s : X) : Prop :=
  ∃ m, am_mul Q e o p p m ∧ CountRead Q e o (BVLeft Q e o A B p F) m a s

theorem ba_single (w : rw_marked Q e o f M D P)
    (first : BARead Q e o A B p F a u) (other : BARead Q e o A B p F b v) :
    SameRow Q a b ∧ SameRow Q u v := by
  obtain ⟨_,pp,l⟩ := first
  obtain ⟨_,qq,r⟩ := other
  exact count_read_unique w (T:=BVLeft Q e o A B p F) (U:=BVLeft Q e o A B p F)
    (fun _ _ _ _ ab => ⟨fun hit => bv_left_move w hit ab,
      fun hit => bv_left_move w hit (am_rev ab)⟩) l r (am_congr w pp qq am_refl am_refl)

/-- One fixed point away from the old positions. A single exception
    count suffices before any representative of the old sums is chosen. -/
theorem ba_remove (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (list : BVList Q e o A B j F) (point : BUPoint Q e o A B x y) (new : BVFresh Q F x) :
    BVOutside Q e o (fun p => ∀ a s, BARead Q e o A B p F a s →
      ∃ b v t, BARead Q e o A B p (BVInsert Q F x y) b v ∧ BVCell Q e o p x y t ∧
        IntrinsicSum Q b e a ∧ IntrinsicSum Q v t s) := by
  refine bv_map (bv_join w (bv_seen w hA hB point) (bv_avoid w list point.1 new)) ?_
  rintro p hp ⟨yes,no⟩ a s ⟨m,pp,read⟩
  obtain ⟨t,cell,ht,nt,tm,hit⟩ := yes m pp
  have seen : BQSeen Q e o (BVLeft Q e o A B p F) m t :=
    ⟨ht,nt,tm,hit,no y t cell⟩
  obtain ⟨b,v,rest,be,vt⟩ := ba_take w read (fun _ _ => bv_left_move w) seen
  exact ⟨b,v,t,⟨m,pp,bv_scan rest (bv_cut w hp pp cell)⟩,cell,be,vt⟩

theorem ba_cells (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (other : BUPoint Q e o A B z v) :
    BVOutside Q e o (fun p => ∀ i j, BVCell Q e o p x y i → BVCell Q e o p z v j →
      (SameRow Q i j ↔ SameRow Q x z ∧ SameRow Q y v)) := by
  rcases bv_pair w pt other with pair|apart
  · refine bv_all w ?_
    intro p hp i j l r
    obtain ⟨_,_,pp⟩ := cd_mul w hp.1 hp.1
    exact ⟨fun _ => pair,fun eq =>
      bv_cell_same w hp pp (bv_cell_move w l eq.1 eq.2 am_refl) r⟩
  refine bv_map apart ?_
  intro p hp diff i j l r
  obtain ⟨_,_,pp⟩ := cd_mul w hp.1 hp.1
  exact ⟨fun ij => (diff j (bv_cell_move w l am_refl am_refl ij) r).elim,
    fun eq => bv_cell_same w hp pp (bv_cell_move w l eq.1 eq.2 am_refl) r⟩

#print axioms BARead
#print axioms ba_single
#print axioms ba_remove
#print axioms ba_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
