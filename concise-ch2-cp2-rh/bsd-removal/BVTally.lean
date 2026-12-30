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

/-- Count the remaining hits of the very same equation. The point at
    infinity is retained. -/
def BVTally (Q : X → X → Prop) (e o A B p : X) (F : X → X → Prop) (N : X) : Prop :=
  ∃ m a s, am_mul Q e o p p m ∧ CountRead Q e o (BVLeft Q e o A B p F) m a s ∧
    IntrinsicSum Q a e N

theorem bv_scan (read : CountRead Q e o H' m a s) (test : ∀ t, H' t ↔ I' t) :
    CountRead Q e o I' m a s := by
  refine read (CountRead Q e o I') (fun _ _ _ mo ao so => count_read_start mo ao so) ?_
  rintro i t j u k v hi prev it (⟨yes,jk,ut⟩|⟨no,jk,uv⟩)
  · exact count_read_next hi prev it (.inl ⟨(test t).mp yes,jk,ut⟩)
  exact count_read_next hi prev it (.inr ⟨fun hit => no ((test t).mpr hit),jk,uv⟩)

theorem bv_first (total : BUCount Q e o A B p N) :
    BVTally Q e o A B p (fun _ _ => False) N := by
  obtain ⟨m,a,s,pp,read,ae⟩ := total
  refine ⟨m,a,s,pp,bv_scan read ?_,ae⟩
  exact fun _ => ⟨fun hit => ⟨hit,fun h => by obtain ⟨_,_,bad,_⟩ := h; exact bad⟩,
    fun hit => hit.1⟩

theorem bv_single (w : rw_marked Q e o f M D P) (left : BVTally Q e o A B p F N)
    (right : BVTally Q e o A B p F R) : SameRow Q N R := by
  obtain ⟨_,_,_,pp,l,ae⟩ := left
  obtain ⟨_,_,_,qq,r,be⟩ := right
  have ab := (count_read_unique w (T:=BVLeft Q e o A B p F) (U:=BVLeft Q e o A B p F)
    (fun _ _ _ _ ts => ⟨fun hit => bv_left_move w hit ts,
      fun hit => bv_left_move w hit (am_rev ts)⟩) l r (am_congr w pp qq am_refl am_refl)).1
  exact (an_group w).single ((ag_rows w ab am_refl am_refl).mp ae) be

theorem bv_cut (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p m)
    (cell : BVCell Q e o p x y t) (s : X) :
    (BVLeft Q e o A B p F s ∧ ¬ SameRow Q s t) ↔
      BVLeft Q e o A B p (BVInsert Q F x y) s := by
  constructor
  · rintro ⟨⟨hit,no⟩,st⟩
    refine ⟨hit,?_⟩
    rintro ⟨a,b,prev|⟨ax,by'⟩,other⟩
    · exact no ⟨a,b,prev,other⟩
    exact st (bv_cell_same w hp pp (bv_cell_move w other ax by' am_refl) cell)
  rintro ⟨hit,no⟩
  refine ⟨⟨hit,?_⟩,fun st => no ⟨x,y,.inr ⟨am_refl,am_refl⟩,
    bv_cell_move w cell am_refl am_refl (am_rev st)⟩⟩
  rintro ⟨u,v,prev,other⟩
  exact no ⟨u,v,.inl prev,other⟩

#print axioms BVTally
#print axioms bv_scan
#print axioms bv_first
#print axioms bv_single
#print axioms bv_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
