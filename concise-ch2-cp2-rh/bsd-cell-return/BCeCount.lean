import BUlReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

theorem bce_mark_move (w : rw_marked Q e o f M D P)
    (left : BVMarked Q e o p F t) (ts : SameRow Q t s) : BVMarked Q e o p F s := by
  obtain ⟨x,y,mark,cell⟩ := left
  exact ⟨x,y,mark,bv_cell_move w cell am_refl am_refl ts⟩

/-- Only the last transition needs to be read again to change the
    representative of the count while retaining the position sum. -/
theorem bce_read_move (w : rw_marked Q e o f M D P)
    (read : CountRead Q e o C m a s) (ab : SameRow Q a b) : CountRead Q e o C m b s := by
  rcases count_read_cases read with ⟨mo,ao,so⟩|⟨n,j,u,hn,prev,nm,step⟩
  · exact count_read_start mo (am_trans (am_rev ab) ao) so
  refine count_read_next hn prev nm ?_
  rcases step with ⟨hit,ja,us⟩|⟨miss,ja,us⟩
  · exact .inl ⟨hit,(ag_rows w am_refl am_refl ab).mp ja,us⟩
  exact .inr ⟨miss,am_trans ja ab,us⟩

/-- Inserting an unmarked cell adds one to the marked count and
    its position to the sum. Removing that row recovers the old scan. -/
theorem bce_count (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p m)
    (old : CountRead Q e o (BVMarked Q e o p F) m a s)
    (test : ∀ t, BVMarked Q e o p F t ∨ ¬ BVMarked Q e o p F t)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (tm : Within Q e o t m)
    (cell : BVCell Q e o p x y t) (fresh : ¬ BVMarked Q e o p F t)
    (next : IntrinsicSum Q a e b) :
    ∃ u, CountRead Q e o (BVMarked Q e o p (BVInsert Q F x y)) m b u ∧
      IntrinsicSum Q s t u ∧
      ∀ j, BVMarked Q e o p (BVInsert Q F x y) j ∨ ¬ BVMarked Q e o p (BVInsert Q F x y) j := by
  let marked := BVMarked Q e o p (BVInsert Q F x y)
  have hit : marked t := (blf_mark w).mpr (.inr cell)
  have check : ∀ j, marked j ∨ ¬ marked j := by
    intro j
    rcases test j with yes|no
    · exact .inl ((blf_mark w).mpr (.inl yes))
    rcases hs_row_cases w t j with tj|diff
    · exact .inl (bce_mark_move w hit tj)
    exact .inr (fun mark => diff (bv_cell_same w hp pp cell
      (((blf_mark w).mp mark).resolve_left no)))
  obtain ⟨c,u,read⟩ := count_read_exists (T:=marked) w (fun j _ => check j)
    (count_read_counts w old).1
  obtain ⟨d,v,cut,dc,vt⟩ := ba_take (x:=t) w read (fun _ _ => bce_mark_move w) ⟨ht,nt,tm,hit⟩
  have back : CountRead Q e o (BVMarked Q e o p F) m d v := by
    refine bv_scan cut ?_
    intro j
    constructor
    · rintro ⟨mark,diff⟩
      exact ((blf_mark w).mp mark).resolve_right (fun other =>
        diff (bv_cell_same w hp pp other cell))
    exact fun yes => ⟨(blf_mark w).mpr (.inl yes),fun jt => fresh (bce_mark_move w yes jt)⟩
  obtain ⟨da,vs⟩ := count_read_unique w (T:=BVMarked Q e o p F) (U:=BVMarked Q e o p F)
    (fun _ _ _ _ ij => ⟨fun yes => bce_mark_move w yes ij,
      fun yes => bce_mark_move w yes (am_rev ij)⟩) back old am_refl
  have cb := (an_group w).single ((ag_rows w da am_refl am_refl).mp dc) next
  exact ⟨u,bce_read_move w read cb,(ag_rows w vs am_refl am_refl).mp vt,check⟩

#print axioms bce_mark_move
#print axioms bce_read_move
#print axioms bce_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
