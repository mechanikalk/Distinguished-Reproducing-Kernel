import BSzFlat
import BSzStop

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f t s : X} {F G W : X → X → Prop}

/-- The row sum of two responses is again a response. -/
theorem bsz_cover_sum (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (aux : BOData Q e o G) :
    ∃ H, BOData Q e o H ∧
      ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
        F n x → G n y → H n z → IntrinsicSum Q x y z := by
  refine ⟨fun n z => ∃ x y, F n x ∧ G n y ∧ IntrinsicSum Q x y z,⟨?_,?_,?_⟩,?_⟩
  · intro n hn nn
    obtain ⟨x,nx⟩ := src.1 n hn nn
    obtain ⟨y,ny⟩ := aux.1 n hn nn
    obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
    exact ⟨z,x,y,nx,ny,xy⟩
  · rintro n z hn nn ⟨x,y,nx,ny,xy⟩
    exact whole_add w (src.2.1 n x hn nn nx) (aux.2.1 n y hn nn ny) xy
  · rintro n m z t hn nn nm ⟨x,y,nx,ny,xy⟩ ⟨a,b,ma,mb,ab⟩
    exact (an_group w).single ((ag_rows w (src.2.2 n m x a hn nn nm nx ma)
      (aux.2.2 n m y b hn nn nm ny mb) am_refl).mp xy) ab
  rintro n x y z hn nn nx ny ⟨a,b,na,nb,ab⟩
  exact (ag_rows w (src.2.2 n n a x hn nn am_refl na nx)
    (aux.2.2 n n b y hn nn am_refl nb ny) am_refl).mp ab

theorem bsz_cover_pos (w : rw_marked Q e o f M D P) :
    ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
      BSzKeep Q e o W (BAOnes Q e) n x → rc_count Q e o x := by
  rintro n x _ _ (⟨_,xe⟩|⟨_,xo⟩)
  · exact count_move w (count_one w) (am_rev xe)
  exact rc_null xo

/-- At a stopped row sharing a prime p with t the quotient by p is
    stopped one layer earlier. Add the earlier indicator at stride p
    for each prime step in t. Overlap only increases this upper bound. -/
theorem bsz_cover_parts (w : rw_marked Q e o f M D P)
    (path : BInStack Q e o (BAOnes Q e) s W)
    (old : BSzFlat Q e o (BSzKeep Q e o W (BAOnes Q e)))
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ G, BOData Q e o G ∧ BSzFlat Q e o G ∧
      ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → G n x →
        rc_count Q e o x ∧ (BSzStop Q e o (BInPass Q e o W) n →
          ¬ BSpAvoid Q e o t n → Within Q e o e x) := by
  have data := (bin_layer w (ba_ones w) path).2
  have keep := bsz_keep w data (ba_ones w)
  have pos := bsz_cover_pos (W := W) w
  refine count_prime_induction w ht nt (fun a =>
    ∃ G, BOData Q e o G ∧ BSzFlat Q e o G ∧
      ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → G n x →
        rc_count Q e o x ∧ (BSzStop Q e o (BInPass Q e o W) n →
          ¬ BSpAvoid Q e o a n → Within Q e o e x)) ?_ ?_
  · intro a ae
    refine ⟨_,keep,old,?_⟩
    intro n x hn nn nx
    exact ⟨pos n x hn nn nx,fun _ bad => (bad
      (fun p hp pn pa => bsp_avoid_unit w n p hp pn (cd_move w pa am_refl ae))).elim⟩
  rintro p a b hp ha _ ⟨G,src,small,covers⟩ pa
  have spaced := bk_stride w keep hp.1 hp.2.1
  have flat := bsz_flat_space w keep pos old hp.1 hp.2.1
  obtain ⟨H,out,add⟩ := bsz_cover_sum w src spaced
  refine ⟨H,out,bsz_flat_add w src spaced small flat add,?_⟩
  intro n z hn nn nz
  obtain ⟨x,nx⟩ := src.1 n hn nn
  obtain ⟨y,ny⟩ := spaced.1 n hn nn
  obtain ⟨hx,prev⟩ := covers n x hn nn nx
  have hy : rc_count Q e o y := by
    rcases ny with ⟨d,hd,pd,dy⟩|⟨_,yo⟩
    · exact pos d y hd (fun eq => nn ((am_zero w pd).mpr (.inr eq))) dy
    exact rc_null yo
  have xy := add n x y z hn nn nx ny nz
  refine ⟨count_add w hx hy xy,?_⟩
  intro stop bad
  rcases cd_decide w hp.1 hn with ⟨d,hd,pd⟩|miss
  · have nd := fun eq => nn ((am_zero w pd).mpr (.inr eq))
    have dp := aq_comm w pd (cd_axis w hd)
    have down := bsz_down w data (bsz_pos w path) hn nn stop hd nd
      ⟨p,hp.1,dp⟩ (cd_drop w hd hp.1 nn dp hp.2.2.1)
    have ey := spaced.2.2 n n e y hn nn am_refl (.inl ⟨d,hd,pd,.inl ⟨down,am_refl⟩⟩) ny
    exact ⟨x,hx,(ag_rows w (am_rev ey) am_refl am_refl).mp (an_swap w xy)⟩
  exact within_trans w (prev stop (fun clear =>
    bad ((bsp_avoid_more w hp ha pa n).mpr ⟨clear,miss⟩))) ⟨y,hy,xy⟩

#print axioms bsz_cover_sum
#print axioms bsz_cover_pos
#print axioms bsz_cover_parts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
