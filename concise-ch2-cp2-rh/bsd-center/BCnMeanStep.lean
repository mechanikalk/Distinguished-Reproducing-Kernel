import BCnMeanLine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f a b c d h l n r s t u v x y z s₀ t₀ A H Y : X}

/-- Restore the three factors of the newest mass term. -/
theorem bcn_mean_part (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (term : BCnPart Q e o G l n h)
    (total : BOTotal Q e o G n x) (nb : IntrinsicSum Q n e b) (bc : IntrinsicSum Q b e c)
    (lx : am_mul Q e o l x z) (bh : am_mul Q e o b h r) (cr : am_mul Q e o c r H) :
    am_mul Q e o n H z := by
  obtain ⟨B,C,U,V,q,y,nB,BC,nC,BU,_,Vq,obs,qy⟩ := term
  have Bb := (an_group w).single nB nb
  have Cc := (an_group w).single ((ag_rows w Bb am_refl am_refl).mp BC) bc
  have nc := am_move w nC am_refl Cc am_refl
  have bU := am_move w BU Bb am_refl am_refl
  have hu := count_mul w hn (rc_succ (rc_succ hn nb) bc) nc
  have yx := bk_same w (bo_sum_data w data) obs total
  have Vh := bhc_assoc w Vq (am_move w qy am_refl yx am_refl) lx
  exact bhc_assoc w nc cr (bhc_assoc w (aq_comm w bU (cd_axis w hu)) bh Vh)

/-- Cancel n to obtain A = b·t₀ + H, where H = c·b·h.
    Expanding c·H as n·H + H + H accounts for the two copies of h. -/
theorem bcn_mean_step (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (nb : IntrinsicSum Q n e b) (bc : IntrinsicSum Q b e c)
    (s₀h : IntrinsicSum Q s₀ h s) (old : IntrinsicSum Q s₀ s₀ t₀) (ss : IntrinsicSum Q s s t)
    (nt : am_mul Q e o n t₀ d) (bd : am_mul Q e o b d Y)
    (na : am_mul Q e o n a A) (Yz : IntrinsicSum Q Y z A)
    (bh : am_mul Q e o b h r) (cr : am_mul Q e o c r H) (nH : am_mul Q e o n H z)
    (bt : am_mul Q e o b t u) (ca : am_mul Q e o c a v) (cu : am_mul Q e o c u y) :
    IntrinsicSum Q y z v := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rb := cd_axis w (rc_succ hn nb)
  have rc := cd_axis w (rc_succ (rc_succ hn nb) bc)
  obtain ⟨B,bt₀,_⟩ := am_total w rb t₀
  have nB := packet_commute w bt₀ nt bd
  obtain ⟨L,BH⟩ := plus B H
  obtain ⟨_,nL,_⟩ := am_total w (cd_axis w hn) L
  have La := (am_cancel w nn nL na).mpr (grp.single (ag_distrib w BH nB nH nL) Yz)
  have Ba := (ag_rows w am_refl am_refl La).mp BH
  obtain ⟨C,cB,_⟩ := am_total w rc B
  obtain ⟨K,cH,_⟩ := am_total w rc H
  obtain ⟨J,bH,_⟩ := am_total w rb H
  obtain ⟨I,HH⟩ := plus H H
  have zI := az_rotate w (ad_right w grp nb nH am_one_left bH) HH
    (ad_right w grp bc bH am_one_left cH)
  obtain ⟨q,hh⟩ := plus h h
  obtain ⟨g,bq,_⟩ := am_total w rb q
  obtain ⟨_,cg,_⟩ := am_total w rc g
  have Bg := ag_distrib w (bp_grid w s₀h s₀h ss old hh) bt₀ bq bt
  have pI := grp.single (ag_distrib w (ag_distrib w hh bh bh bq) cr cr cg) HH
  have CI := ag_distrib w Bg cB (am_move w cg am_refl am_refl pI) cu
  exact defect_assoc w CI (an_swap w zI) (ag_distrib w Ba cB cH ca)

#print axioms bcn_mean_part
#print axioms bcn_mean_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
