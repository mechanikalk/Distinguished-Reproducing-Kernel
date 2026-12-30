import OPFiveDescentStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Reduce x below g and compare the reflected input. If five divided
    both predecessors, both inputs would agree with two modulo five,
    forcing their sum plus one, g, to be a multiple of five. -/
theorem op_five_reduce (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (ne : ¬ SameRow Q g e)
    (miss : ¬ CountDvd Q e o q g) (hx : rc_count Q e o x)
    (xe : IntrinsicSum Q x e z) (xz : am_mul Q e o x z a)
    (_hs : rc_count Q e o s) (se : IntrinsicSum Q s e a) (gs : CountDvd Q e o g s) :
    ∃ y l r b, rc_count Q e o y ∧ IntrinsicSum Q y e l ∧ Within Q e o l g ∧
      am_mul Q e o y l r ∧ rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ IntrinsicSum Q b e r ∧
      CountDvd Q e o g b ∧ ¬ CountDvd Q e o q b := by
  have hq := op_five_prime w two three four five
  obtain ⟨j,hj,gj⟩ := gs
  have ae := residue_symm (residue_add_multiple w (count_one w) hg ng hj gj (an_swap w se))
  obtain ⟨k,y,hk,hy,⟨u,hu,nu,yu⟩,m,gk,my⟩ := residue_exists w hx hg ng
  obtain ⟨v,hv,vu⟩ := (rc_cases hu).resolve_left nu
  obtain ⟨i,yi⟩ := (an_group w).reversible.toProbeSum.total y e
  have iv := bezout_translate w (an_swap w vu) yi yu
  obtain ⟨r,_,yr⟩ := cd_mul w hy (rc_succ hy yi)
  have yx := residue_add_multiple w hy hg ng hk gk (an_swap w my)
  have iz := residue_add_right w hg ng yx (count_one w) yi xe
  have re := residue_trans w hg (residue_mul w hg ng yx iz yr xz) ae
  obtain ⟨b,hb,nb,be,gb⟩ := op_five_before w hg ne hy yi yr re
  rcases cd_decide w hq.1 hb with qb|free
  · obtain ⟨n,_,vn⟩ := cd_mul w hv hu
    have hit := residue_trans w hg (op_five_mirror w hg ng hy hv yi vu iv yr vn) re
    obtain ⟨c,hc,nc,ce,gc⟩ := op_five_before w hg ne hv vu vn hit
    refine ⟨v,u,n,c,hv,vu,⟨y,hy,an_swap w yu⟩,vn,hc,nc,ce,gc,?_⟩
    intro qc
    have yd := (op_five_value w two three four five hy yi yr hb be).2 qb
    have vd := (op_five_value w two three four five hv vu vn hc ce).2 qc
    have it := residue_add_right w hq.1 hq.2.1 yd (count_one w) yi three
    have gq := residue_add w hq.1 hq.2.1 it vd iv (az_rotate w four two five)
    exact miss (residue_dvd_transport w hq.1 (residue_symm gq) (cd_self w hq.1))
  exact ⟨y,i,r,b,hy,yi,⟨v,hv,iv⟩,yr,hb,nb,be,gb,free⟩

#print axioms op_five_reduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
