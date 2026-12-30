import OPTriCube

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The two mixed squares account for both copies of three.
    In the remaining scan, a full power reading exactly r
    forces the mixed squares to return modulo r². Without
    such a power, the two mixed readings themselves disagree. -/
theorem op_tri_nine {N R A Q' Y I C H B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hr : CountPrime Q e o r) (rt : ¬ SameRow Q r t) (rr : am_mul Q e o r r p)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s a) (gg : IntrinsicSum Q g g a)
    (xe : CongruentCount Q e o r x e) (nx : ¬ CongruentCount Q e o p x e)
    (rd : ¬ CountDvd Q e o r d) (pow : rpow_at Q e o r k A)
    (read : DivisorRead Q e o R j u) (sa : CountDvd Q e o u A)
    (tt : am_mul Q e o t t N) (hv : rc_count Q e o v) (tv : am_mul Q e o N v R)
    (odd : ¬ CountDvd Q e o d R)
    (rule : ∀ l, CountPrime Q e o l → CountDvd Q e o l R → (¬ SameRow Q l t) →
      ∃ g b n, rpow_at Q e o r g b ∧ IntrinsicSum Q r b n ∧ CongruentCount Q e o l n d)
    (hq : CountPrime Q e o q) (one : CongruentCount Q e o t q e)
    (full : rpow_at Q e o q d Q') (scan : DivisorRead Q e o Q' i c)
    (rh : rpow_at Q e o r h b) (tb : am_mul Q e o t b c) (rc : CountDvd Q e o r c)
    (hy : CountPrime Q e o y) (one' : CongruentCount Q e o t y e)
    (full' : rpow_at Q e o y d Y) (scan' : DivisorRead Q e o Y I C)
    (rh' : rpow_at Q e o r H B) (tb' : am_mul Q e o t B C) (rc' : CountDvd Q e o r C)
    (oq : ¬ CountDvd Q e o d q) (qq : am_mul Q e o q q Q')
    (oy : ¬ CountDvd Q e o d y) (yy : am_mul Q e o y y Y)
    (diff : ¬ SameRow Q q y) (qy : am_mul Q e o Q' Y z) (zv : am_mul Q e o z v x) : False := by
  have ht := count_prime_three w two three
  have hp := count_mul w hr.1 hr.1 rr
  have np := aq_live w rr hr.2.1 hr.2.1
  have hz := count_mul w (count_mul w hq.1 hq.1 qq) (count_mul w hy.1 hy.1 yy) qy
  have none : ¬ OPExactDonor Q e o r R := by
    rintro ⟨z',j',a',f',v',hz',zx,tj,zj,power,br⟩
    obtain ⟨_,qt,qe⟩ := op_tri_cube w three hr hq full scan rc
    obtain ⟨_,yt,ye⟩ := op_tri_cube w three hr hy full' scan' rc'
    obtain ⟨_,cube,ue⟩ := op_tri_cube_rest w hr xe qy hv zv qt qe yt ye
    obtain ⟨jd,m,hm,am',back,off⟩ := op_tri_rest w two three hr rd pow rr read sa tt hv tv
      cube ue odd rule hz' zx tj zj power br
    have exact' := rpow_move w zj am_refl jd am_refl
    have zz := (rpow_step w (rpow_one w (cd_axis w hz'.1)) two).mp exact'
    have pc := op_mixed_high w two three hr rt rr hz' zz power br hq oq qq scan rh tb rc
    have pc' := op_mixed_high w two three hr rt rr hz' zz power br hy oy yy scan' rh' tb' rc'
    have fQ := op_quint_power w ht three hr rt rr hq full scan pc
    have fY := op_quint_power w ht three hr rt rr hy full' scan' pc'
    have fZ := op_period_pair w hr hp np qy fQ fY
    exact op_tri_finish w two three hr rr hg rg eg hs se rs gg xe nx tt hv tv hz zv fZ
      hz' (fun dz => odd (cd_trans w dz zx)) zz exact' power br hm am' back off
  obtain ⟨fR,ft⟩ := op_quint_period w two ht hr rd pow rr read sa none
  have ff := ft (cd_trans w ⟨t,ht.1,tt⟩ ⟨v,hv,tv⟩)
  have free := op_mixed_free_div w hr hp np hv tv (op_period_pair w hr hp np tt ff ff) fR
  exact op_tri_pair w two three four hr rt rr hg rg eg hs se rs gg xe nx hq one full scan rh tb rc
    hy one' full' scan' rh' tb' rc' diff qy hv zv free

#print axioms op_tri_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
