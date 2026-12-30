import OPPowerGrowth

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

/-- The second coefficient g advances by s. Its double plus n
    tracks n² whenever s agrees with n modulo r. -/
theorem op_triangle_step (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hn : rc_count Q e o n)
    (ns : CongruentCount Q e o r n s)
    (gg : IntrinsicSum Q g g b) (bn : IntrinsicSum Q b n c)
    (nn : am_mul Q e o n n d) (cd : CongruentCount Q e o r c d)
    (gs : IntrinsicSum Q g s h) (ne : IntrinsicSum Q n e j)
    (hh : IntrinsicSum Q h h i) (ij : IntrinsicSum Q i j k)
    (jj : am_mul Q e o j j l) : CongruentCount Q e o r k l := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hj := rc_succ hn ne
  obtain ⟨u,ss⟩ := plus s s
  obtain ⟨v,ue⟩ := plus u e
  obtain ⟨z,nt⟩ := plus n n
  obtain ⟨a,ze⟩ := plus z e
  have bi := raq_medial w gs gs gg ss hh
  have cv := raq_medial w bi ne bn ue ij
  obtain ⟨x,_,nj⟩ := cd_mul w hn hj
  have dn := ag_distrib w ne nn (am_one_right w (cd_axis w hn)) nj
  have xj := ad_right w (an_group w) ne nj am_one_left jj
  have na := az_rotate w nt ne ze
  have da := az_rotate w dn na xj
  have uz := residue_add w hr.1 hr.2.1 (residue_symm ns) (residue_symm ns) ss nt
  exact residue_add w hr.1 hr.2.1 cd (residue_add_right w hr.1 hr.2.1 uz (count_one w) ue ze) cv da

/-- Recover (1+y)^n = 1 + ys, s = n + yg, while retaining
    2g+n congruent to n² modulo each prime r dividing y. -/
theorem op_return_triangle (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hy : rc_count Q e o y) (ry : CountDvd Q e o r y)
    (ey : IntrinsicSum Q e y x) (pow : rpow_at Q e o x n v) :
    ∃ g h s a b c d, rc_count Q e o g ∧ am_mul Q e o y g h ∧
      IntrinsicSum Q n h s ∧ am_mul Q e o y s a ∧ IntrinsicSum Q e a v ∧
      IntrinsicSum Q g g b ∧ IntrinsicSum Q b n c ∧ am_mul Q e o n n d ∧
      CongruentCount Q e o r c d := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have ho : rc_count Q e o o := rc_null am_refl
  refine rpow_induct pow (fun n v => ∃ g h s a b c d, rc_count Q e o g ∧
    am_mul Q e o y g h ∧ IntrinsicSum Q n h s ∧ am_mul Q e o y s a ∧
    IntrinsicSum Q e a v ∧ IntrinsicSum Q g g b ∧ IntrinsicSum Q b n c ∧
    am_mul Q e o n n d ∧ CongruentCount Q e o r c d) ?_ ?_
  · intro n v no ve
    have yo := am_zero_right w (cd_axis w hy)
    have oo := (zero o).2
    exact ⟨o,o,o,o,o,o,o,ho,yo,(ag_rows w (am_rev no) am_refl am_refl).mp oo,yo,
      (ag_rows w am_refl am_refl (am_rev ve)).mp (zero e).2,oo,
      (ag_rows w am_refl (am_rev no) am_refl).mp oo,
      am_move w (am_zero_right w (cd_axis w ho)) (am_rev no) (am_rev no) am_refl,
      residue_refl w ho hr.1 hr.2.1⟩
  intro n j v z pv ih ne xv
  obtain ⟨g,h,s,a,b,c,d,hg,yg,nh,ys,ea,gg,bn,nn,cd⟩ := ih
  have hn := rpow_count pv
  have hs := count_add w hn (count_mul w hy hg yg) nh
  have hv := count_add w (count_one w) (count_mul w hy hs ys) ea
  obtain ⟨g',gs⟩ := plus g s
  have hg' := count_add w hg hs gs
  obtain ⟨h',_,yg'⟩ := cd_mul w hy hg'
  obtain ⟨s',sv⟩ := plus s v
  obtain ⟨a',_,ys'⟩ := cd_mul w hy (count_add w hs hv sv)
  obtain ⟨q,_,yv⟩ := cd_mul w hy hv
  have jh := raq_medial w nh ea ne (ag_distrib w gs yg ys yg') sv
  have ea' := az_rotate w ea (ag_distrib w sv ys yv ys') (ad_right w law ey am_one_left yv xv)
  obtain ⟨b',bb⟩ := plus g' g'
  obtain ⟨c',bj⟩ := plus b' j
  obtain ⟨d',_,jj⟩ := cd_mul w (rc_succ hn ne) (rc_succ hn ne)
  obtain ⟨l,hl,rl⟩ := cd_trans w ry (show CountDvd Q e o y h from ⟨g,hg,yg⟩)
  have ns := residue_add_multiple w hn hr.1 hr.2.1 hl rl nh
  exact ⟨g',h',s',a',b',c',d',hg',yg',jh,ys',ea',bb,bj,jj,
    op_triangle_step w hr hn ns gg bn nn cd gs ne bb bj jj⟩

#print axioms op_triangle_step
#print axioms op_return_triangle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
