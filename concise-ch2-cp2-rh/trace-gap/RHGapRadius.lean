import RHGapSmall
import RHIntervalFocus
import RHShellLimit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J U V W Y Z : X}

/-- A single positive tolerance controls both summands of a sum.
    The factor four is obtained by two doublings. -/
theorem gap_radius (w : rw_marked Q e o f M D P) (pa : ro_positive Q e o a) :
    ∃ b, ro_positive Q e o b ∧
      (∀ j, ro_less Q e o j b → ro_less Q e o j a) ∧
      ∀ x y z i n m, IntrinsicSum Q x y z → NormAt Q e o x i → NormAt Q e o y n →
        NormAt Q e o z m → ro_less Q e o i b → ro_less Q e o n b → ro_less Q e o m a := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have half {a : X} (p : ro_positive Q e o a) :
      ∃ b, ro_positive Q e o b ∧ IntrinsicSum Q b b a := by
    obtain ⟨t,ee⟩ := total e e
    have pt := ro_rise w (ro_unit w).1 (ro_unit w) ee
    have rt := an_sum_axis w am_unit am_unit ee
    obtain ⟨b,bt⟩ := ap_divide w rt (am_star_axis w (ro_self w p.1)) pt.2
    exact ⟨b,⟨ro_quot w pt.1 p.1 pt.2 bt,fun h => p.2 ((am_zero w bt).mpr (.inl h))⟩,
      (ri_double w ee).mp (aq_comm w bt rt)⟩
  obtain ⟨c,pc,cc⟩ := half pa
  obtain ⟨b,pb,bb⟩ := half pc
  have twice {j l v : X} (p : ro_positive Q e o l) (ll : IntrinsicSum Q l l v)
      (lt : ro_less Q e o j l) : ro_less Q e o j v := by
    obtain ⟨r,pr,jr⟩ := lt
    obtain ⟨t,rl⟩ := total r l
    exact ⟨t,ro_rise w pr.1 p rl,az_rotate w jr rl ll⟩
  refine ⟨b,pb,fun _ lt => twice pc cc (twice pb bb lt),?_⟩
  rintro x y z i n m xy ni nn nm ⟨u,pu,iu⟩ ⟨v,pv,nv⟩
  obtain ⟨j,ij⟩ := total i n
  obtain ⟨k,uv⟩ := total u v
  obtain ⟨l,jj⟩ := total j j
  obtain ⟨r,kk⟩ := total k k
  have pk := ro_rise w pu.1 pv uv
  have jk := raq_medial w iu nv ij uv bb
  obtain ⟨d,yd⟩ := group.reversible.onto y x
  obtain ⟨_,sy,_⟩ := id nn
  obtain ⟨_,sx,_⟩ := id ni
  obtain ⟨_,dd⟩ := scalar_norm w (az_diff_axis w (am_star_axis w sy) (am_star_axis w sx) yd)
  exact shell_below w (interval_parallelogram w ni nn xy yd nm dd ij jj)
    (ro_diag w (norm_pair_axis w dd)) ⟨r,ro_rise w pk.1 pk kk,raq_medial w jk jk jj kk cc⟩

theorem gap_raise (w : rw_marked Q e o f M D P)
    (pa : ro_real_square Q e o a) (ba : IntrinsicSum Q b a c) (lt : ro_less Q e o j b) :
    ro_less Q e o j c := by
  obtain ⟨u,pu,ju⟩ := lt
  obtain ⟨v,ua⟩ := (an_group w).reversible.toProbeSum.total u a
  exact ⟨v,ro_rise w pa pu (an_swap w ua),az_rotate w ju ua ba⟩

/-- Cancel a positive scale from k r + q < k b. -/
theorem gap_unscale (w : rw_marked Q e o f M D P)
    (pk : ro_positive Q e o k) (pb : ro_positive Q e o b) (pr : ro_real_square Q e o r)
    (kr : am_mul Q e o k r j) (kb : am_mul Q e o k b a)
    (pq : ro_real_square Q e o q) (jq : IntrinsicSum Q j q h)
    (lt : ro_less Q e o h a) : ro_less Q e o r b := by
  have group := an_group w
  obtain ⟨y,ry⟩ := group.reversible.onto r b
  have ry' := az_diff_axis w (am_star_axis w (ro_self w pr)) (am_star_axis w (ro_self w pb.1)) ry
  obtain ⟨_,ky,_⟩ := am_total w (ad_axis w kb) y
  obtain ⟨u,pu,ju⟩ := shell_below w jq pq lt
  have ku := am_move w ky am_refl am_refl (group.cancel (ag_distrib w ry kr ky kb) ju am_refl)
  exact ⟨y,⟨ro_quot w pk.1 pu.1 pk.2 (aq_comm w ku ry'),
    fun h => pu.2 ((am_zero w ku).mpr (.inr h))⟩,ry⟩

#print axioms gap_radius
#print axioms gap_raise
#print axioms gap_unscale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
