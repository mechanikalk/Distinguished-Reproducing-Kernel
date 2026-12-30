import BYcTail
import BYcBig
import BYcRate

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The cost of extending the magnitude scan from m to d*m is at most (c*d)*l. -/
theorem byc_interval (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hl : rc_count Q e o l) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dm : am_mul Q e o d m n)
    (old : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o m a)
    (new : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o n b)
    (read : BOScan Q e o (BSmSize Q e o G) o n u)
    (hc : rc_count Q e o c) (cn : am_mul Q e o c n v) (uv : Within Q e o u v)
    (cd : am_mul Q e o c d x) (xl : am_mul Q e o x l y)
    (ay : IntrinsicSum Q a y z) : Within Q e o b z := by
  have ha := byc_pos w old
  have hb := byc_pos w new
  have hy := count_mul w (count_mul w hc hd cd) hl xl
  obtain ⟨r,_,ma⟩ := cd_mul w hm ha
  obtain ⟨s,_,mb⟩ := cd_mul w hm hb
  obtain ⟨t,lu,_⟩ := am_total w (cd_axis w hl) u
  obtain ⟨i,rt⟩ := (an_group w).reversible.toProbeSum.total r t
  have first := byc_tail w data hl hm (count_mul w hd hm dm)
    (byc_expand w hd nd hm dm) old new read ma mb lu rt
  obtain ⟨j,_,my⟩ := cd_mul w hm hy
  obtain ⟨k,_,mz⟩ := cd_mul w hm (count_add w ha hy ay)
  have xm := am_compose w cd dm cn
  have lv := packet_commute w (aq_comm w xm (cd_axis w hm)) (aq_comm w xl (cd_axis w hl)) my
  exact be_order w hm nm hb (count_add w ha hy ay) mb mz (within_trans w first
    (bds_harmonic_add w (bo_inside w) (be_mono w hl uv lu lv) rt (ag_distrib w ay ma my mz)))

/-- The common bound k covers half the last scan. -/
theorem byc_reserve (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (yy : IntrinsicSum Q y y z) (yz : IntrinsicSum Q y z u)
    (ua : Within Q e o u a) (cy : Within Q e o c y)
    (dy : Within Q e o d y) (ad : IntrinsicSum Q a d v) (bv : Within Q e o b v) :
    ∃ k r j, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ IntrinsicSum Q k k r ∧
      Within Q e o b r ∧ IntrinsicSum Q k c j ∧ Within Q e o j a := by
  obtain ⟨g,hg,ug⟩ := ua
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,zg⟩ := plus z g
  have hz := count_add w hy hy yy
  have hk := count_add w hz hg zg
  have nk := fun ko => ny (ro_proper w (roc_nonnegative w hy) (roc_nonnegative w hy)
    ((ag_rows w am_refl am_refl (ro_proper w (roc_nonnegative w hz) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl ko).mp zg)).1).mp yy)).1
  have ky := defect_assoc w (an_swap w zg) (an_swap w yz) (an_swap w ug)
  obtain ⟨r,kk⟩ := plus k k
  obtain ⟨j,kc⟩ := plus k c
  obtain ⟨s,kz⟩ := plus k z
  have ay := defect_assoc w ky yy kz
  exact ⟨k,r,j,hk,nk,kk,within_trans w bv (within_trans w
    (bds_harmonic_add w (bo_inside w) dy ad ay)
    (bds_harmonic_add w (bo_inside w) ⟨g,hg,zg⟩ kz kk)),kc,
    bds_harmonic_add w (bo_inside w) cy kc ky⟩

#print axioms byc_interval
#print axioms byc_reserve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
