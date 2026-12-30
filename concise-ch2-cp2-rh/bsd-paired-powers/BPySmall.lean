import BPyBand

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

/-- If twice the omitted entry fits under px, the two readings on
    either side of v force Jx ≤ v whenever 2J times the first coefficient
    fits under p. The coefficient itself need not be a count. -/
theorem bpy_small (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hJ : rc_count Q e o J) (jj : IntrinsicSum Q J J l)
    (lv : am_mul Q e o l a u) (up : Within Q e o u p)
    (hx : rc_count Q e o x) (hv : rc_count Q e o v) (hy : rc_count Q e o y)
    (eq : BEEq Q e o p a y v x s)
    (gap : ∀ m n, IntrinsicSum Q s s m → am_mul Q e o p x n → Within Q e o m n)
    (jx : am_mul Q e o J x z) : Within Q e o z v := by
  obtain ⟨n,r,t,px,av,yn,sr⟩ := eq
  have grp := an_group w
  obtain ⟨m,ss⟩ := grp.reversible.toProbeSum.total s s
  have nt : Within Q e o n t := ⟨y,hy,an_swap w yn⟩
  have lower := be_skip w ss (an_swap w sr) (within_trans w (gap m n ss px) nt)
  obtain ⟨b,js,_⟩ := am_total w (cd_axis w hJ) s
  obtain ⟨c,jr,_⟩ := am_total w (cd_axis w hJ) r
  obtain ⟨d,jt,_⟩ := am_total w (cd_axis w hJ) t
  obtain ⟨g,lr,_⟩ := am_total w (ad_axis w lv) r
  have dg := bds_harmonic_add w (be_mono w hJ lower js jr) (bo_inside w)
    (ag_distrib w sr js jr jt) (ad_right w grp jj jr jr lr)
  have hz := count_mul w hJ hx jx
  obtain ⟨i,_,pz⟩ := cd_mul w hp hz
  obtain ⟨j,_,pv⟩ := cd_mul w hp hv
  obtain ⟨k,_,pj⟩ := cd_mul w hp hJ
  have jn := bhc_assoc w (aq_comm w pj (cd_axis w hJ)) px (am_compose w pj jx pz)
  have gj := be_mono w hv up (aq_comm w (am_compose w lv av lr) (cd_axis w hv))
    (aq_comm w pv (cd_axis w hv))
  exact be_order w hp np hz hv pz pv
    (within_trans w (be_mono w hJ nt jn jt) (within_trans w dg gj))

#print axioms bpy_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
