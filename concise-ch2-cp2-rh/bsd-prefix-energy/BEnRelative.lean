import BEnRead
import BEnCancel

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
variable {E₀ : X → Prop}

/-- W and E are compared to n V and n V² on the same scan. -/
def BEnRelative (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ d, rc_count Q e o d ∧ ∀ n l v h g c z x y,
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o d n →
      rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l →
      BEnRead Q e o G n l v h g → am_mul Q e o n v c → am_mul Q e o c v z →
      am_mul Q e o k h x → am_mul Q e o k g y →
      Within Q e o x c ∧ Within Q e o y z

/-- Use the signed estimate at every earlier cutoff. The endpoint term
    and all the changes together cost at most twice c V. -/
theorem ben_relative (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (unit : G e e) (rel : BHsRelative Q e o G) : BEnRelative Q e o G := by
  intro k hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,kk⟩ := plus k k
  obtain ⟨b,mk⟩ := plus m k
  have hm := count_add w hk hk kk
  have hb := count_add w hm hk mk
  have nb : ¬ SameRow Q b o := fun bo => nk
    (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hk)
      ((ag_rows w am_refl am_refl bo).mp mk)).2
  obtain ⟨s,hs,bb⟩ := cd_mul w hb hb
  obtain ⟨d,hd,late⟩ := ben_uniform w data rel s hs (aq_live w bb nb nb)
  refine ⟨d,hd,?_⟩
  intro n l v h g c z x y hn nn dn hl nl cover read cv cz kh kg
  obtain ⟨hv,nv⟩ := ben_unit w data unit hn nn hl nl read.1
  obtain ⟨a,_,bv⟩ := cd_mul w hb hv
  obtain ⟨r,_,vv⟩ := cd_mul w hv hv
  have cap := late n l v c hn nn dn hl nl cover read.1 cv
  obtain ⟨p,t,g',h',u,q,z',y',j,x',d',i,hg,hh,_,ft,pv,eg,wh,st,up,prod,sum,sg,jy,ah,rn,add,sub⟩ :=
    ben_run w hb hv (count_mul w hn hv cv) bb bv vv (fun _ _ _ _ => ben_slice w) cap read.1
  have endBox := bq_box_mul w (cap n t u hn (bo_inside w) ft st) pv up cz
  obtain ⟨f₁,zz⟩ := plus z z
  have zm := (ag_rows w (am_congr w prod cz am_refl am_refl) am_refl am_refl).mp sum
  have paid := within_trans w jy (bds_harmonic_add w (bo_inside w) (bk_upper w endBox) zm zz)
  obtain ⟨small,square⟩ := ben_cancel w hk nk kk mk bb hv nv hn cv bv vv sg cz zz paid
    ah rn add sub hg hh
  obtain ⟨_,he,ge⟩ := ben_same w data read ⟨read.1,wh,eg⟩
  exact ⟨small x (am_move w kh am_refl he am_refl),square y (am_move w kg am_refl ge am_refl)⟩

#print axioms BEnRelative
#print axioms ben_relative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
