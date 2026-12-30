import BLjBasic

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The retained and omitted columns use the same depth. Only the
    entry immediately after the tested pair needs to be inspected. -/
theorem blj_small_step (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p g) (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hJ : rc_count Q e o J) (ij : Within Q e o i J)
    (jj : IntrinsicSum Q J J l)
    (lg : am_mul Q e o l g u) (up : Within Q e o u p)
    (ii : am_mul Q e o J J q)
    (gap : ∃ t, rc_count Q e o t ∧ IntrinsicSum Q q q t ∧ Within Q e o t p)
    (pa : rpow_at Q e o p k a) (kj : IntrinsicSum Q k e j)
    (am : am_mul Q e o p a m) (ax : G a x) (mv : G m v)
    (hx : rc_count Q e o x) (hv : rc_count Q e o v)
    (prior : ∃ b z, rpow_at Q e o r k b ∧ G b z ∧ Within Q e o z x)
    (pos : ∀ t c y, IntrinsicSum Q j e t → rpow_at Q e o p t c → G c y → rc_count Q e o y) :
    (∃ n z, rpow_at Q e o r j n ∧ G n z ∧ Within Q e o z v) ∧
    ∀ s, am_mul Q e o J x s → Within Q e o s v := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨b,z,rb,bz,zx⟩ := prior
  obtain ⟨d,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨E,_,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨t,ht,qq,tp⟩ := gap
  have pm := rpow_succ pa kj am
  obtain ⟨c,_,da⟩ := cd_mul w (count_mul w hp.1 hp.1 pp) (bmo_count w hp.1 pa)
  obtain ⟨N,_,Eb⟩ := cd_mul w (count_mul w hr.1 hr.1 rr) (bmo_count w hr.1 rb)
  obtain ⟨n,_,bn⟩ := cd_mul w hr.1 (bmo_count w hr.1 rb)
  obtain ⟨w',jw⟩ := (an_group w).reversible.toProbeSum.total j e
  have rn := rpow_succ rb kj bn
  have pc := rpow_succ pm jw (bhc_assoc w pp am da)
  have rN := rpow_succ rn jw (bhc_assoc w rr bn Eb)
  obtain ⟨y,cy⟩ := data.1 c (bmo_count w hp.1 pc) (bmo_live w hp.2.1 pc)
  obtain ⟨s,Ns⟩ := data.1 N (bmo_count w hr.1 rN) (bmo_live w hr.2.1 rN)
  obtain ⟨v',nv⟩ := data.1 n (bmo_count w hr.1 rn) (bmo_live w hr.2.1 rn)
  obtain ⟨hz,hv',_,a₁,iz,va⟩ := bpy_column w hA hB mask hr cut path rb bn bz nv
  obtain ⟨_,_,_,b₁,iv,sb⟩ := bpy_column w hA hB mask hr cut path rn
    (bhc_assoc w rr bn Eb) nv Ns
  obtain ⟨c₁,hc,jx⟩ := cd_mul w hJ hx
  obtain ⟨d₁,_,jc⟩ := cd_mul w hJ hc
  have mono : ∀ {a b c d}, rc_count Q e o a → Within Q e o a b →
      am_mul Q e o i a c → am_mul Q e o J b d → Within Q e o c d := by
    intro a b c d ha ab ia jb
    obtain ⟨u,_,ja⟩ := cd_mul w hJ ha
    exact within_trans w (be_mono w ha ij (aq_comm w ia (cd_axis w ha))
      (aq_comm w ja (cd_axis w ha))) (be_mono w hJ ab ja jb)
  have vc := within_trans w va (mono hz zx iz jx)
  have sd := within_trans w sb (mono hv' vc iv jc)
  have eq := bpy_full w hA hB mask hp keep fp hr cut pp rr path pa rb da Eb am ax mv cy Ns
  have cv : Within Q e o c₁ v := by
    refine bpy_small w hp.1 hp.2.1 hJ jj lg up hx hv (pos _ _ _ jw pc cy) eq ?_ jx
    intro U V ss px
    obtain ⟨z',_,tx⟩ := cd_mul w ht hx
    have qx := am_compose w ii jx jc
    exact within_trans w (bds_harmonic_add w sd sd ss (ad_right w (an_group w) qq qx qx tx))
      (be_mono w hx tp (aq_comm w tx (cd_axis w hx)) (aq_comm w px (cd_axis w hx)))
  refine ⟨⟨n,v',rn,nv,within_trans w vc cv⟩,?_⟩
  intro s js
  exact within_trans w ⟨o,rc_null am_refl,
    (rc_add_zero w am_refl).mpr (am_congr w js jx am_refl am_refl)⟩ cv

#print axioms blj_small_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
