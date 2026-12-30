import BMcReady
import BMcPeaks
import BMcChoose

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

/-- Fix the exclusions before comparing the depths. The same depth
    then works for every divisor of b, including the uncut reading. -/
def BMcJoint (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (b k : X) : Prop :=
  BMcPeaks Q e o G k ∧ ∀ d, rc_count Q e o d → ¬ SameRow Q d o → CountDvd Q e o d b →
    BMcPeaks Q e o (BSpRough Q e o d G) k

theorem bmc_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (other : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (diff : ¬ SameRow Q i j) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (hk : rc_count Q e o k) : BMcJoint Q e o G b k ∨ BMcJoint Q e o H b k := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨x,hx,nx,left⟩ := bmc_ready w hA hB mask nh path
  obtain ⟨y,hy,ny,right⟩ := bmc_ready w hA hB mask nh other
  obtain ⟨r,hr,xy⟩ := cd_mul w hx hy
  obtain ⟨s,hs,br⟩ := cd_mul w hb hr
  have ns := aq_live w br nb (aq_live w xy nx ny)
  have rs : CountDvd Q e o r s := ⟨b,hb,aq_comm w br (cd_axis w hr)⟩
  have bs : CountDvd Q e o b s := ⟨r,hr,br⟩
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  obtain ⟨q,hq,four⟩ := cd_mul w hp hp
  obtain ⟨l,ke⟩ := plus k e
  obtain ⟨d,hd,ql⟩ := cd_mul w hq (rc_succ hk ke)
  obtain ⟨u,su⟩ := plus s e
  have hu := rc_succ hs su
  have nu := roc_live w hs su
  obtain ⟨v,uu⟩ := plus u u
  have hv := count_add w hu hu uu
  have nv := aq_live w ((ri_double w two).mpr uu) (ri_two_live w two) nu
  obtain ⟨g,hg,qv⟩ := cd_mul w hq hv
  obtain ⟨z,hz,qg⟩ := cd_mul w hq hg
  obtain ⟨a,ha,zd⟩ := cd_mul w hz hd
  obtain ⟨c,hc,aa⟩ := cd_mul w ha ha
  obtain ⟨t,m,i₀,ht,nt,hm,nm,scan,cm,it,clean,either⟩ :=
    bmc_choose w src (bu_start am_refl am_refl) path other diff hs ns hc
  obtain ⟨w₀,hw,tu⟩ := cd_mul w ht hu
  have nw := aq_live w tu nt nu
  have use : ∀ F, BOData Q e o F → BMcAt Q e o F s t m → BMcJoint Q e o F b k := by
    intro F data at'
    have applyTo : ∀ I, BOData Q e o I →
        (∀ n a, BSpAvoid Q e o s n → F n a → I n a) → BMcPeaks Q e o I k := by
      intro I out retain
      exact bmc_peaks w out hw nw hv nv hk ke two four ql qv qg zd
        (bmc_cover w data out retain hs ns ht nt hm nm ha aa cm it at' su uu tu)
    refine ⟨applyTo F data (fun _ _ _ hit => hit),?_⟩
    intro D₀ hD nD db
    refine applyTo _ (bsp_rough_data w data hD nD) ?_
    intro n a avoid hit
    exact .inr ⟨fun p hp pn pd => avoid p hp pn (cd_trans w pd (cd_trans w db bs)),hit⟩
  rcases either with first|last
  · exact .inl (use G (bo_layer w src path).2
      (left s hs ns (cd_trans w ⟨y,hy,xy⟩ rs) t m ht nt clean first scan))
  exact .inr (use H (bo_layer w src other).2
    (right s hs ns (cd_trans w ⟨x,hx,aq_comm w xy (cd_axis w hy)⟩ rs)
      t m ht nt clean last scan))

#print axioms BMcJoint
#print axioms bmc_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
