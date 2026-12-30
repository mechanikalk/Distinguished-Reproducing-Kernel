import BYqBlocks
import BYqTail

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

/-- Put every source on the same cutoff. If 4l ≤ s², the scan for
    every m ≤ s r contributes at least r by the time we reach (s r)². -/
theorem byq_extend (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e b) (four : am_mul Q e o b b c)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (cl : am_mul Q e o c l d) (hs : rc_count Q e o s)
    (ss : am_mul Q e o s s g) (dg : Within Q e o d g)
    (hr : rc_count Q e o r) (sr : am_mul Q e o s r u)
    (rr : am_mul Q e o r r v) (uu : am_mul Q e o u u n)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mu : Within Q e o m u)
    (supply : ∀ z a t, rc_count Q e o z → ¬ SameRow Q z o →
      am_mul Q e o m m a → am_mul Q e o a z t → BYqMass Q e o F q l m t) :
    ∃ H y, BYqPart Q e o F (BYqImage Q e o q m) H ∧ BOScan Q e o H o n y ∧
      Within Q e o r y := by
  have hb := rc_succ (count_one w) two
  have hc := count_mul w hb hb four
  have nb := ri_two_live w two
  have nd := aq_live w cl (aq_live w four nb nb) nl
  have hd := count_mul w hc hl cl
  have hu := count_mul w hs hr sr
  have hn := count_mul w hu hu uu
  have hv := count_mul w hr hr rr
  obtain ⟨a,ha,mm⟩ := cd_mul w hm hm
  obtain ⟨i,z,t,j,hi,ni,ii,az,tn,ct,nj⟩ := byq_tail_scale w two four ha
    (aq_live w mm nm nm) hn (bmo_mul w hm hu mu mu mm uu)
  have hz := count_mul w hi hi ii
  obtain ⟨H,x,k,f₁,part,read,xx,lk,tf⟩ := supply z a t hz (aq_live w ii ni ni) mm az
  have hx := byq_count w part read
  have hk := count_mul w hx hx xx
  obtain ⟨y,dst⟩ := bo_exists w part.1 (rc_null am_refl) hn
  have xy := (bsz_flat_mono w part.1 (fun i z hi ni iz =>
    (part.2 i z hi ni iz).elim (fun zo => rc_null zo) (fun hit => hit.2.1))
    (count_mul w ha hz az) hn tn read dst).2
  obtain ⟨α,_,dv⟩ := cd_mul w hd hv
  obtain ⟨β,_,cf⟩ := cd_mul w hc (count_mul w hl hk lk)
  have gv := aq_quad w sr sr ss rr uu
  have an' := be_mono w hv dg (aq_comm w dv (cd_axis w hv)) (aq_comm w gv (cd_axis w hv))
  have jβ := be_mono w hc tf ct cf
  have vk := be_order w hd nd hv hk dv (am_compose w cl lk cf)
    (within_trans w an' (within_trans w nj jβ))
  exact ⟨H,y,part,dst,within_trans w (bmo_order w hr hx (count_one w) two
    (rpow_succ (rpow_one w (cd_axis w hr)) two rr)
    (rpow_succ (rpow_one w (cd_axis w hx)) two xx) vk) xy⟩

#print axioms byq_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
