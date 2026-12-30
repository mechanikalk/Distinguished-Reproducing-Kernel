import BWyError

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

/-- Beyond the first power the omitted column can grow by at most
    the depth. The new divisor grows by p, which covers q times that
    depth. Use the same clearing at the two adjacent powers. -/
theorem bwy_decay_power (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hl : rc_count Q e o l) (hq : rc_count Q e o q)
    (qi : am_mul Q e o q i k) (hp : CountPrime Q e o p) (kp : Within Q e o k p)
    (pa : rpow_at Q e o p α a) (nα : ¬ SameRow Q α o)
    (aj : IntrinsicSum Q α e j) (pd : am_mul Q e o p a d)
    (je : IntrinsicSum Q j e β) (dm : am_mul Q e o p d m) (ml : CountDvd Q e o m l)
    (keep : BSpAvoid Q e o t d)
    (prev : BWyError Q e o G r t l a u) (read : BWyError Q e o G r t l d v)
    (qv : am_mul Q e o q v c) : Within Q e o c u := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have pos := (bwy_error w hA hB mask path hr cut ht nt hl).2
  have ha := bmo_count w hp.1 pa
  have hd := count_mul w hp.1 ha pd
  have na := bmo_live w hp.2.1 pa
  have nd := aq_live w pd hp.2.1 na
  have hm := count_mul w hp.1 hd dm
  have hu := pos a u ha na prev
  have hv := pos d v hd nd read
  have dl := cd_trans w (show CountDvd Q e o d m from
    ⟨p,hp.1,aq_comm w dm (cd_axis w hd)⟩) ml
  have ok := (bsp_avoid_mul w hp ha pd (keep p hp ⟨a,ha,pd⟩)).mp keep
  have pow := rpow_succ pa aj pd
  obtain ⟨b,rb,hb⟩ := bmo_pow w hr.1 (rpow_count pow)
  obtain ⟨g,hg,rg⟩ := cd_mul w hr.1 hb
  have nb := bmo_live w hr.2.1 rb
  obtain ⟨y,by'⟩ := data.1 b hb nb
  obtain ⟨x,gx⟩ := data.1 g hg (aq_live w rg hr.2.1 nb)
  obtain ⟨_,_,_,t₁,iy,xt⟩ := bpy_column w hA hB mask hr cut path rb rg by' gx
  obtain ⟨s,ly,du⟩ := bwy_error_read w hA hB mask path hr cut ht nt hl hp pa
    nα aj pd rb by' ok dl prev
  obtain ⟨z,lx,mv⟩ := bwy_error_read w hA hB mask path hr cut ht nt hl hp pow
    (roc_live w (rpow_count pa) aj) je dm (rpow_succ rb je rg) gx keep ml read
  have hs := count_mul w hd hu du
  obtain ⟨δ,hδ,is'⟩ := cd_mul w hi hs
  obtain ⟨η,_,qz⟩ := cd_mul w hq (count_mul w hm hv mv)
  obtain ⟨θ,_,qs⟩ := cd_mul w hq hδ
  obtain ⟨ξ,_,ps⟩ := cd_mul w hp.1 hs
  have le := be_mono w hl xt lx (packet_commute w iy ly is')
  have gap := be_mono w hs kp
    (aq_comm w (am_compose w qi is' qs) (cd_axis w hs)) (aq_comm w ps (cd_axis w hs))
  exact be_order w hm (aq_live w dm hp.2.1 nd) (count_mul w hq hv qv) hu
    (packet_commute w qv mv qz) (am_compose w dm du ps)
    (within_trans w (be_mono w hq le qz qs) gap)

#print axioms bwy_decay_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
