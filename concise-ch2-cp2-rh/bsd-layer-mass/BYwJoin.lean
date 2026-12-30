import BYwPrice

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

/-- A scan containing only actual magnitudes with source m.
    The bound is multiplied by the same c at all cutoffs. -/
def BYwGain (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (q c m n a : X) : Prop :=
  ∃ H v t, BYqPart Q e o G (BYqImage Q e o q m) H ∧
    BOScan Q e o H o n v ∧ am_mul Q e o c v t ∧ Within Q e o a t

theorem byw_more (w : rw_marked Q e o f M D P) (hc : rc_count Q e o c)
    (hn : rc_count Q e o n) (hN : rc_count Q e o N) (le : Within Q e o n N)
    (ba : Within Q e o b a) (gain : BYwGain Q e o G q c m n a) :
    BYwGain Q e o G q c m N b := by
  obtain ⟨H,v,t,part,read,cv,at'⟩ := gain
  obtain ⟨u,dst⟩ := bo_exists w part.1 (rc_null am_refl) hN
  obtain ⟨z,_,cu⟩ := cd_mul w hc (byq_count w part dst)
  have vu := (bsz_flat_mono w part.1 (fun i a hi ni ia =>
    (part.2 i a hi ni ia).elim (fun ao => rc_null ao) (fun hit => hit.2.1))
    hn hN le read dst).2
  exact ⟨H,u,z,part,dst,cu,within_trans w ba (within_trans w at' (be_mono w hc vu cv cu))⟩

/-- Read the two disjoint strides p and p² at the very same endpoint.
    Their guaranteed sum has multiplier r |G(p)| + |G(p²)|. -/
theorem byw_join (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (hq : rc_count Q e o q) (hc : rc_count Q e o c) (hm : rc_count Q e o m)
    (hp : CountPrime Q e o p) (pq : ¬ CountDvd Q e o p q)
    (pm : ¬ CountDvd Q e o p m) (pa : am_mul Q e o p m a)
    (pp : am_mul Q e o p p d) (hn : rc_count Q e o n)
    (pn : am_mul Q e o p n t) (dn : am_mul Q e o d n N)
    (px : BSmSize Q e o G p x) (dy : BSmSize Q e o G d y)
    (rx : am_mul Q e o r x u) (uy : IntrinsicSum Q u y v)
    (re : am_mul Q e o r η θ) (ve : am_mul Q e o v η z)
    (first : BYwGain Q e o G q c m t θ) (second : BYwGain Q e o G q c m n η) :
    BYwGain Q e o G q c a N z := by
  have col := rpow_one w (cd_axis w hp.1)
  obtain ⟨b,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨H,U,W₁,ph,hu,cu,tw⟩ := first
  obtain ⟨I,V,W₂,pi',iv,cv,ew⟩ := second
  obtain ⟨R,α,left,lr,xu⟩ := byq_stride w data fac hq hm hp pq pm col (am_one_live w) pp pa
    col (.inr pp) px ph (count_mul w hp.1 hn pn) (bhc_assoc w pp pn dn) hu
  obtain ⟨S,β,right,rs,yv⟩ := byq_stride w data fac hq hm hp pq pm col (am_one_live w) pp pa
    (rpow_succ col two pp) (.inl am_refl) dy pi' hn dn iv
  have joint : BYqPart Q e o G (BYqImage Q e o q a) (BWySum Q R S) := by
    refine byq_add w left right ?_ (fun _ hit => hit.elim (fun l => l.1) (fun r => r.1))
    rintro _ ⟨_,_,_,miss,ci⟩ ⟨_,_,hj,_,gj⟩
    exact byq_separate w hp hp.1 hp.2.1 pp ci miss hj gj
  obtain ⟨s,scan⟩ := bo_exists w joint.1 (rc_null am_refl)
    (count_mul w (count_mul w hp.1 hp.1 pp) hn dn)
  obtain ⟨g,_,cs⟩ := cd_mul w hc (byq_count w joint scan)
  obtain ⟨l,_,cl⟩ := cd_mul w hc (byq_count w left lr)
  obtain ⟨k,_,ck⟩ := cd_mul w hc (byq_count w right rs)
  obtain ⟨i,xi,_⟩ := am_total w (cd_axis w px.1) θ
  obtain ⟨j,yj,_⟩ := am_total w (cd_axis w dy.1) η
  have add := bwy_scan w left.1 right.1 lr rs scan
  have ui := am_compose w (aq_comm w rx (cd_axis w px.1)) re xi
  exact ⟨_,s,g,joint,scan,cs,bds_harmonic_add w
    (be_mono w px.1 tw xi (packet_commute w cu xu cl))
    (be_mono w dy.1 ew yj (packet_commute w cv yv ck))
    (ad_right w (an_group w) uy ui yj ve) (ag_distrib w add cl ck cs)⟩

#print axioms BYwGain
#print axioms byw_more
#print axioms byw_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
