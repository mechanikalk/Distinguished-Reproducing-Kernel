import BYfHigh
import BKTransfer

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

variable {E₀ : Prop}

/-- Remove the same term on the left of a signed comparison. -/
theorem byf_peel (w : rw_marked Q e o f M D P)
    (ax : IntrinsicSum Q a x u) (ay : IntrinsicSum Q a y v)
    (uv : Within Q e o u v) : Within Q e o x y := by
  obtain ⟨d,hd,ud⟩ := uv
  obtain ⟨b,xd⟩ := (an_group w).reversible.toProbeSum.total x d
  exact ⟨d,hd,(ag_rows w am_refl am_refl ((an_group w).cancel (az_rotate w ax xd ud) ay am_refl)).mp xd⟩

/-- When m(2a) ≤ n, both endpoints of the stride are at least a.
    A single lower bound h at these endpoints gives m h at the stride. -/
theorem byf_lower (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (aa : IntrinsicSum Q a a d)
    (hh : rc_count Q e o h) (hn : rc_count Q e o n)
    (low : ∀ i u y, rc_count Q e o i → Within Q e o a i → BOTotal Q e o F i u →
      am_mul Q e o z u y → E₀ ∨ Within Q e o h y)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (md : am_mul Q e o m d b) (bn : Within Q e o b n)
    (read : BKAt Q e o F n m v) (zv : am_mul Q e o z v y)
    (mh : am_mul Q e o m h x) : E₀ ∨ Within Q e o x y := by
  obtain ⟨i,q,r,s,t,A,B,u,l,_,hi,iq,div,de,hs,st,old,cur,_,_,_,su,tl,ul⟩ :=
    bk_interpolate w data hm nm hn read
  have dq := byf_floor w hm (count_add w ha ha aa) md bn div
  have aq := within_trans w ⟨a,ha,aa⟩ dq
  have ai : Within Q e o a i := by
    rcases iq with ⟨_,qo⟩|ie
    · obtain ⟨v,hv,av⟩ := aq
      exact (na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hv)
        ((ag_rows w am_refl am_refl qo).mp av)).1).elim
    obtain ⟨p,ae⟩ := (an_group w).reversible.toProbeSum.total a e
    exact byf_peel w (an_swap w ae) (an_swap w ie)
      (within_trans w (bds_harmonic_add w (bo_inside w) (be_pos w ha na) ae aa) dq)
  have ht := rc_succ div.2.1 de
  obtain ⟨g,zA,_⟩ := am_total w (ad_axis w zv) A
  obtain ⟨k,zB,_⟩ := am_total w (ad_axis w zv) B
  rcases low i A g hi ai old zA with done|hg
  · exact .inl done
  rcases low q B k div.1 aq cur zB with done|hk
  · exact .inl done
  obtain ⟨p,_,sh⟩ := cd_mul w hs hh
  obtain ⟨j,_,th⟩ := cd_mul w ht hh
  obtain ⟨E,zu,_⟩ := am_total w (ad_axis w zv) u
  obtain ⟨J,zl,_⟩ := am_total w (ad_axis w zv) l
  exact .inr (bds_harmonic_add w (be_mono w hs hg sh (packet_commute w zA su zu))
    (be_mono w ht hk th (packet_commute w zB tl zl))
    (ad_right w (an_group w) st sh th mh) (ag_distrib w ul zu zl zv))

#print axioms byf_peel
#print axioms byf_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
