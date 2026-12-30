import BYwCharge1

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

/-- A single column charges c for p and l for p², with jc = kl.
    Through n sources, s n = r² and r = d², the combined charge z
    satisfies j³ z ≤ (k+1)l n + j²(k+d)l. Both counts use the same
    progression, including when a square and its base both hit. -/
theorem byw_charge (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (hn : rc_count Q e o n)
    (hr : rc_count Q e o r) (hd : rc_count Q e o d)
    (hk : rc_count Q e o k) (hl : rc_count Q e o l) (hp : rc_count Q e o p)
    (sn : am_mul Q e o s n t) (rr : am_mul Q e o r r t)
    (dd : am_mul Q e o d d r) (pp : am_mul Q e o p p q)
    (root : BWnRoot Q e o p j) (jj : am_mul Q e o j j m) (mj : am_mul Q e o m j u)
    (jc : am_mul Q e o j c g) (kl : am_mul Q e o k l g)
    (first : BOScan Q e o (BFsKeep Q o (BYwMark Q e o s p) (BAOnes Q e)) o n h)
    (second : BOScan Q e o (BFsKeep Q o (BYwMark Q e o s q) (BAOnes Q e)) o n i)
    (ch : am_mul Q e o c h v) (li : am_mul Q e o l i η) (sum : IntrinsicSum Q v η z)
    (ke : IntrinsicSum Q k e α) (al : am_mul Q e o α l β) (bn : am_mul Q e o β n a)
    (kd : IntrinsicSum Q k d γ) (gl : am_mul Q e o γ l b)
    (mb : am_mul Q e o m b δ) (out : IntrinsicSum Q a δ y)
    (uz : am_mul Q e o u z x) : Within Q e o x y := by
  have hj := root.1
  have hm := count_mul w hj hj jj
  have hu := count_mul w hm hj mj
  have hq := count_mul w hp hp pp
  have hg := count_mul w hk hl kl
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨_,jj',v',hv',gap⟩ := root.2.1
  have mp : Within Q e o m p :=
    ⟨v',hv',(ag_rows w (am_congr w jj jj' am_refl am_refl) am_refl am_refl).mpr gap⟩
  have jp := within_trans w (count_square_bound w hj jj) mp
  have uq := bmo_mul w hm hp mp jp mj pp
  obtain ⟨ζ,hζ,md⟩ := cd_mul w hm hd
  obtain ⟨μ,nm⟩ := plus n m
  obtain ⟨ν,nζ⟩ := plus n ζ
  obtain ⟨ξ,mh,_⟩ := am_total w (cd_axis w hm) h
  obtain ⟨ρ,ui,_⟩ := am_total w (cd_axis w hu) i
  have left := byw_charge_one w hs ns hn hp hm hm sn first mp (fun _ => bo_inside w) mh nm
  have right := byw_charge_one w hs ns hn hq hu hζ sn second uq
    (byw_charge_root w hr hd hp rr dd pp hj jj mj md mp) ui nζ
  obtain ⟨_,uv,_⟩ := am_total w (cd_axis w hu) v
  obtain ⟨_,uη,_⟩ := am_total w (cd_axis w hu) η
  obtain ⟨_,_,gn⟩ := cd_mul w hg hn
  obtain ⟨_,_,ln⟩ := cd_mul w hl hn
  obtain ⟨_,_,gm⟩ := cd_mul w hg hm
  obtain ⟨_,_,dl⟩ := cd_mul w hd hl
  obtain ⟨_,_,lζ⟩ := cd_mul w hl hζ
  obtain ⟨_,_,gμ⟩ := cd_mul w hg (count_add w hn hm nm)
  obtain ⟨_,_,lν⟩ := cd_mul w hl (count_add w hn hζ nζ)
  have ax := ad_right w grp (ad_right w grp ke kl am_one_left al) gn ln bn
  have by' := ag_distrib w (ad_right w grp kd kl dl gl)
    (aq_comm w gm (cd_axis w hm)) (packet_commute w (aq_comm w dl (cd_axis w hl)) md lζ) mb
  have total := bp_grid w ax by' out (ag_distrib w nm gn gm gμ) (ag_distrib w nζ ln lζ lν)
  exact bds_harmonic_add w
    (be_mono w hg left (aq_quad w (aq_comm w mj (cd_axis w hj)) ch jc mh uv) gμ)
    (be_mono w hl right (packet_commute w ui li uη) lν)
    (ag_distrib w sum uv uη uz) total

#print axioms byw_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
