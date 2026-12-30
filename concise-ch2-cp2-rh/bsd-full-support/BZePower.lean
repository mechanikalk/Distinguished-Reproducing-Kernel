import BZeAll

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}


/-- A bound on every entry of the original row. -/
def BZePower (Q : X → X → Prop) (e o j s k : X) (G : X → X → Prop) : Prop :=
  ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → G n x → BZcSize Q e o j s k n x

/-- Subtract adjacent first sums using the larger of their two radii.
    The preceding prefix may be empty. -/
theorem bze_entry (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (ee : IntrinsicSum Q e e v) (vr : rpow_at Q e o v j r)
    (hc : rc_count Q e o c) (rc : am_mul Q e o r c d)
    (band : BZcBand Q e o j s c F) (hn : rc_count Q e o n)
    (nn : ¬ SameRow Q n o) (hit : F n x) : BZcSize Q e o j s d n x := by
  obtain ⟨i,hi,step⟩ := (rc_cases hn).resolve_left nn
  obtain ⟨y,left⟩ := bo_exists w data (rc_null am_refl) hi
  obtain ⟨z,yx⟩ := (an_group w).reversible.toProbeSum.total y x
  have right := bo_next hi left step (.inl ⟨cd_zero w hn am_refl,x,hit,yx⟩)
  have prev : BZcSize Q e o j s c i y := by
    rcases hs_row_cases w i o with io|ni
    · exact bzc_empty w hs sj hc hi io left
    exact band i y hi ni left
  have moved : BZcSize Q e o j s c n y := by
    obtain ⟨a,b,u,h,ha,box,ab,iu,cu,bh⟩ := prev
    obtain ⟨l,nl,hl⟩ := bmo_pow w hn hs
    obtain ⟨m,_,cl⟩ := cd_mul w hc hl
    exact ⟨a,b,l,m,ha,box,ab,nl,cl,
      within_trans w bh (be_mono w hc (bmo_mono w hi hn ⟨e,count_one w,step⟩ iu nl) cu cl)⟩
  have hv := rc_succ (count_one w) ee
  obtain ⟨a,t,_,ya,za,va,g,b,u,h,hg,tg,gb,nu,du,bh⟩ :=
    bzc_pair w (bzc_room w hv vr hc rc hn moved)
      (bzc_room w hv vr hc rc hn (band n z hn nn right))
  exact ⟨g,b,u,h,hg,be_extent w (bk_upper w tg)
    (bq_box_diff w za ya (an_swap w yx) ((ri_double w ee).mp va)),gb,nu,du,bh⟩

/-- On setting the support multiplier equal to the observed index,
    squaring the bound absorbs the support cost in just one power of n. -/
theorem bze_power (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (ee : IntrinsicSum Q e e v) (hb : rc_count Q e o b)
    (cost : BZeCost Q e o j s v b e G) :
    ∃ i l k, rc_count Q e o l ∧ IntrinsicSum Q j j i ∧ IntrinsicSum Q l e i ∧
      rc_count Q e o k ∧ BZePower Q e o i l k G := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,ss⟩ := add s s
  obtain ⟨l,ml⟩ := add m e
  obtain ⟨i,jj⟩ := add j j
  have js := an_swap w ((rc_add_step w sj ss).mpr ml)
  obtain ⟨r,vr,hr⟩ := bmo_pow w (rc_succ (count_one w) ee) (rc_succ hs sj)
  obtain ⟨u,hu,rr⟩ := cd_mul w hr hr
  obtain ⟨k,hk,ub⟩ := cd_mul w hu hb
  refine ⟨i,l,k,rc_succ (count_add w hs hs ss) ml,jj,(rc_add_step w sj js).mp jj,hk,?_⟩
  intro n x hn nn hit
  obtain ⟨c,z,h,hc,cz,bn,zh,band⟩ := cost n hn nn (bsp_avoid_unit w n)
  obtain ⟨d,_,rc⟩ := cd_mul w hr hc
  obtain ⟨a,y,t,g,ha,box,ay,nt,dt,yg⟩ := bze_entry w (bfs_keep w data (bfs_inside w hn))
    hs sj ee vr hc rc band hn nn (.inl ⟨fun _ _ div => div,hit⟩)
  have ht := bmo_count w hn nt
  have cc := (rpow_step w (rpow_one w (cd_axis w hc)) ee).mp cz
  obtain ⟨x₁,h₁,uz⟩ := cd_mul w hu (bmo_count w hc cz)
  obtain ⟨x₂,_,kn⟩ := cd_mul w hk hn
  have le := be_mono w hu zh uz (bhc_assoc w ub bn kn)
  obtain ⟨x₃,h₃,tt⟩ := cd_mul w ht ht
  obtain ⟨x₄,_,ntt⟩ := cd_mul w hn h₃
  obtain ⟨x₅,_,yy⟩ := cd_mul w (bmo_count w ha ay) (bmo_count w ha ay)
  obtain ⟨x₆,_,gg⟩ := cd_mul w h₁ h₃
  obtain ⟨x₇,_,final⟩ := cd_mul w (count_mul w hk hn kn) h₃
  have dd := rr_square_product w rr cc rc uz
  exact ⟨a,x₅,x₄,x₇,ha,box,rpow_add w ay ay jj yy,rpow_succ (rpow_add w nt nt ss tt) ml ntt,
    bhc_assoc w kn ntt final,within_trans w
      (be_both w (bmo_count w ha ay) (count_mul w (count_mul w hr hc rc) ht dt) yg yy
        (rr_square_product w dd tt dt gg))
      (bmo_mul w h₁ h₃ le (bo_inside w) gg final)⟩

#print axioms BZePower
#print axioms bze_entry
#print axioms bze_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
