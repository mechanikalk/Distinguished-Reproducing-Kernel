import BYaDensity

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

/-- The unit survives in a full period. Hence t copies of the retained
    sum cover the full sum, with the same return l in both scans. -/
theorem bya_big_cover (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hl : rc_count Q e o l)
    (data : BOData Q e o F)
    (pos : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → F i y → rc_count Q e o y)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i y → am_mul Q e o i y l)
    (full : BOScan Q e o F o n y)
    (cut : BOScan Q e o (BSpRough Q e o t F) o n x)
    (tx : am_mul Q e o t x z) : Within Q e o y z := by
  have hy := (biv_seen w full (fun i a hi ni _ => pos i a hi ni)).1
  obtain ⟨m,period⟩ := bo_exists w (bsp_rough_data w (ba_ones w) ht nt) (rc_null am_refl) ht
  obtain ⟨hm,nm⟩ := bge_scan w ht nt period
  obtain ⟨a,_,my⟩ := cd_mul w hm hy
  have ya := be_mono w hy (be_pos w hm nm) (am_one_right w (cd_axis w hy))
    (aq_comm w my (cd_axis w hy))
  refine within_trans w ya (bya_density w (count_one w) (am_one_live w) ht nt hl data
    pos rule ?_ ?_ period my tx)
  · exact bsx_scan (F:=F) (G:=BSpRough Q e o e F)
      (fun i _ hit => .inr ⟨bsp_avoid_unit w i,hit⟩) full
  refine bsx_scan (F:=BSpRough Q e o t F) (G:=BSpRough Q e o t (BSpRough Q e o e F)) ?_ cut
  rintro i a (miss|⟨keep,hit⟩)
  · exact .inl miss
  exact .inr ⟨keep,.inr ⟨bsp_avoid_unit w i,hit⟩⟩

/-- For a fixed support the retained harmonic sum exceeds any
    prescribed number of copies of its common return. -/
theorem bya_big (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hk : rc_count Q e o k) :
    ∃ n l F x a, rc_count Q e o n ∧ rc_count Q e o l ∧ ¬ SameRow Q l o ∧
      BOData Q e o F ∧
      (∀ i y, rc_count Q e o i → ¬ SameRow Q i o → F i y → rc_count Q e o y) ∧
      (∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
        F i y → am_mul Q e o i y l) ∧
      BOScan Q e o (BSpRough Q e o t F) o n x ∧ rc_count Q e o x ∧ ¬ SameRow Q x o ∧
      am_mul Q e o k l a ∧ Within Q e o a x := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,kj⟩ := plus k e
  have hj := rc_succ hk kj
  obtain ⟨r,hr,tj⟩ := cd_mul w ht hj
  obtain ⟨s,rr⟩ := plus r r
  obtain ⟨n,hn,_,lower⟩ := bds_harmonic w (count_add w hr hr rr)
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hn
  let F := BNpPart Q e o (BAOnes Q e) l
  have data : BOData Q e o F := bnp_part w (ba_ones w) hl
  have pos : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → F i y → rc_count Q e o y :=
    fun _ _ _ _ => bnp_count w
  have rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i y → am_mul Q e o i y l :=
    fun i y hi ni lim hit => (bmag_ones w hl cover i y hi ni lim hit).2
  obtain ⟨y,full⟩ := bo_exists w data (rc_null am_refl) hn
  have hy := (biv_seen w full (fun i a hi ni _ => pos i a hi ni)).1
  obtain ⟨x,cut⟩ := bo_exists w (bsp_rough_data w data ht nt) (rc_null am_refl) hn
  have hx : rc_count Q e o x := by
    refine (biv_seen w cut ?_).1
    rintro i v hi ni _ (⟨_,vo⟩|⟨_,hit⟩)
    · exact rc_null vo
    exact pos i v hi ni hit
  obtain ⟨a,_,kl⟩ := cd_mul w hk hl
  obtain ⟨b,hb,jl⟩ := cd_mul w hj hl
  obtain ⟨c,hc,tb⟩ := cd_mul w ht hb
  obtain ⟨z,_,tx⟩ := cd_mul w ht hx
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨h,cc⟩ := plus c c
  obtain ⟨v,yy⟩ := plus y y
  have dc := (ri_double w two).mpr cc
  have sl := am_compose w ((ri_double w two).mpr rr) (am_compose w tj jl tb) dc
  have hv := lower F l y h data hl (bmag_ones w hl cover) full sl v yy
  have cy := be_order w (rc_succ (count_one w) two) (ri_two_live w two) hc hy
    dc ((ri_double w two).mpr yy) hv
  have yz := bya_big_cover w ht nt hl data pos rule full cut tx
  have bx := be_order w ht nt hb hx tb tx (within_trans w cy yz)
  refine ⟨n,l,F,x,a,hn,hl,nl,data,pos,rule,cut,hx,?_,kl,
    within_trans w ⟨l,hl,ad_right w (an_group w) kj kl am_one_left jl⟩ bx⟩
  intro xo
  obtain ⟨p,hp,bp⟩ := bx
  exact aq_live w jl (roc_live w hk kj) nl (ro_proper w (roc_nonnegative w hb)
    (roc_nonnegative w hp) ((ag_rows w am_refl am_refl xo).mp bp)).1

#print axioms bya_big_cover
#print axioms bya_big
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
