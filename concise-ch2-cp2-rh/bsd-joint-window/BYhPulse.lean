import BYhSign
import BMdDouble
import BYfSquare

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

/-- At arbitrarily large a the comparison is persistent from a onwards.
    With σ = 16 the bound on the scaled total is 2σ(2a)². -/
def BYhPulse (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (z σ : X) (E₀ : Prop) : Prop :=
  ∀ b, rc_count Q e o b →
    ∃ a d p h v, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o b a ∧
      IntrinsicSum Q a a d ∧ am_mul Q e o d d p ∧ am_mul Q e o σ p h ∧ IntrinsicSum Q h h v ∧
      ∀ i u y, rc_count Q e o i → Within Q e o a i → BOTotal Q e o F i u →
        am_mul Q e o z u y → E₀ ∨ Within Q e o v y

/-- A single orientation and multiplier work at every magnitude peak.
    The active comparison can change at every later endpoint. -/
theorem byh_pulse (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hb : rc_count Q e o b)
    (two : IntrinsicSum Q e e δ) (four : am_mul Q e o δ δ φ)
    (sq : am_mul Q e o φ φ σ) :
    ∃ Z, Whole Q e o Z ∧ BYhPulse Q e o G Z σ (BYhHit Q e o G m b) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  obtain ⟨j,z,hj,_,_,sign,dom⟩ := byh_sign w hA hB mask nh path hm nm hb
  have hz : Whole Q e o z := by
    rcases sign with eq|neg
    · exact .inl (count_move w hm (am_rev eq))
    exact .inr ⟨m,hm,an_swap w neg⟩
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  have hf := count_mul w hd hd four
  have hs := count_mul w hf hf sq
  obtain ⟨s₀,hs₀,ns₀,family⟩ := bmd_family w hA hB mask nh (count_one w) (am_one_live w) hi
  obtain ⟨l₀,hl₀,fs⟩ := cd_mul w hf hs₀
  obtain ⟨k,hk,fl⟩ := cd_mul w hf hl₀
  have nf := aq_live w four nd nd
  have nk := aq_live w fl nf (aq_live w fs nf ns₀)
  have peaks : BMdPeaks Q e o G k := fun _ hd' =>
    bcl_witness w (bmag_size_data w data) (fun _ _ _ _ hit => hit.1) hs₀ ns₀
      (family i G path (bo_inside w)).1 two four fs fl hd'
  obtain ⟨g,hg,fk⟩ := cd_mul w hf hk
  have ng := aq_live w fk (aq_live w four nd nd) nk
  obtain ⟨τ,ht,sf⟩ := cd_mul w hs hf
  obtain ⟨ρ,tt⟩ := plus τ τ
  have hr := count_add w ht ht tt
  obtain ⟨l,hl,rg⟩ := cd_mul w hr hg
  obtain ⟨Z,lz,_⟩ := am_total w (cd_axis w hl) z
  refine ⟨Z,whole_mul w (.inl hl) hz lz,?_⟩
  intro q hq
  obtain ⟨r,hr',both⟩ := bb_middle_after w hq hj
  obtain ⟨n,u,v,hn,nn,rn,scan,ku,nv⟩ := peaks r hr'
  obtain ⟨a,na⟩ := plus n n
  have ha := count_add w hn hn na
  obtain ⟨M,mass⟩ := bo_exists w (bo_sum_data w (bmag_size_data w data)) (rc_null am_refl) ha
  obtain ⟨A',B',aa,gM,le⟩ := bmd_double w data hk two four fk hn scan ku nv na mass
  obtain ⟨d,ad⟩ := plus a a
  have hd' := count_add w ha ha ad
  obtain ⟨p,hp,dd⟩ := cd_mul w hd' hd'
  obtain ⟨h,_,sp⟩ := cd_mul w hs hp
  obtain ⟨V,hh⟩ := plus h h
  obtain ⟨qa,ja,_⟩ := both a (within_trans w rn ⟨n,hn,na⟩)
  refine ⟨a,d,p,h,V,ha,aq_live w ((ri_double w two).mpr na) nd nn,qa,ad,dd,sp,hh,?_⟩
  obtain ⟨P,_,fp⟩ := cd_mul w hf (count_mul w ha ha aa)
  have fa := am_move w fp am_refl am_refl (am_congr w
    (rr_square_product w four aa ((ri_double w two).mpr ad) fp) dd am_refl am_refl)
  have ta := am_compose w sf fa sp
  have rA := am_compose w ((ri_double w two).mpr tt) ta ((ri_double w two).mpr hh)
  intro x U Y hx ax read ZU
  obtain ⟨a',price⟩ := bo_exists w (bo_sum_data w (bmag_size_data w data)) (rc_null am_refl) hx
  obtain ⟨s,_,xx⟩ := cd_mul w hx hx
  obtain ⟨y,zy,_⟩ := am_total w (am_star_axis w (whole_real w hz)) U
  rcases dom x U a' s y hx (within_trans w ja ax) read price xx zy with done|lower
  · exact .inl done
  obtain ⟨W,gy,_⟩ := am_total w (cd_axis w hg) y
  have AW : Within Q e o A' W := by
    rcases lower with ay|sy
    · exact within_trans w le (be_mono w hg (within_trans w (byb_mono w data ha hx ax mass price) ay) gM gy)
    have hA' := count_mul w ha ha aa
    obtain ⟨k',_,gA⟩ := cd_mul w hg hA'
    exact within_trans w (be_mono w hA' (be_pos w hg ng) (am_one_right w (cd_axis w hA')) (aq_comm w gA (cd_axis w hA')))
      (be_mono w hg (within_trans w (be_both w ha hx ax aa xx) sy) gA gy)
  exact .inr (be_mono w hr AW rA (bhc_assoc w rg gy (bhc_assoc w lz zy ZU)))

#print axioms BYhPulse
#print axioms byh_pulse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
