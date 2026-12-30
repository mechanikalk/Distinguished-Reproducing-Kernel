import BYpModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The product of the two lower bounds pays for the mixed term.
    Compare (a k)² with 4 p k² and then with (2 l u v)².
    All counts, including the scales, may vanish. -/
theorem byq_cross (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (hk : rc_count Q e o k) (hp : rc_count Q e o p)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (ha : rc_count Q e o a)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d A)
    (uu : am_mul Q e o u u r) (vv : am_mul Q e o v v s)
    (lu : am_mul Q e o l r j) (lv : am_mul Q e o l s h)
    (pk : am_mul Q e o p k g) (aa : am_mul Q e o a a i) (fp : am_mul Q e o A p t)
    (uv : am_mul Q e o u v B) (lw : am_mul Q e o l B E)
    (ww : IntrinsicSum Q E E N) (ak : am_mul Q e o a k J)
    (first : Within Q e o g j) (second : Within Q e o k h) (third : Within Q e o i t) :
    Within Q e o J N := by
  have hd := rc_succ (count_one w) two
  have hA := count_mul w hd hd four
  have hr := count_mul w hu hu uu
  have hs := count_mul w hv hv vv
  have hh := count_mul w hl hs lv
  have hE := count_mul w hl (count_mul w hu hv uv) lw
  have hN := count_add w hE hE ww
  have hJ := count_mul w ha hk ak
  obtain ⟨k₂,hk₂,kk⟩ := cd_mul w hk hk
  obtain ⟨l₂,_,ll⟩ := cd_mul w hl hl
  obtain ⟨R₀,_,rs⟩ := cd_mul w hr hs
  obtain ⟨S₀,hS,jh⟩ := cd_mul w (count_mul w hl hr lu) hh
  obtain ⟨N₂,_,fS⟩ := cd_mul w hA hS
  have BB := rr_square_product w uu vv uv rs
  have EE := rr_square_product w ll BB lw (aq_quad w lu lv ll rs jh)
  have NN := rr_square_product w four EE ((ri_double w two).mpr ww) fS
  obtain ⟨J₂,_,ik⟩ := cd_mul w (count_mul w ha ha aa) hk₂
  have JJ := rr_square_product w aa kk ak ik
  obtain ⟨T₀,_,tk⟩ := cd_mul w (count_mul w hA hp fp) hk₂
  have JT := be_mono w hk₂ third (aq_comm w ik (cd_axis w hk₂)) (aq_comm w tk (cd_axis w hk₂))
  have hg := count_mul w hp hk pk
  obtain ⟨G₀,_,gk⟩ := cd_mul w hg hk
  have GS := bmo_mul w hg hh first second gk jh
  have TN := be_mono w hA GS (bhc_assoc w fp (bhc_assoc w pk kk gk) tk) fS
  exact bmo_order w hJ hN (count_one w) two
    (rpow_succ (rpow_one w (cd_axis w hJ)) two JJ)
    (rpow_succ (rpow_one w (cd_axis w hN)) two NN) (within_trans w JT TN)

/-- Distribute both copies of the given sum, keeping the same mixed product. -/
theorem byq_pair (w : rw_marked Q e o f M D P)
    (sum : IntrinsicSum Q x y z) (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b)
    (xy : am_mul Q e o x y c) (zz : am_mul Q e o z z d)
    (ab : IntrinsicSum Q a b r) (cc : IntrinsicSum Q c c s) : IntrinsicSum Q r s d := by
  obtain ⟨u,xz,_⟩ := am_total w (ad_axis w xx) z
  obtain ⟨v,yz,_⟩ := am_total w (ad_axis w yy) z
  have left := ag_distrib w sum xx xy xz
  have right := ag_distrib w sum (aq_comm w xy (ad_axis w yy)) yy yz
  exact bp_grid w left (an_swap w right) (ad_right w (an_group w) sum xz yz zz) ab cc

/-- For b ≤ p x² + y² + a x y, the two scaled squares and a² ≤ 4p
    give b k ≤ l (x u + y v)² on the same counts. -/
theorem byq_expand (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (hk : rc_count Q e o k) (hp : rc_count Q e o p)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (ha : rc_count Q e o a)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hb : rc_count Q e o b)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d A)
    (uu : am_mul Q e o u u r) (vv : am_mul Q e o v v s)
    (lu : am_mul Q e o l r j) (lv : am_mul Q e o l s h)
    (pk : am_mul Q e o p k g) (aa : am_mul Q e o a a i) (fp : am_mul Q e o A p t)
    (first : Within Q e o g j) (second : Within Q e o k h) (third : Within Q e o i t)
    (xx : am_mul Q e o x x α) (yy : am_mul Q e o y y β)
    (px : am_mul Q e o p α γ) (xy : am_mul Q e o x y δ) (ax : am_mul Q e o a δ η)
    (add : IntrinsicSum Q γ β c) (mix : IntrinsicSum Q c η n) (cost : Within Q e o b n)
    (xu : am_mul Q e o x u θ) (yv : am_mul Q e o y v ι) (sum : IntrinsicSum Q θ ι z)
    (zz : am_mul Q e o z z κ) (lz : am_mul Q e o l κ μ) (bk : am_mul Q e o b k ν) :
    Within Q e o ν μ := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨B,hB,uv⟩ := cd_mul w hu hv
  obtain ⟨E,hE,lw⟩ := cd_mul w hl hB
  obtain ⟨N,ww⟩ := plus E E
  obtain ⟨J,hJ,ak⟩ := cd_mul w ha hk
  have cross := byq_cross w hl hk hp hu hv ha two four uu vv lu lv pk aa fp
    uv lw ww ak first second third
  have hα := count_mul w hx hx xx
  have hβ := count_mul w hy hy yy
  have hδ := count_mul w hx hy xy
  have hr := count_mul w hu hu uu
  have hs := count_mul w hv hv vv
  have hc := count_add w (count_mul w hp hα px) hβ add
  -- The two square terms use the given lower bounds separately.
  obtain ⟨X₀,hX,αr⟩ := cd_mul w hα hr
  obtain ⟨Y₀,hY,βs⟩ := cd_mul w hβ hs
  obtain ⟨X₁,_,αg⟩ := cd_mul w hα (count_mul w hp hk pk)
  obtain ⟨Y₁,_,βk⟩ := cd_mul w hβ hk
  obtain ⟨X₂,_,αj⟩ := cd_mul w hα (count_mul w hl hr lu)
  obtain ⟨Y₂,_,βh⟩ := cd_mul w hβ (count_mul w hl hs lv)
  have γk := am_compose w (aq_comm w px (cd_axis w hα)) pk αg
  have lX := packet_commute w αr lu αj
  have lY := packet_commute w βs lv βh
  obtain ⟨R₀,sumXY⟩ := plus X₀ Y₀
  obtain ⟨R₁,_,ck⟩ := cd_mul w hc hk
  obtain ⟨R₂,_,lR⟩ := cd_mul w hl (count_add w hX hY sumXY)
  have squares := bds_harmonic_add w (be_mono w hα first αg αj) (be_mono w hβ second βk βh)
    (ad_right w grp add γk βk ck) (ag_distrib w sumXY lX lY lR)
  -- The same x y multiplies both sides of the mixed comparison.
  obtain ⟨Z₀,_,δB⟩ := cd_mul w hδ hB
  obtain ⟨Z₁,_,δJ⟩ := cd_mul w hδ hJ
  obtain ⟨Z₂,_,δN⟩ := cd_mul w hδ (count_add w hE hE ww)
  obtain ⟨Z₃,_,δE⟩ := cd_mul w hδ hE
  obtain ⟨S₀,twice⟩ := plus Z₀ Z₀
  have ηk := am_compose w (aq_comm w ax (cd_axis w hδ)) ak δJ
  have lZ := packet_commute w δB lw δE
  have lS := packet_commute w ((ri_double w two).mpr twice) lZ
    ((ri_double w two).mpr (ag_distrib w ww δE δE δN))
  have total := byq_pair w sum (rr_square_product w xx uu xu αr)
    (rr_square_product w yy vv yv βs) (aq_quad w xy uv xu yv δB) zz sumXY twice
  obtain ⟨T₀,_,nk⟩ := cd_mul w (count_add w hc (count_mul w ha hδ ax) mix) hk
  exact within_trans w (bmo_mul w hb hk cost (bo_inside w) bk nk)
    (bds_harmonic_add w squares (be_mono w hδ cross δJ δN)
      (ad_right w grp mix ck ηk nk) (ag_distrib w total lR lS lz))

#print axioms byq_cross
#print axioms byq_pair
#print axioms byq_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
