import BZaShiftStep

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

/-- Choose four entries once so their reading at i is
    t(i−x)(i−y)(i−z), including repeated and zero factors. -/
theorem bza_shift (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (hz : rc_count Q e o z) (ht : rc_count Q e o t) :
    ∃ a b c d, Whole Q e o a ∧ Whole Q e o b ∧ Whole Q e o c ∧ Whole Q e o d ∧
      ∀ i v, rc_count Q e o i → BZaEval Q e o a b c d i v →
        ∃ u r s j k, IntrinsicSum Q x u i ∧ IntrinsicSum Q y r i ∧
          IntrinsicSum Q z s i ∧ am_mul Q e o u r j ∧ am_mul Q e o j s k ∧
          am_mul Q e o t k v := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  obtain ⟨b₀,_,hb₀,tx,xb₀⟩ := bza_shift_coeff w (.inl ht) ho hx
  obtain ⟨b₁,_,hb₁,ty,yb₁⟩ := bza_shift_coeff w (.inl ht) hb₀ hy
  obtain ⟨c₁,_,hc₁,by',yc₁⟩ := bza_shift_coeff w hb₀ ho hy
  obtain ⟨b,_,hb,tz,zb⟩ := bza_shift_coeff w (.inl ht) hb₁ hz
  obtain ⟨c,_,hc,bz,zc⟩ := bza_shift_coeff w hb₁ hc₁ hz
  obtain ⟨d,_,hd,cz,zd⟩ := bza_shift_coeff w hc₁ ho hz
  refine ⟨t,b,c,d,.inl ht,hb,hc,hd,?_⟩
  rintro i v hi ⟨l,m,n,q,p,ti,lb,mi,nc,qi,pd⟩
  obtain ⟨u,xu⟩ := grp.reversible.onto x i
  obtain ⟨r,yr⟩ := grp.reversible.onto y i
  obtain ⟨s,zs⟩ := grp.reversible.onto z i
  have hu := bpo_diff w (.inl hi) (.inl hx) (an_swap w xu)
  have hr := bpo_diff w (.inl hi) (.inl hy) (an_swap w yr)
  have hs := bpo_diff w (.inl hi) (.inl hz) (an_swap w zs)
  obtain ⟨j,ur,_⟩ := am_total w (am_star_axis w (whole_real w hu)) r
  obtain ⟨k,js,_⟩ := am_total w (am_star_axis w (whole_real w (whole_mul w hu hr ur))) s
  refine ⟨u,r,s,j,k,xu,yr,zs,ur,js,?_⟩
  obtain ⟨a₀,tu,_⟩ := am_total w (cd_axis w ht) u
  obtain ⟨_,tr,_⟩ := am_total w (cd_axis w ht) r
  obtain ⟨_,ts,_⟩ := am_total w (cd_axis w ht) s
  obtain ⟨_,lb₀⟩ := plus l b₀
  obtain ⟨a₁,lb₁⟩ := plus l b₁
  have eq := (rc_add_zero w am_refl).mp
    (az_rotate w (ag_distrib w (an_swap w xu) tu tx ti) xb₀ lb₀)
  have first := (ag_rows w am_refl am_refl (am_rev eq)).mp lb₀
  have second := az_rotate w (ag_distrib w (an_swap w yr) tr ty ti) yb₁ lb₁
  have third := az_rotate w (ag_distrib w (an_swap w zs) ts tz ti) zb lb
  have ra₁ := an_sum_axis w (am_closed w ti (cd_axis w hi))
    (am_star_axis w (whole_real w hb₁)) lb₁
  obtain ⟨h,a₁i,_⟩ := am_total w ra₁ i
  obtain ⟨a₂,hc'⟩ := plus h c₁
  obtain ⟨_,a₀r,_⟩ := am_total w (am_closed w tu (am_star_axis w (whole_real w hu))) r
  have eq₂ := (rc_add_zero w am_refl).mp
    (bza_shift_step w hi hr yr ti tr first second a₁i by' yc₁ hc' a₀r)
  have tj := bhc_assoc w tu ur (am_move w a₀r am_refl am_refl eq₂)
  obtain ⟨_,a₁s,_⟩ := am_total w ra₁ s
  have advance := bza_shift_step w hi hs zs ti ts lb₁ third mi bz zc nc a₁s
  have ra₂ := an_sum_axis w (am_closed w a₁i (cd_axis w hi))
    (am_star_axis w (whole_real w hc₁)) hc'
  obtain ⟨_,a₂s,_⟩ := am_total w ra₂ s
  have end' := bza_shift_step w hi hs zs a₁i a₁s hc' advance qi cz zd pd a₂s
  exact bhc_assoc w tj js (am_move w a₂s am_refl am_refl ((rc_add_zero w am_refl).mp end'))

#print axioms bza_shift

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
