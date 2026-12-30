import BZcBand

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

/-- The common budget m^j c ≤ n controls all prefixes through n.
    The two exponents differ by the recovered unit. -/
theorem bzc_end_row (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (hm : rc_count Q e o m) (mp : rpow_at Q e o m j p)
    (hc : rc_count Q e o c) (pg : am_mul Q e o p c g)
    (hn : rc_count Q e o n) (gn : Within Q e o g n)
    (hi : rc_count Q e o i) (le : Within Q e o i n)
    (bound : BZcSize Q e o j s c i x) (mx : am_mul Q e o m x y) :
    Box Q e o y n := by
  obtain ⟨a,u,v,z,ha,xa,au,iv,cv,uz⟩ := bound
  have hp := bmo_count w hm mp
  have hg := count_mul w hp hc pg
  obtain ⟨d,hd,ma⟩ := cd_mul w hm ha
  obtain ⟨r,nr,hr⟩ := bmo_pow w hn hs
  obtain ⟨q,_,pu⟩ := cd_mul w hp (bmo_count w ha au)
  obtain ⟨b,_,gv⟩ := cd_mul w hg (bmo_count w hi iv)
  obtain ⟨t,_,nt⟩ := cd_mul w hn hr
  have qb := be_mono w hp uz pu (bhc_assoc w pg cv gv)
  have bt := bmo_mul w hg hr gn (bmo_mono w hi hn le iv nr) gv nt
  exact be_extent w (bmo_order w hd hn hs sj ((rpow_product w ma mp au).mpr pu)
    (rpow_succ nr sj nt) (within_trans w qb bt)) (bq_box_mul w (be_self w hm) xa mx ma)

/-- Choose the threshold before the support or row. From c^(k+1) ≤ t ≤ n^k
    and (m^j)^(k+1) ≤ n we obtain m^j c ≤ n. The outer scan adds at
    most n in magnitude at each of its n entries after scaling by m. -/
theorem bzc_end (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (hk : rc_count Q e o k) (hm : rc_count Q e o m) :
    ∃ b, rc_count Q e o b ∧ ∀ F, BOData Q e o F →
      ∀ n t c d u v x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
        rc_count Q e o c → IntrinsicSum Q k e d → rpow_at Q e o c d u →
        Within Q e o u t → rpow_at Q e o n k v → Within Q e o t v →
        BZcBand Q e o j s c F → BOTotal Q e o F n x → BEBox Q e o m e n x := by
  obtain ⟨p,mp,hp⟩ := bmo_pow w hm (rc_succ hs sj)
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨b,pb,hb⟩ := bmo_pow w hp (rc_succ hk kl)
  refine ⟨b,hb,?_⟩
  intro F data n t c d u v x hn _ bn hc kd cu ut nv tv band total
  obtain ⟨g,hg,pg⟩ := cd_mul w hp hc
  obtain ⟨r,_,bu⟩ := cd_mul w hb (bmo_count w hc cu)
  obtain ⟨z,_,nz⟩ := cd_mul w hn (bmo_count w hn nv)
  have pd := rpow_move w pb am_refl ((an_group w).single kl kd) am_refl
  have gn := bmo_order w hg hn hk kd ((rpow_product w pg pd cu).mpr bu)
    (rpow_succ nv kd nz) (bmo_mul w hb (bmo_count w hn nv) bn (within_trans w ut tv) bu nz)
  have hx := bo_signed w (bo_sum_data w data) total
  obtain ⟨y,xm,_⟩ := am_total w (am_star_axis w (whole_real w hx)) m
  have mx := aq_comm w xm (cd_axis w hm)
  obtain ⟨a,_,nn⟩ := cd_mul w hn hn
  refine ⟨y,a,a,mx,nn,am_one_left,?_⟩
  refine total (fun i q => ∀ j r, Within Q e o i n → am_mul Q e o m q j →
    am_mul Q e o n i r → Box Q e o j r) ?_ ?_ y a (bo_inside w) mx nn
  · intro i q io qo j r _ mj nr
    have ro := (am_zero w nr).mpr (.inr io)
    exact ⟨o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ro)⟩,
      .inl ((am_zero w mj).mpr (.inr qo))⟩
  intro i j q r hi ih ij step y z jn mr nj
  have hj := rc_succ hi ij
  obtain ⟨_,a,read,qa⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w hj am_refl))
  obtain ⟨u,mu,_⟩ := am_total w (cd_axis w hm) q
  obtain ⟨v,mv,_⟩ := am_total w (cd_axis w hm) a
  obtain ⟨d,_,ni⟩ := cd_mul w hn hi
  have old := ih u d (within_trans w ⟨e,count_one w,ij⟩ jn) mu ni
  have add := bzc_end_row w hs sj hm mp hc pg hn gn hj jn
    (band j a hj (roc_live w hi ij) read) mv
  exact be_plus w old add (ag_distrib w qa mu mv mr)
    (ag_distrib w ij ni (am_one_right w (cd_axis w hn)) nj)

#print axioms bzc_end_row
#print axioms bzc_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
