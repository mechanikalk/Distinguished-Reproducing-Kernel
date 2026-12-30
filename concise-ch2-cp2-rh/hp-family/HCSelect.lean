import HCOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A B : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {Φ Ρ : ((X → X → X) × α × α) → X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {U V Y Z : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {a₁ b₁ a₂ b₂ : X}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

/-- A walk at the power fixes the measured value on any independently
    supplied order for an associate. Only the two diagonal rows are used. -/
theorem hc_trace (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pow : rpow_at Q e o p a x) (xm : Associate Q e o i x m)
    (seq : HVSequence Q e o i m C) (copy : HVCopy Q e o K L i m C W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N) (na : ¬ SameRow Q a o)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z) :
    ProbeTrace Q e o K L i d x o ↔
      ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
      (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V := by
  have same := hj_unique w k' l' hi hp pn dd pow
  have law := ((hv_law w hi k' l' seq copy).2.2.2 _ _ _ twin).2.2.2
  refine Iff.trans ?_ (law h d z rh ih dd)
  have rz := am_closed w dd (ad_axis w dd)
  constructor
  · rintro ⟨u,j,v,g,first,ug⟩
    obtain ⟨_,t,U,J₁,V,G₁,U',J',V',G',path,_,sum⟩ := hv_values w seq rz rz
    have next := (hv_walk w hi k' l' dd).mpr ⟨U',J',V',G',hv_diagonal seq path⟩
    obtain ⟨uu,_,_,gg⟩ := same x m u j v g U J₁ V G₁ (associate_self w hi x) xm first next
    exact ⟨t,U,J₁,V,G₁,U',J',V',G',path,(ag_rows w uu gg am_refl).mp ug,sum⟩
  rintro ⟨_,U,J₁,V,G₁,U',J',V',G',path,ug,_⟩
  have next := (hv_walk w hi k' l' dd).mpr ⟨U',J',V',G',hv_diagonal seq path⟩
  obtain ⟨_,⟨u,j,v,g,first,_⟩,_⟩ := hj_trace_total w k' l' hi hp pn dd pow na
  obtain ⟨uu,_,_,gg⟩ := same x m u j v g U J₁ V G₁ (associate_self w hi x) xm first next
  exact ⟨u,j,v,g,first,(ag_rows w uu gg am_refl).mpr ug⟩

/-- Decide the listed rows before choosing any eigenvectors. -/
theorem hc_select (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pow : rpow_at Q e o p a x) (xm : Associate Q e o i x m)
    (seq : HVSequence Q e o i m C) (copy : HVCopy Q e o K L i m C W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N) (na : ¬ SameRow Q a o)
    (choose : HYChoose I X) (sum : IndexSum Q o S G)
    (sep : ∀ g h, S g → S h → SameRow Q g h → g = h) :
    HCFrame Q e o J H (HKJoin ι ι A A o o) N S G ↔
    ∀ h, S h → Aligned Q e h ∧ ∃ d, am_mul Q e o i h d ∧ ProbeTrace Q e o K L i d x o := by
  constructor
  · intro frame h sh
    obtain ⟨U,V,ev⟩ := frame.2.2.2.2.2.2 h sh
    have rh := am_star_axis w (hk_full w twin.1 (hm_full w twin.1 ev)).2.2
    obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
    obtain ⟨_,dd,_⟩ := am_total w (am_closed w ih rh) d
    exact ⟨rh,d,ih,(hc_trace w k' l' hi hp pn pow xm seq copy twin na rh ih dd).mpr ⟨U,V,ev⟩⟩
  intro all
  apply hc_frame w copy twin choose sum sep
  intro h sh
  obtain ⟨rh,d,ih,zero⟩ := all h sh
  obtain ⟨_,dd,_⟩ := am_total w (am_closed w ih rh) d
  exact (hc_trace w k' l' hi hp pn pow xm seq copy twin na rh ih dd).mp zero

theorem hc_odd (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pow : rpow_at Q e o p a x) (xm : Associate Q e o i x m)
    (seq : HVSequence Q e o i m C) (copy : HVCopy Q e o K L i m C W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N) (na : ¬ SameRow Q a o)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z)
    (lead : ProbeTrace Q e o K L i d p o) :
    (∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
      (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V) ↔
      ∃ k b, rc_count Q e o k ∧ IntrinsicSum Q k k b ∧ IntrinsicSum Q b e a :=
  (hc_trace w k' l' hi hp pn pow xm seq copy twin na rh ih dd).symm.trans
    (hj_odd w k' l' hi hp pn dd lead pow)

#print axioms hc_trace
#print axioms hc_select
#print axioms hc_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
