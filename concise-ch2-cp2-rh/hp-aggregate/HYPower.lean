import HYSpan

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
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- On this graph, each signed eigenvalue is seen by the arithmetic
    of this very order. Its component therefore has the common mass. -/
theorem hy_share (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pow : rpow_at Q e o p a x) (xm : Associate Q e o i x m)
    (seq : HVSequence Q e o i m C) (copy : HVCopy Q e o K L i m C W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N)
    (ab : IntrinsicSum Q a a b)
    (ev : HMEigen Q e o H (HKJoin ι ι A A o o)
      (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V) :
    ∃ Y Z s r, HWShare Q e o J H (HKJoin ι ι A A o o) N Y Z h s ∧
      IntrinsicSum Q r r s ∧ am_mul Q e o b r e := by
  have rh := am_star_axis w (hk_full w twin.1 (hm_full w twin.1 ev)).2.2
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  obtain ⟨z,dd,_⟩ := am_total w (am_closed w ih rh) d
  have law := ((hv_law w hi k' l' seq copy).2.2.2 _ _ _ twin).2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,path,zero,coeff⟩ := (law h d z rh ih dd).mpr ⟨U,V,ev⟩
  obtain ⟨s,hit⟩ := hw_zero w k' l' hi seq copy twin (am_closed w dd (ad_axis w dd)) path zero coeff
  have mass := hx_compare w hi hp pn pow xm (hv_diagonal seq path) coeff hit
  obtain ⟨_,_,_,_,_,_,half,_⟩ := mass
  obtain ⟨_,_,_,_,_,_,_,_,_,_,signs⟩ := hit
  obtain ⟨_,_,_,_,_,_,_,_,left,_⟩ := signs h d rh ih dd
  obtain ⟨_,r,_,_,rr,_⟩ := id left
  exact ⟨_,_,s,r,left,rr,(half b ab r).mp rr⟩

/-- A family is specified only by distinct signed eigenvalues of
    one graph. Supply the count, sum, and comparison with the unit. -/
theorem hy_power (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pow : rpow_at Q e o p a x) (xm : Associate Q e o i x m)
    (seq : HVSequence Q e o i m C) (copy : HVCopy Q e o K L i m C W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N)
    (choose : HYChoose I X) (na : ¬ SameRow Q a o) (ab : IntrinsicSum Q a a b)
    (sum : IndexSum Q o S G) (sep : ∀ g h, S g → S h → SameRow Q g h → g = h)
    (present : ∀ h, S h → ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
      (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V) :
    ∃ k, HYList Q e o S G k ∧ (∀ l, HYList Q e o S G l → SameRow Q l k) ∧
      HYAccount Q e o J H (HKJoin ι ι A A o o) N S G k b ∧
      (HYSpans Q e o H (HKJoin ι ι A A o o) N S ↔ SameRow Q k b) := by
  obtain ⟨k,list,same⟩ := hy_list w sum sep
  have ra := am_star_axis w (rc_self w (rpow_count pow))
  have nb : ¬ SameRow Q b o := fun bo => na (ri_half_unique w ab
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 bo)
  have probe := twin.2.2.2
  have entries : ∀ h, S h → ∃ U V s r, HWShare Q e o J H (HKJoin ι ι A A o o) N U V h s ∧
      IntrinsicSum Q r r s ∧ am_mul Q e o b r e := by
    intro h sh
    obtain ⟨_,_,ev⟩ := present h sh
    exact hy_share w k' l' hi hp pn pow xm seq copy twin ab ev
  have account := hy_account w twin.1 (hy_choose_join twin.2.1 choose choose)
    probe.1 probe.2.2.1 (an_sum_axis w ra ra ab) nb list entries
  have ready := copy.1.2.1
  have both := hk_ready_join w ready ready twin.1 twin.2.1 twin.2.2.1
  exact ⟨k,list,same,account,hy_span w twin.1 (hk_total w both) probe.1 list account⟩

#print axioms hy_share
#print axioms hy_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
