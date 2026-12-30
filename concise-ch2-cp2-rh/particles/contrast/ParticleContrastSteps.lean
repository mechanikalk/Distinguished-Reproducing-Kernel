import ParticleContrastDiagonal
import ParticleContrastOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Reconstruct an action on all sections from the order comparison.
    Only four attained shell readings are needed for the last step. -/
theorem particle_order_steps (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣) (third : am_mul Q e o t h e)
    (agree : OrderAgreement Q e o K 𝓣) :
    ∃ J N W d, Aligned Q e J ∧ Aligned Q e N ∧ Aligned Q e W ∧
      IntrinsicSum Q e d J ∧ IntrinsicSum Q J d N ∧ IntrinsicSum Q N d W ∧
      ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K e J N W F' G' := by
  obtain ⟨a,ra,aff⟩ := (particle_order_affine w kc lp two three four op).mp agree
  obtain ⟨d,ha,_⟩ := am_total w (ad_axis w (am_reverse w third)) a
  have rd := am_closed w ha ra
  have slope := particle_reassociate w third ha am_one_left
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨J,ej⟩ := add e d
  obtain ⟨N,jn⟩ := add J d
  obtain ⟨W,nw⟩ := add N d
  have rj := an_sum_axis w am_unit rd ej
  have rn := an_sum_axis w rj rd jn
  have rw := an_sum_axis w rn rd nw
  have other := particle_weighted_operator w kc lp two three am_unit rj rn rw
  refine ⟨J,N,W,d,rj,rn,rw,ej,jn,nw,?_⟩
  apply (particle_operator_tomography w kc lp two three four op other).mpr
  intro j order
  have cj := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨x,q,s,xx,rx⟩ := particle_contrast_shell w kc lp cj
  obtain ⟨b,bx⟩ := (particle_order_change w kc lp two three four op x).1
  have ab := aff x q s b rx bx
  obtain ⟨z,hit,eb⟩ := bx
  have read := particle_affine_diagonal w kc lp two three rd am_refl ej jn nw slope
    other (fun _ _ => Iff.rfl) rx
  exact ⟨x,z,xx,hit,(read z).mpr ⟨b,ab,eb⟩⟩

theorem particle_steps_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣)
    (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G') (rd : Aligned Q e d)
    (unit : SameRow Q I e) (steps : IntrinsicSum Q I d J ∧ IntrinsicSum Q J d N ∧ IntrinsicSum Q N d W) :
    OrderAgreement Q e o K 𝓣 := by
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨a,slope,_⟩ := am_total w rt d
  apply (particle_order_affine w kc lp two three four op).mpr
  refine ⟨a,am_closed w slope rd,?_⟩
  rintro x q s b rx ⟨z,hit,eb⟩
  have test := particle_affine_diagonal w kc lp two three rd unit steps.1 steps.2.1 steps.2.2
    slope op weights rx
  obtain ⟨v,aq,ev⟩ := (test z).mp hit
  exact am_move w aq am_refl am_refl ((an_group w).cancel ev eb am_refl)

/-- Two independent ways to test the same operator. The forward
    implication reconstructs the multipliers from the measurements
    before using any section products. -/
theorem particle_order_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣) (third : am_mul Q e o t h e) :
    OrderAgreement Q e o K 𝓣 ↔ ProductRule Q e o K L 𝓣 := by
  constructor
  · intro agree
    obtain ⟨J,N,W,d,rj,rn,rw,ej,jn,nw,weights⟩ :=
      particle_order_steps w kc lp two three four op third agree
    exact (particle_product_iff w kc lp two three four third am_unit rj rn rw weights).mpr
      ⟨am_refl,d,ej,jn,nw⟩
  intro rule
  obtain ⟨_,_,_,_,ri,rj,rn,rw,weights⟩ := (particle_operator_class w kc lp two three four).mp op
  obtain ⟨unit,d,steps⟩ :=
    (particle_product_iff w kc lp two three four third ri rj rn rw weights).mp rule
  exact particle_steps_order w kc lp two three four op weights (az_diff_axis w ri rj steps.1) unit steps

#print axioms particle_order_steps
#print axioms particle_steps_order
#print axioms particle_order_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
