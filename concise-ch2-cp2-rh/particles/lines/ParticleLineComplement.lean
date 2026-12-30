import ParticleLineRatio
import ParticleLinePartner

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

/-- An axis weight and its partner weight add to the homogeneous
    order. Unitarity of the first weight cancels its adjoint. -/
theorem particle_line_complement (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : PowerSpace Q e o K j F') (sg : PowerSpace Q e o K j G')
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (fg : PartnerRead Q e o R' F' G') (weight : AxisWeight Q e o K L n F')
    (index : SectionOrder Q e o K n) (cm : rc_count Q e o m)
    (sum : IntrinsicSum Q n m j) : AxisWeight Q e o K L m G' := by
  intro B' kr lr fix s phase
  obtain ⟨unit,act⟩ := (particle_line_axis w kc lp kr fix s).mp phase
  obtain ⟨h,pow,gain⟩ := weight B' kr lr fix s phase
  obtain ⟨a,star,ha⟩ := particle_partner_norm w kc two three index unit pow
  obtain ⟨u,ru,su,_⟩ := rpow_total w pow.1 cm
  obtain ⟨d,uh,_⟩ := am_total w ru h
  have sd := rpow_add w su pow (an_swap w sum) uh
  have da := am_compose w uh ha (am_one_right w ru)
  exact ⟨u,su,particle_line_partner_gain w kc lp two three rev cells unit kr lr fix act sf.1 sg fg
    gain star sd da⟩

/-- Read the complementary index directly from the same thermal
    projection. Each report at this order has a unique complement. -/
theorem particle_line_gap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (cn : rc_count Q e o n) (rep : ShellProjection Q e o j n) :
    ∃ m, rc_count Q e o m ∧ ShellProjection Q e o j m ∧ IntrinsicSum Q n m j ∧
      ∀ l, IntrinsicSum Q n l j → SameRow Q l m := by
  have cj := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨h,ej⟩ := (an_group w).reversible.toProbeSum.total e j
  obtain ⟨proj,bound⟩ := thermal_projection_count w cj cn ej
  obtain ⟨m,cm,sum⟩ := bound.mp (proj.mp rep)
  obtain ⟨pu,bu⟩ := thermal_projection_count w cj cm ej
  exact ⟨m,cm,pu.mpr (bu.mpr ⟨n,cn,an_swap w sum⟩),sum,
    fun _ h => (an_group w).cancel h sum am_refl⟩

theorem particle_line_balance (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r)
    (gain : ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r)
    (sum : IntrinsicSum Q n m j) :
    (∀ u v, IntrinsicSum Q b n u → IntrinsicSum Q b m v → IntrinsicSum Q u v r) ∧
    (IntrinsicSum Q b n e ↔ SameRow Q n m) := by
  obtain ⟨v,bb,vj⟩ := gain
  have add := (an_group w).reversible.toProbeSum.total
  have pair := fun {x y} (bx : IntrinsicSum Q b n x) (by' : IntrinsicSum Q b m y) =>
    raq_medial w bb sum bx by' vj
  refine ⟨fun _ _ => pair,?_⟩
  constructor
  · intro bn
    obtain ⟨y,bm⟩ := add b m
    have ey := (an_group w).cancel two (pair bn bm) am_refl
    exact (an_group w).cancel bn bm ey
  intro nm
  obtain ⟨x,bn⟩ := add b n
  have xx := pair bn ((ag_rows w am_refl nm am_refl).mp bn)
  exact (ag_rows w am_refl am_refl (ri_half_unique w xx two am_refl)).mp bn

#print axioms particle_line_complement
#print axioms particle_line_gap
#print axioms particle_line_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
