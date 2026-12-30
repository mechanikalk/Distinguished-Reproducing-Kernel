import ParticleTripodSum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- If a nonblank quadratic is perpendicular to its neighbor,
    its orbit mean cannot vanish, even before any exchange test. -/
theorem particle_tripod_nonzero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (positive : ∀ H', PowerSpace Q e o K r H' →
      ∃ a, ColumnPair Q e o K r H' H' a ∧ ro_real_square Q e o a ∧
        (SameRow Q a o ↔ ∀ x, H' x o))
    (ph : PowerSpace Q e o K r H') (live : ∃ u v, H' u v ∧ ¬ SameRow Q v o)
    (pi : PowerSpace Q e o K r I') (ih : SectionMove R' I' H')
    (hi : ColumnPair Q e o K r H' I' o) :
    ¬ CyclicMean Q e o t x y z H' o := by
  intro mean
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨_,_,_,hj,sum⟩ := particle_tripod_sum w kc lp two three neg ck dk cl back xy xz unique
    pd dx dy dz ph pi mean (am_zero_right w rt) (am_null w) ih
  have jh := particle_metric_motion w kc lp two three ck hj ih hi
  obtain ⟨_,val⟩ := all I' H' pi ph
  have star := particle_metric_hermitian w kc lp two three hi val
  have rev := particle_metric_move val (fun _ _ => Iff.rfl) (am_star_congr w star am_star_zero am_refl)
  obtain ⟨a,hh,_,zero⟩ := positive H' ph
  have oz := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have joined := particle_metric_add hh (particle_metric_add rev jh (oz o).1) (oz a).2
  obtain ⟨_,dh⟩ := all D' H' pd ph
  have ao := particle_metric_single w kc lp two three all ph (particle_metric_move joined sum am_refl)
    (particle_metric_scale dh am_zero_left)
  obtain ⟨u,v,hit,nv⟩ := live
  exact nv (particle_section_single w kc two three ph.1 hit (zero.mp ao u))

theorem particle_tripod_perpendicular (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (hi : ColumnPair Q e o K r H' I' o) (rc : Aligned Q e c) :
    ColumnPair Q e o K r (SectionScale Q e o c H') (SectionScale Q e o c I') o := by
  have pic := (particle_power_space w kc lp r).2.1.1 c _ rc pi
  obtain ⟨_,val⟩ := all H' _ ph pic
  obtain ⟨_,rs,star,_⟩ := am_star_total w rc
  obtain ⟨_,hit,mul⟩ := particle_metric_right_scale w kc pi.1 star val
  have zero := particle_metric_single w kc lp two three all pi hit hi
  have blank := particle_metric_move val (fun _ _ => Iff.rfl)
    (am_congr w mul (am_zero_right w rs) am_refl zero)
  exact particle_metric_scale blank (am_zero_right w rc)

#print axioms particle_tripod_nonzero
#print axioms particle_tripod_perpendicular
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
