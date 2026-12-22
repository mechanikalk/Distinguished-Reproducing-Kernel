import ParticleTripodMiddle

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

/-- The one zero propagates to the other five pairings.
    The sum fixes each squared length in the recovered unit. -/
theorem particle_tripod_length (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (six : IntrinsicSum Q t t s)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (read : ∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
      CyclicMean Q e o t x y z H' b → am_mul Q e o s a b)
    (pd : PowerSpace Q e o K r D') (fix : SectionMove R' D' D')
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e)
    (pi : PowerSpace Q e o K r I') (_pj : PowerSpace Q e o K r J')
    (ck : TableAction K R') (ih : SectionMove R' I' H')
    (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (sum : Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t D'))
    (hi : ColumnPair Q e o K r H' I' o) :
    ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
      ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
      ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
      ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
        ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
        ColumnPair Q e o K r J' J' l := by
  have jh := particle_metric_motion w kc lp two three ck hj ih hi
  have ij := particle_metric_motion w kc lp two three ck ji hj jh
  obtain ⟨_,pair⟩ := all I' H' pi ph
  have star := particle_metric_hermitian w kc lp two three hi pair
  have rev := particle_metric_move pair (fun _ _ => Iff.rfl) (am_star_congr w star am_star_zero am_refl)
  have other := particle_metric_motion w kc lp two three ck ih hj rev
  have last := particle_metric_motion w kc lp two three ck hj ji other
  obtain ⟨l,middle,rl⟩ := particle_tripod_middle w kc lp two three six all read pd fix ph unit pi ck ih
  have same : SectionMove R' (SectionScale Q e o t D') (SectionScale Q e o t D') :=
    section_scale (R:=R') (F:=D') (G:=D') fix
  have total := particle_metric_motion w kc lp two three ck same ih middle
  obtain ⟨a,ha⟩ := all H' H' ph ph
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have add := particle_metric_add ha (particle_metric_add rev jh (zero o).1) (zero a).2
  have al := particle_metric_single w kc lp two three all ph (particle_metric_move add sum am_refl) total
  have hh := particle_metric_move ha (fun _ _ => Iff.rfl) al
  have jj := particle_metric_motion w kc lp two three ck hj hj hh
  have ii := particle_metric_motion w kc lp two three ck ji ji jj
  exact ⟨hi,ij,jh,rev,last,other,l,rl,fun lo => am_one_live w ((am_zero w rl).mpr (.inr lo)),hh,ii,jj⟩

#print axioms particle_tripod_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
