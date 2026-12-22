import ParticleTraceRead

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

/-- The sum and its trace determine both readings when the gains
    differ. Multiplying the original sum by the second gain leaves
    the same remainder in both traces. Only the difference of the
    gains needs to be live. -/
theorem particle_trace_cancel_rows (w : rw_marked Q e o f M D₀ P)
    (diff : ¬ SameRow Q k l)
    (a1 : am_mul Q e o k a A) (b1 : am_mul Q e o l b B)
    (a2 : am_mul Q e o k c C) (b2 : am_mul Q e o l d D)
    (sum1 : IntrinsicSum Q a b x) (sum2 : IntrinsicSum Q c d u)
    (obs1 : IntrinsicSum Q A B y) (obs2 : IntrinsicSum Q C D v)
    (xu : SameRow Q x u) (yv : SameRow Q y v) :
    SameRow Q a c ∧ SameRow Q b d := by
  have law := an_group w
  obtain ⟨p,lp⟩ := law.reversible.onto l k
  have np : ¬ SameRow Q p o := fun po => diff (am_rev ((rc_add_zero w po).mp lp))
  have rl := ad_axis w b1
  have rp := az_diff_axis w rl (ad_axis w a1) lp
  obtain ⟨i,pa,_⟩ := am_total w rp a
  obtain ⟨j,pc,_⟩ := am_total w rp c
  obtain ⟨m,la,_⟩ := am_total w rl a
  obtain ⟨n,lc,_⟩ := am_total w rl c
  obtain ⟨s,lx,_⟩ := am_total w rl x
  have cd := (ag_rows w am_refl am_refl xu).mpr sum2
  have left := az_rotate w (ad_right w law (an_swap w lp) pa la a1)
    (ag_distrib w sum1 la b1 lx) obs1
  have right := az_rotate w (ad_right w law (an_swap w lp) pc lc a2)
    (ag_distrib w cd lc b2 lx) obs2
  have ij := law.cancel (an_swap w left) (an_swap w right) yv
  have ac := (am_cancel w np pa pc).mpr ij
  exact ⟨ac,law.cancel ((ag_rows w ac am_refl am_refl).mp sum1) sum2 xu⟩

theorem particle_trace_cancel (w : rw_marked Q e o f M D₀ P)
    (diff : ¬ SameRow Q k l)
    (a1 : am_mul Q e o k a A) (b1 : am_mul Q e o l b B)
    (a2 : am_mul Q e o k c C) (b2 : am_mul Q e o l d D)
    (sum1 : IntrinsicSum Q a b x) (sum2 : IntrinsicSum Q c d x)
    (obs1 : IntrinsicSum Q A B y) (obs2 : IntrinsicSum Q C D y) :
    SameRow Q a c ∧ SameRow Q b d :=
  particle_trace_cancel_rows w diff a1 b1 a2 b2 sum1 sum2 obs1 obs2 am_refl am_refl

#print axioms particle_trace_cancel_rows
#print axioms particle_trace_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
