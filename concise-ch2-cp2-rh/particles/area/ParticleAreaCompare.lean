import ParticleAreaSum
import ParticleAreaScale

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

/-- One cancellation at the unit recovers the scalar equation.
    The equation in turn forces cancellation on the whole plane. -/
theorem particle_area_compare (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (pi : PowerSpace Q e o K r I') (ri : Aligned Q e i) (rk : Aligned Q e k)
    (other : PlaneFit Q e o I' (BlockTwo Q e o f) i e k o)
    (ik : IntrinsicSum Q i k h) (ch : IntrinsicSum Q c h o) :
    (∀ a u v s p q b d, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f H' u s → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q →
      IntrinsicSum Q p q b → IntrinsicSum Q b s d → am_mul Q e o t a d) ∧
    ((∃ u v p q, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f I' e v ∧
      AreaOutput Q e o f I' u p ∧ AreaOutput Q e o f H' v q ∧ IntrinsicSum Q p q o) ↔ ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ∧
    ((∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) →
      (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
      ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) := by
  have law := an_group w
  have sum := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have count : ∀ a u v s p q b d, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f H' u s → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q →
      IntrinsicSum Q p q b → IntrinsicSum Q b s d → am_mul Q e o t a d := by
    intro a u v s p q b d au av us up vq pq bs
    exact particle_area_sum w kc two three ph rc fit pi ri rk other ik ch au av us up vq pq bs
  have scale := particle_area_scale w kc two three neg ph rc fit
  have cancel : (∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) →
      ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o := by
    intro eq a u v p q au av up vq
    obtain ⟨s,us,_⟩ := particle_area_total w kc two three ph u
    obtain ⟨b,pq⟩ := sum p q
    obtain ⟨d,bs⟩ := sum b s
    have td := count a u v s p q b d au av us up vq pq bs
    have ds := am_congr w td (scale.2 eq a u s au us) am_refl am_refl
    have bo := law.cancel (an_swap w bs) (zero s).2 ds
    exact (ag_rows w am_refl am_refl bo).mp pq
  refine ⟨count,⟨?_,?_⟩,fun eq => ⟨scale.2 eq,cancel eq⟩⟩
  · rintro ⟨u,v,p,q,eu,ev,up,vq,pq⟩
    obtain ⟨s,us,_⟩ := particle_area_total w kc two three ph u
    exact scale.1 ⟨u,s,eu,us,count e u v s p q o s eu ev us up vq pq (zero s).1⟩
  intro eq
  obtain ⟨u,eu,_⟩ := particle_area_total w kc two three ph e
  obtain ⟨v,ev,_⟩ := particle_area_total w kc two three pi e
  obtain ⟨p,up,_⟩ := particle_area_total w kc two three pi u
  obtain ⟨q,vq,_⟩ := particle_area_total w kc two three ph v
  exact ⟨u,v,p,q,eu,ev,up,vq,cancel eq e u v p q eu ev up vq⟩

#print axioms particle_area_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
