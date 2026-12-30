import RHRadiusLimit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ μ ω : X}

/-- An approximate trace zero lies on the line and is nonreal.
    The same quantitative exclusion holds for any names of 2s−1 and its norm. -/
theorem radius_critical (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (scale : RadiusScale Q e o α β γ μ)
    (rs : Aligned Q e s) (near : TraceDecay Q e o S K L s) :
    Critical Q e o s ∧ ¬ am_star Q e o s s ∧
      ∀ a d n, IntrinsicSum Q s a e → IntrinsicSum Q a d s → NormAt Q e o d n →
        ∃ l, ro_real_square Q e o l ∧ IntrinsicSum Q γ l n := by
  have on := gap_limit w hi eq k' l' rs near
  refine ⟨on,?_,fun _ _ _ sa ad dn => radius_limit w hi eq k' l' scale rs sa ad dn near⟩
  intro ss
  have so := ((an_group w).reversible.toProbeSum.zero (ra_origin w) s).2
  have zero : NormAt Q e o o o := ⟨o,am_star_zero,am_zero_left⟩
  obtain ⟨l,pl,cl⟩ := radius_limit w hi eq k' l' scale rs ((line_at w ss).mp on) so zero near
  have pc := scale.2.2.2.2.2.2
  exact pc.2 (ro_proper w pc.1 pl cl).1

/-- The critical midpoint is an internal witness that the line equation
    does not imply either measured decay or approach by exact roots. -/
theorem radius_midpoint (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (scale : RadiusScale Q e o α β γ μ) :
    ∃ s, IntrinsicSum Q s s e ∧ am_star Q e o s s ∧ Critical Q e o s ∧
      ¬ TraceDecay Q e o S K L s ∧ ¬ TraceApproach Q e o S K L s := by
  obtain ⟨s,ps,ss,_⟩ := shell_tolerance w (ro_unit w)
  have real := ro_self w ps.1
  have rs := am_star_axis w real
  have no : ¬ TraceDecay Q e o S K L s :=
    fun h => (radius_critical w hi eq k' l' scale rs h).2.1 real
  exact ⟨s,ss,real,⟨s,real,ss⟩,no,fun h => no (gap_approach w hi eq k' l' rs h)⟩

#print axioms radius_critical
#print axioms radius_midpoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
