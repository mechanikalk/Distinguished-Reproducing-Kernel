import ParticleOrbitTests
import ParticleOrbitZeros

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P F' G' A' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t : X}

/-- Test closure of the blank locus under the recovered addition. -/
def AdditiveZeros (Q : X → X → Prop) (o : X) (F' : X → X → Prop) : Prop :=
  ∀ x y z, F' x o → F' y o → IntrinsicSum Q x y z → F' z o

/-- The reverse motion carries sums back to sums. Its nonblank
    multiplier lets us recover the two blank readings there. -/
theorem particle_orbit_additive (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (move : SharedRay Q e o K L F' G') (closed : AdditiveZeros Q o F') :
    AdditiveZeros Q o G' := by
  obtain ⟨R',a,kr,_,live,gain⟩ := move
  have lift : ∀ x y, R' x y → G' y o → F' x o := by
    intro x y xy gy
    obtain ⟨u,fx⟩ := (particle_span w kc two three sf x).1
    exact particle_section_rows w kc sf fx
      (((am_zero w (gain x y u o xy fx gy)).mp am_refl).resolve_left live)
  intro u v p gu gv uv
  obtain ⟨x,xu⟩ := kr.onto u
  obtain ⟨y,yv⟩ := kr.onto v
  obtain ⟨z,zp⟩ := kr.onto p
  have xy : IntrinsicSum Q x y z :=
    (hs_action_linear w kc lp (hs_action_reverse kr)).2.2.1 xu yv zp uv
  have fz := closed x y z (lift x u xu gu) (lift y v yv gv) xy
  obtain ⟨b,gp⟩ := (particle_span w kc two three sg p).1
  exact particle_section_rows w kc sg gp ((am_zero w (gain z p o b zp fz gp)).mpr (.inr am_refl))

/-- A square has the same blank locus as its factor. Pairing against
    the unit takes a sum of two blank inputs to the blank row. -/
theorem particle_orbit_square (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (label : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (ff : SectionProduct Q e o F' F' A') : AdditiveZeros Q o A' := by
  have blank := particle_orbit_product_zero w kc two three sf sf sa ff
  have read : ∀ x, A' x o → ap_value Q e o x e o := by
    intro x ax
    rcases (blank x).mp ax with fx | fx
    · exact (label x o).mp fx
    exact (label x o).mp fx
  intro x y z ax ay xy
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  exact (blank z).mpr (.inl ((label z o).mpr (ap_add w (read x ax) (read y ay) xy oo)))

#print axioms AdditiveZeros
#print axioms particle_orbit_additive
#print axioms particle_orbit_square

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
