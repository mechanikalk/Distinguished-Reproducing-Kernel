import OPShiftResidues

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b p : X}

/-- A strict divisibility step with no intermediate count except
    the two endpoint rows. -/
def OPImmediate (Q : X → X → Prop) (e o a b : X) : Prop :=
  CountDvd Q e o a b ∧ (¬ CountDvd Q e o b a) ∧
  ∀ c, rc_count Q e o c → CountDvd Q e o a c → CountDvd Q e o c b →
    CountDvd Q e o c a ∨ CountDvd Q e o b c

/-- Cancelling a identifies the interval from a to ap with the
    interval from the unit to p. -/
theorem op_relative (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (ap : am_mul Q e o a p b) : CountCover Q e o p ↔ OPImmediate Q e o a b := by
  have ab : CountDvd Q e o a b := ⟨p,hp,ap⟩
  have unit := am_one_right w (cd_axis w ha)
  constructor
  · rintro ⟨_,proper,gap⟩
    refine ⟨ab,?_,?_⟩
    · intro ba
      obtain ⟨t,_,nt,at'⟩ := cd_drop w ha hp (aq_live w ap na np) ap
        (fun pe => proper ((count_image_top w hp).mpr pe))
      exact nt ((an_group w).cancel at' ((an_group w).reversible.toProbeSum.zero
        (ra_origin w) a).2 (cd_antisymm w ba ab))
    rintro c _ ⟨x,hx,ax⟩ cb
    have xp := op_unscale w na hx ax ap cb
    rcases gap x hx ((count_image_order w hp).mp xp) with back|full
    · obtain ⟨z,hz,pz⟩ := back (cd_self w hx)
      exact .inr ⟨z,hz,am_compose w ap pz ax⟩
    obtain ⟨z,hz,xz⟩ := full (count_one w)
    exact .inl ⟨z,hz,am_compose w ax xz unit⟩
  rintro ⟨_,proper,gap⟩
  refine ⟨count_image_inside w hp,?_,?_⟩
  · intro full
    obtain ⟨z,hz,pz⟩ := full (count_one w)
    exact proper ⟨z,hz,am_compose w ap pz unit⟩
  intro x hx sub
  obtain ⟨z,hz,xz⟩ := (count_image_order w hp).mpr sub
  obtain ⟨c,hc,ax⟩ := cd_mul w ha hx
  rcases gap c hc ⟨x,hx,ax⟩ ⟨z,hz,am_compose w ax xz ap⟩ with ca|bc
  · obtain ⟨y,hy,xy⟩ := op_unscale w na hx ax unit ca
    exact .inr ((count_image_top w hx).mpr (factor_one w hx hy xy).1)
  exact .inl ((count_image_order w hx).mp (op_unscale w na hp ap ax bc))

#print axioms OPImmediate
#print axioms op_relative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
