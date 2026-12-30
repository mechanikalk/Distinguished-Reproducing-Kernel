import BWCycle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- A step uses only the two successive chord measurements.
    Any ordinate over the resulting abscissa is allowed. -/
def BWStep (Q : X → X → Prop) (e o n c u d j A J x U z : X) : Prop :=
  ∃ V B, BWFirst Q e o n c u x U V B ∧ BWAgain Q e o d j A J V B z

def BWVisit (Q : X → X → Prop) (e o n c u d j A J a b x y : X) : Prop :=
  ∀ S : X → X → Prop, S a b →
    (∀ x y z Z, BJPoint Q e o c x y → BJPoint Q e o c z Z →
      BWStep Q e o n c u d j A J x y z → S x y → S z Z) → S x y

theorem bw_step (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j N) (qq : IntrinsicSum Q q q l)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (smooth : ¬ FibreSingular Q e o c) (pt : BJPoint Q e o c x U) :
    BWStep Q e o n c u d j A J x U z ↔ BJThird Q e o d x U x U z := by
  obtain ⟨R,xr⟩ := (an_group w).reversible.toProbeSum.total x d
  constructor
  · rintro ⟨V,B,first,again⟩
    obtain ⟨_,_,_,S,_,_,rs,_⟩ := bw_track w kc lc hi hp pn two en nn qj qq cube hu nu un qd Ad xr first
    have nr := fun ro => nJ ((am_zero w rs).mpr (.inl ro))
    exact ((bw_cycle w kc lc hi hp pn two en nn qj qq cube hu nu un qd Ad aa he jf hJ nJ pt xr nr first).2.2.2 z).mp again
  intro third
  have nr := bw_live w cube smooth pt xr third
  obtain ⟨V,B,first⟩ := bw_start w kc lc hi hp pn two en nn qj cube hu nu un pt xr nr
  exact ⟨V,B,first,((bw_cycle w kc lc hi hp pn two en nn qj qq cube hu nu un qd Ad aa he jf hJ nJ pt xr nr first).2.2.2 z).mpr third⟩

/-- The reference used to write a line disappears at contact. -/
theorem bw_change (third : BJThird Q e o a x U x U z) : BJThird Q e o d x U x U z := by
  obtain ⟨m,l,t,xx,lz,mm,cases'⟩ := third
  exact ⟨m,l,t,xx,lz,mm,.inr (cases'.resolve_left (fun h => h.1 am_refl))⟩

theorem bw_visit
    (law : ∀ x y z, BJPoint Q e o c x y →
      (BWStep Q e o n c u d j A J x y z ↔ BJThird Q e o d x y x y z)) :
    BWVisit Q e o n c u d j A J a b x y ↔ BRVisit Q e o a b c x y := by
  constructor
  · intro path S start step
    exact path S start (fun _ _ _ _ pt out h => step _ _ _ _ pt out
      (bw_change ((law _ _ _ pt).mp h)))
  intro path S start step
  exact path S start (fun _ _ _ _ pt out h => step _ _ _ _ pt out
    ((law _ _ _ pt).mpr (bw_change h)))

#print axioms BWStep
#print axioms BWVisit
#print axioms bw_step
#print axioms bw_change
#print axioms bw_visit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
