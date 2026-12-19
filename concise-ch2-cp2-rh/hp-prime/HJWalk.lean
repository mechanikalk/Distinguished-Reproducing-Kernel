import RHProbeWalk

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

/-- The empty start or a last step with a genuine prefix. -/
def HJLast (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i d a u h v g : X) :=
  (a = e ∧ u = e ∧ h = o ∧ v = o ∧ g = e) ∨
      ∃ q b p U H V G, Gaussian Q e o i q ∧ ProbeWalk Q e o K L i d q U H V G ∧
        PrimeEquation Q e o i p ∧ am_mul Q e o p q a ∧ PlaneFrame Q e o e e b ∧
        PrimeProbe Q e o K L b d p U H u ∧ PrimeProbe Q e o K L b d o U H h ∧
        PrimeProbe Q e o K L b d p V G v ∧ PrimeProbe Q e o K L b d o V G g

/-- Unfold the existing walk, keeping its four readings. -/
theorem hj_peel (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (walk : ProbeWalk Q e o K L i d a u h v g) :
    Gaussian Q e o i a ∧ HJLast Q e o K L i d a u h v g := by
  suffices ProbeWalk Q e o K L i d a u h v g ∧ Gaussian Q e o i a ∧
      HJLast Q e o K L i d a u h v g from this.2
  refine walk (fun a u h v g => ProbeWalk Q e o K L i d a u h v g ∧
    Gaussian Q e o i a ∧ HJLast Q e o K L i d a u h v g)
    ⟨fun _ seed _ => seed,(unit_one w hi).1,.inl ⟨rfl,rfl,rfl,rfl,rfl⟩⟩ ?_
  rintro q U H V G m p b x j y k ⟨prev,hq,_⟩ hp pq fr xp xo yp yo
  exact ⟨probe_walk_step prev hp pq fr ⟨xp,xo⟩ ⟨yp,yo⟩,
    gaussian_mul w hi hp.1 hq pq,.inr ⟨q,b,p,U,H,V,G,hq,prev,hp,pq,fr,xp,xo,yp,yo⟩⟩

/-- A walk cannot return to a unit after a prime has acted. -/
theorem hj_start (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (walk : ProbeWalk Q e o K L i d a u h v g) (unit : LatticeUnit Q e o i a) :
    a = e ∧ u = e ∧ h = o ∧ v = o ∧ g = e := by
  rcases (hj_peel w hi walk).2 with start|⟨_,_,_,_,_,_,_,hq,_,hp,pq,_⟩
  · exact start
  exact (hp.2.2.1 ((associate_unit w).mpr (product_unit w hi hp.1 hq pq unit).1)).elim

/-- The last factor need only agree with the endpoint by rows. -/
theorem hj_single (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (walk : ProbeWalk Q e o K L i d p u h v g) :
    ∃ a b, SameRow Q a p ∧ PlaneFrame Q e o e e b ∧
      PrimeProbe Q e o K L b d a e o u ∧ PrimeProbe Q e o K L b d o e o h ∧
      PrimeProbe Q e o K L b d a o e v ∧ PrimeProbe Q e o K L b d o o e g := by
  rcases (hj_peel w hi walk).2 with ⟨rfl,_⟩|⟨q,b,a,U,H,V,G,hq,prev,ha,aq,fr,read⟩
  · exact (hp.2.2.1 (associate_self w hi _)).elim
  have unit := (hp.2.2.2 a q p ha.1 hq aq (associate_self w hi p)).resolve_left
    (fun h => ha.2.2.1 h.1)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hj_start w hi prev ((associate_unit w).mp unit.2)
  exact ⟨a,b,am_congr w (am_one_right w (ad_axis w aq)) aq am_refl am_refl,fr,read⟩

#print axioms HJLast
#print axioms hj_peel
#print axioms hj_start
#print axioms hj_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
