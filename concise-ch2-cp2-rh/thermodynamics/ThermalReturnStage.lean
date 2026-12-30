import ThermalReturnReading
import ThermalExcessReading
import ThermalReachedRows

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

/-- Change only the representative of a first squared radius. -/
theorem thermal_return_radius (w : rw_marked Q e o f M D₀ P)
    (first : ModeGeometry Q e o K L r s T y b i j A G N)
    (im : SameRow Q i m) : ModeGeometry Q e o K L r s T y b m j A G N := by
  obtain ⟨a,u,g,t,v,x,z,d,c,l,D,C,J,rt,ra,su,out,xx,at',inner,zz,uv,ij,prod,yb⟩ := first
  exact ⟨a,u,g,t,v,x,z,d,c,l,D,C,J,rt,ra,su,out,ap_compat w xx am_refl am_refl im,
    at',inner,zz,uv,(ag_rows w im am_refl am_refl).mp ij,am_move w prod im am_refl am_refl,yb⟩

/-- Every earlier positive-stage energy is an actual diagonal
    reading at a reached input, with the same temperatures, energy
    and unit. Recover the prior peak from the observed collection. -/
theorem thermal_return_stage (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ni : ¬ SameRow Q i o) (energy : WeightedEnergy Q e o K L r s k i T S E) :
    ∃ x m p, ReachedRows Q e o K L x ∧ DiagonalEnergy Q e o K L r s x m p T S E := by
  obtain ⟨m,p,D,C,_,_,u,v,report,ss,tt,mix⟩ := energy
  obtain ⟨V',_,z,_,_,_,_,_,_,_,_,obs,_,
    ⟨y,b,j,l,A,G,N,I,out,jm,add,ti⟩,⟨y',b',j',l',A',G',N',I',cold,jp,add',si⟩⟩ := report
  obtain ⟨run,top,near,_⟩ := obs
  rcases thermal_retention_cases run with base|⟨h,U',prev,_,next⟩
  · exact (ni base.1).elim
  have initial : RadiusPeak Q e o (SameRow Q o) o o := by
    refine ⟨am_refl,ap_zero w o,?_⟩
    intro y t oy yy
    exact thermal_le_same w (ap_unique w yy (ap_compat w (ap_zero w o) oy oy am_refl))
  obtain ⟨_,x,_,_,old,_⟩ := thermal_retention_growth w kc lp initial prev
  obtain ⟨d,_,u',_,xd,peak,_,_,_,_,_,_,_,_,hit,_,nearest,unique,_⟩ :=
    thermal_contact_step w ee kc lp old next
  have nm := thermal_peak_agreement w (fun _ => Iff.rfl) peak top
  have pq := (unique z p near).2
  have single : NearestContact Q e o (SameRow Q d) u' p :=
    ⟨⟨d,am_refl,hit⟩,ap_compat w nearest.2.1 am_refl am_refl (am_rev pq),
      fun _ _ _ dy yt yy => near.2.2 _ _ _ peak.1 ((dy _).mpr yt) yy⟩
  exact ⟨x,m,p,⟨h,U',prev,old.1⟩,d,u',D,C,u,v,xd,
    ap_compat w peak.2.1 am_refl am_refl nm,single,
    ⟨y,b,l,A,G,N,I,thermal_return_radius w out jm,add,ti⟩,
    ⟨y',b',l',A',G',N',I',thermal_return_radius w cold jp,add',si⟩,ss,tt,mix⟩

#print axioms thermal_return_radius
#print axioms thermal_return_stage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
