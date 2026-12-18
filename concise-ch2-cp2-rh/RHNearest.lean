import RHIncidentPoint
import RHProjectionGap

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}


/-- A compact point on the polar has quadrance at least t. Equality
    holds exactly when its span contains the first residual. -/
def PolarMinimum (Q : X → X → Prop) (e o a x b y q t : X) : Prop :=
  (∃ g z, hs_pair Q e o true g z b y o ∧ hs_read Q e o true a x g z t q) ∧
  ∃ k c u d v, hs_drop Q e o true a x b y k c u d v ∧
    ∀ g z s r, hs_pair Q e o true g z b y o → hs_read Q e o true a x g z s r →
      (∃ h, IntrinsicSum Q t h s ∧ ro_real_square Q e o h) ∧
      (s = t ↔ ∃ m, hs_smul Q e o m (g,z) (d,v))

/-- If the projection vanishes, every admitted point on the polar
    attains the same minimum. Choose one by solving for a coordinate. -/
theorem polar_minimum (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (xy : hs_read Q e o true a x b y q t) : PolarMinimum Q e o a x b y q t := by
  have read := xy
  obtain ⟨i,_,_,_,_,_,xx,yy,_,_,ij,_,nh,_,qt⟩ := xy
  have ni : ¬ SameRow Q i o := fun eq => nh ((am_zero w ij).mpr (.inl eq))
  obtain ⟨k,c,u,d,v,_,l,drop,_,_,_,vv,pl,tp,_,swap⟩ := hs_projection w read xx
  have bound := fun g z s r => compact_drop_gap w pin xx ni drop vv tp pl
    (g:=g) (z:=z) (s:=s) (r:=r)
  refine ⟨?_,k,c,u,d,v,drop,bound⟩
  rcases ro_cases w l with lo|nl
  · obtain ⟨g,z,inc,nz⟩ := compact_incident_point w (hs_args w yy).1 y
    have nx := fun zero => ni ((hs_zero w xx).mpr zero)
    obtain ⟨s,r,xz⟩ := (hs_domain w (hs_args w xx).1 (hs_args w inc).1).mpr ⟨nx,nz⟩
    obtain ⟨do',vo⟩ := (hs_anisotropic w).mp ((hs_zero w vv).mp lo)
    have st := (bound g z s r inc xz).2.mpr
      ⟨o,am_move w am_zero_left am_refl am_refl (am_rev do'),
        am_move w am_zero_left am_refl am_refl (am_rev vo)⟩
    subst s
    have rq := (an_group w).cancel (hs_laws w xz).1 (an_swap w qt) am_refl
    have eq := pin (rw_exact pin (am_star_axis w (hs_laws w read).2.1)) rq
    subst r
    exact ⟨g,z,inc,xz⟩
  exact ⟨d,v,drop.2.2.2.2,swap nl⟩

/-- For an arbitrary candidate for the minimum, attainment together
    with the square bound determines its literal value. -/
theorem polar_least_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (xy : hs_read Q e o true a x b y q t) (p : X) :
    ((∃ g z r, hs_pair Q e o true g z b y o ∧ hs_read Q e o true a x g z p r) ∧
     ∀ g z s r, hs_pair Q e o true g z b y o → hs_read Q e o true a x g z s r →
       ∃ h, IntrinsicSum Q p h s ∧ ro_real_square Q e o h) ↔ p = t := by
  obtain ⟨⟨g,z,inc,xz⟩,_,_,_,_,_,_,bound⟩ := polar_minimum w pin xy
  constructor
  · rintro ⟨⟨c,u,r,onLine,xu⟩,lower⟩
    obtain ⟨i,ti,pi⟩ := (bound c u p r onLine xu).1
    obtain ⟨j,pj,sj⟩ := lower g z t q inc xz
    have group := an_group w
    obtain ⟨_,ij⟩ := group.reversible.toProbeSum.total i j
    have zero := group.cancel (az_rotate w ti ij pj)
      (group.reversible.toProbeSum.zero group.origin t).2 am_refl
    have io := (ro_proper w pi sj ((ag_rows w am_refl am_refl zero).mp ij)).1
    exact pin (rw_exact pin (am_star_axis w (hs_laws w xy).2.2.1))
      (am_rev ((rc_add_zero w io).mp ti))
  rintro rfl
  exact ⟨⟨g,z,q,inc,xz⟩,fun _ _ _ _ h read => (bound _ _ _ _ h read).1⟩

#print axioms polar_minimum
#print axioms polar_least_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
