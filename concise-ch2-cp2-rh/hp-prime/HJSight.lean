import HJWitness
import RHIncidenceReturn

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

/-- Compare the independent parity result with the old visible-join test.
    The same prime, displacement and endpoint occur on both sides. -/
theorem hj_sight (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (ih : am_mul Q e o i h d) (ev : ∃ U V, HOEigen Q e o K L p h U V)
    (pow : rpow_at Q e o p a x) :
    (∃ T, WeakString Q e o K L i d x T ∧ JoinedMode Q e o T) ↔
      ∃ k b, rc_count Q e o k ∧ IntrinsicSum Q k k b ∧ IntrinsicSum Q b e a := by
  have hh := (ho_live w k' l' pr pn en).mp ev
  have rd := am_closed w ih (ad_axis w hh)
  have odd := (hj_pattern w k' l' hi hp pr pn en ih ev).1 a x pow
  refine (incidence_probe_iff (q:=x) w hi k' l' rd).symm.trans (Iff.trans ?_ odd)
  constructor
  · rintro ⟨t,⟨u,H,v,g,walk,ug⟩,blank⟩
    exact ⟨u,H,v,g,walk,(ag_rows w am_refl am_refl blank).mp ug⟩
  exact fun blank => ⟨o,blank,am_refl⟩

#print axioms hj_sight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
