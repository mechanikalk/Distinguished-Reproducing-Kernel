import HJParity
import HJDouble
import HOReturn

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

/-- The whole prime trace is the scalar difference q − h². The prime
    calculation and the operator calculation meet only here. -/
theorem hj_compare (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (ih : am_mul Q e o i h d) (hh : am_mul Q e o h h a) :
    (∀ t, ProbeTrace Q e o K L i d p t ↔ IntrinsicSum Q a t q) ∧
    (ProbeTrace Q e o K L i d p o ↔ ∃ U V, HOEigen Q e o K L p h U V) := by
  obtain ⟨z,az,_⟩ := (an_group w).inverse a
  obtain ⟨_,em,ii⟩ := id hi
  have dd := aq_quad w ii hh ih ih (sign_mul w em az)
  have norm : NormAt Q e o p n := ⟨r,pr,pn⟩
  have law : ∀ t, ProbeTrace Q e o K L i d p t ↔ IntrinsicSum Q a t q := by
    intro t
    refine (hj_trace w k' l' hi hp norm dd en).trans ⟨?_,?_⟩
    · exact fun qz => an_swap w (ro_back w qz (an_swap w az))
    exact fun at' => ro_back w (an_swap w at') az
  refine ⟨law,(law o).trans (Iff.trans ?_ (ho_live w k' l' pr pn en).symm)⟩
  constructor
  · exact fun ao => am_move w hh am_refl am_refl ((rc_add_zero w am_refl).mp ao)
  exact fun hq => (rc_add_zero w am_refl).mpr (am_congr w hh hq am_refl am_refl)

/-- The same eigenstate selects exactly the odd powers at this displacement.
    Return values at the even powers come directly from the prime norm. -/
theorem hj_pattern (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (ih : am_mul Q e o i h d) (ev : ∃ U V, HOEigen Q e o K L p h U V) :
    (∀ a x, rpow_at Q e o p a x → (ProbeTrace Q e o K L i d x o ↔
      ∃ k b, rc_count Q e o k ∧ IntrinsicSum Q k k b ∧ IntrinsicSum Q b e a)) ∧
    ∀ u a x, IntrinsicSum Q n u o → rpow_at Q e o p a x →
      ∃ y m r t, am_mul Q e o x x y ∧ am_mul Q e o p y m ∧
        rpow_at Q e o u a r ∧ IntrinsicSum Q r r t ∧ ¬ SameRow Q t o ∧
        ProbeTrace Q e o K L i d y t ∧ ProbeTrace Q e o K L i d m o := by
  have hh := (ho_live w k' l' pr pn en).mp ev
  have lead := (hj_compare w k' l' hi hp pr pn en ih hh).2.mpr ev
  obtain ⟨z,qz,_⟩ := (an_group w).inverse q
  obtain ⟨_,em,ii⟩ := id hi
  have dd := aq_quad w ii hh ih ih (sign_mul w em qz)
  have norm : NormAt Q e o p n := ⟨r,pr,pn⟩
  exact ⟨fun _ _ => hj_odd w k' l' hi hp norm dd lead,
    fun _ _ _ => hj_cycle w k' l' hi hp norm dd lead⟩

#print axioms hj_compare
#print axioms hj_pattern
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
