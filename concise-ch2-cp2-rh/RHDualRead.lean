import RHMeasuredMinor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d g h k l m n p q r x z : X}

/-- Recover two scalars by taking the half-difference and half-sum
    of the two measured minors, using only the recovered addition. -/
def DualRead (Q : X → X → Prop) (e o p q d z : X) : Prop :=
  ∃ a b i j, RadialGram Q e o true p q a ∧ RadialGram Q e o false p q b ∧
    IntrinsicSum Q d d i ∧ IntrinsicSum Q b i a ∧
    IntrinsicSum Q z z j ∧ IntrinsicSum Q a b j

/-- The compact face always admits a reading. Wherever the other face
    admits one too, the recovered values are the squared distance of
    the pair and its Gram determinant. -/
theorem dual_read_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pp : ap_value Q e o p p n) (qq : ap_value Q e o q q m)
    (pq : ap_value Q e o p q a) (qp : ap_value Q e o q p b)
    (nm : am_mul Q e o n m g) (ab : am_mul Q e o a b h)
    (area : IntrinsicSum Q h z g) (qx : IntrinsicSum Q q x p) (xd : ap_value Q e o x x d) :
    DualRead Q e o p q k l ↔ (∃ i j, hs_read Q e o false e p e q i j) ∧ k=d ∧ l=z := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨u,neg,_⟩ := group.inverse d
  obtain ⟨s,plus⟩ := total z d
  obtain ⟨t,minus⟩ := total z u
  obtain ⟨i,dd⟩ := total d d
  obtain ⟨j,zz⟩ := total z z
  obtain ⟨ti,st⟩ := two_minors w plus neg minus dd zz
  have positive : ∀ y, RadialGram Q e o true p q y ↔
      (∃ i j, hs_read Q e o true e p e q i j) ∧ y=s :=
    fun _ => measured_minor w pin pp qq pq qp nm ab area qx xd
      (show hs_sign Q o true d d from am_refl) plus
  have negative : ∀ y, RadialGram Q e o false p q y ↔
      (∃ i j, hs_read Q e o false e p e q i j) ∧ y=t :=
    fun _ => measured_minor w pin pp qq pq qp nm ab area qx xd
      (show hs_sign Q o false d u from neg) minus
  constructor
  · rintro ⟨c,v,_,_,first,second,kk,sub,ll,add⟩
    have cs := ((positive c).mp first).2
    obtain ⟨dom,vt⟩ := (negative v).mp second
    subst c v
    have rz := az_diff_axis w (am_closed w ab qp.1) (am_closed w nm qq.1) area
    exact ⟨dom,pin (rw_exact pin xd.1) (ri_half_unique w kk dd (group.cancel sub ti am_refl)),
      pin (rw_exact pin rz) (ri_half_unique w ll zz (group.single add st))⟩
  rintro ⟨dom,rfl,rfl⟩
  exact ⟨s,t,i,j,(positive s).mpr ⟨hs_affine_compact w p q,rfl⟩,
    (negative t).mpr ⟨dom,rfl⟩,dd,ti,zz,st⟩

/-- Normalizing the area term by the product of the two diagonal
    readings gives exactly the existing spread. -/
theorem dual_spread (w : rw_marked Q e o f M D P)
    (pp : ap_value Q e o p p n) (qq : ap_value Q e o q q m)
    (pq : ap_value Q e o p q a) (qp : ap_value Q e o q p b)
    (nm : am_mul Q e o n m g) (ab : am_mul Q e o a b h)
    (area : IntrinsicSum Q h z g) (live : ¬ SameRow Q g o) :
    (∃ t, aq_read Q e o p q r t) ↔ am_mul Q e o r g z := by
  apply (aq_spread w pp qq pq qp nm ab).trans
  constructor
  · rintro ⟨_,_,mul,sum⟩
    exact am_move w mul am_refl am_refl ((an_group w).cancel (an_swap w sum) area am_refl)
  exact fun mul => ⟨live,z,mul,an_swap w area⟩

#print axioms dual_read_iff
#print axioms dual_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
