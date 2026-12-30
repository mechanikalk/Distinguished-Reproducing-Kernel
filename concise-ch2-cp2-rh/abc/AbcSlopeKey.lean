import AbcSlopeLoss
import AbcSlopePosition
import AbcSlopeRepeats

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Use exactly the strict comparison from the exceptional-height
    problem. Fix the three remaining factors after one visit to each
    prime image. No height bound or limit on multiplicities is imposed. -/
def AbcSlopeException (Q : X → X → Prop) (e o k l x y z a b c : X) : Prop :=
  ∃ n r u v, AbcPoint Q e o a b c n r ∧
    AbcRepeatLeg Q e o a x ∧ AbcRepeatLeg Q e o b y ∧ AbcRepeatLeg Q e o c z ∧
    rpow_at Q e o r l u ∧ rpow_at Q e o c k v ∧ Smaller Q e o u v

/-- A digit position for the first radical power in the base
    supplied by the third remaining factor. -/
def AbcSlopeKey (Q : X → X → Prop) (e o k l x y z a b g : X) : Prop :=
  ∃ A R T F U V, rc_count Q e o A ∧ rc_count Q e o R ∧
    am_mul Q e o A x a ∧ am_mul Q e o R y b ∧ am_mul Q e o A R T ∧
    rpow_at Q e o A l F ∧ rpow_at Q e o T l U ∧ rpow_at Q e o z k V ∧
    Smaller Q e o U V ∧ Smaller Q e o e z ∧ AbcDigits Q e o z F g

/-- Write a = Ax, b = Ry and c = Ez. The height comparison
    forces (AR)^(k+1) < z^k. In particular z is a valid base and
    the leading position of A^(k+1) lies strictly below k. -/
theorem abc_slope_key (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (hit : AbcSlopeException Q e o k l x y z a b c) :
    ∃ g, rc_count Q e o g ∧ Smaller Q e o g k ∧ AbcSlopeKey Q e o k l x y z a b g := by
  obtain ⟨_,_,_,_,point,⟨_,A,ra,Ax⟩,⟨_,R,rb,Ry⟩,⟨hz,E,rc,Ez⟩,rl,ck,ex⟩ := hit
  have nc := (abc_positive w point).2.1
  have nA : ¬ SameRow Q A o := fun ao => point.2.2.1 ((am_zero w Ax).mpr (.inl ao))
  have nR : ¬ SameRow Q R o := fun ro => point.2.2.2.1 ((am_zero w Ry).mpr (.inl ro))
  have nE : ¬ SameRow Q E o := fun eo => nc ((am_zero w Ez).mpr (.inl eo))
  have nz : ¬ SameRow Q z o := fun zo => nc ((am_zero w Ez).mpr (.inr zo))
  obtain ⟨T,AR,TE⟩ := abc_split_radical w point ra rb rc
  have hT := count_mul w ra.1 rb.1 AR
  have nT := aq_live w AR nA nR
  obtain ⟨F,Al,_⟩ := abc_power w ra.1 nA (rpow_count rl)
  obtain ⟨U,Tl,_⟩ := abc_power w hT nT (rpow_count rl)
  obtain ⟨V,zk,_⟩ := abc_power w hz nz (rpow_count ck)
  have UV := abc_slope_loss w hT nT rc.1 nE hz TE Ez kl rl ck ex Tl zk
  obtain ⟨ez,g,hg,gk,digits⟩ := abc_slope_position w hz nz ra.1 nA rb.1 nR AR Al Tl zk UV
  exact ⟨g,hg,gk,A,R,T,F,U,V,ra.1,rb.1,Ax,Ry,AR,Al,Tl,zk,UV,ez,digits⟩

#print axioms AbcSlopeException
#print axioms AbcSlopeKey
#print axioms abc_slope_key
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
