import BCeBalance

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Obtain the observations before testing their sum. -/
theorem bce_supply (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (list : BCeList Q e o r k F) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ a s v z t, BARead Q e o A B p F a s ∧ BGdJump Q e o (BOTotal Q e o G) p v ∧
      IntrinsicSum Q a v z ∧ IntrinsicSum Q p i t := by
  have hA := be_integer w ar
  have hB := be_integer w br
  have law := bu_reading w hA hB mask
  have data := (bo_layer w law.1 path).2
  obtain ⟨_,⟨m,c,u,pp,all,_⟩,_⟩ := (law.2.1 p hp).1
  obtain ⟨_,a,s,_,_,rest,_⟩ := bce_split w hA hB hp hr wide list pp all
  obtain ⟨v,gv⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨z,av⟩ := (an_group w).reversible.toProbeSum.total a v
  obtain ⟨t,pi⟩ := (an_group w).reversible.toProbeSum.total p i
  exact ⟨a,s,v,z,t,rest,(bgd_jump w data hp gv).mpr am_refl,av,pi⟩

/-- At one and the same prime a single equality tests every proposed
    pair. Neither the list nor the depth has to be fixed before p. -/
theorem bce_fit (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h) (wide : BCeWide Q e o r p)
    (list : BCeList Q e o r k F) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BCeFit Q e o A B p i k F (BOTotal Q e o G) ↔ ∀ x y, F x y → BUPoint Q e o A B x y := by
  constructor
  · rintro ⟨a,s,v,z,t,read,jump,av,pi,zk⟩
    obtain ⟨_,b,_,_,_,balance,zero⟩ := bce_read w hr ar br mask hp ph wide list path read jump av pi
    exact zero.mp ((an_group w).cancel ((balance t).mp zk)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2 am_refl)
  intro pts
  obtain ⟨a,s,v,z,t,read,jump,av,pi⟩ := bce_supply w hr ar br mask hp wide list path
  obtain ⟨_,b,_,_,_,balance,zero⟩ := bce_read w hr ar br mask hp ph wide list path read jump av pi
  exact ⟨a,s,v,z,t,read,jump,av,pi,(balance t).mpr ((rc_add_zero w (zero.mpr pts)).mpr am_refl)⟩

#print axioms bce_supply
#print axioms bce_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
