import ThermalReturnTest
import ThermalReturnMove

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

/-- A gain that can be resolved remains resolvable after every
    positive passage. The witness in the next collection may be
    a different input even when no rows are kept explicitly. -/
theorem thermal_return_preserve (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (half : am_mul Q e o r B e)
    {R' V' : X → Prop} (run : PairPass Q e o K L R' V') (pa : ro_positive Q e o a)
    (test : ResolvesEnergy Q e o K L r s B R' a) :
    ResolvesEnergy Q e o K L r s B V' a := by
  obtain ⟨_,_,_,_,_,_,_,_,hx,read,bx,ax,be⟩ := test
  obtain ⟨y,n,q,T',S',E',vy,other,_,_,_,_,⟨z,_,bz⟩,le⟩ :=
    thermal_return_move w ee kc lp two three four six nine half run hx read
  obtain ⟨t,az,_⟩ := am_total w (ad_axis w ax) z
  have zx := (thermal_translate w bz bx).mpr le
  exact ⟨y,n,q,T',S',E',z,t,vy,other,bz,az,ro_trans w ((ro_dilate w pa az ax).mp zx) be⟩

/-- The energy precision tests determine the entire order of
    returning collections under inclusion, even for empty
    collections and on carriers with no cofinality theorem. -/
theorem thermal_return_order (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (half : am_mul Q e o r B e)
    {R' : X → Prop} (loop : PairPass Q e o K L R' R') {V' : X → Prop} (other : PairPass Q e o K L V' V') :
    (∀ z, R' z → V' z) ↔
    ∀ a, ro_positive Q e o a → ResolvesEnergy Q e o K L r s B R' a →
      ResolvesEnergy Q e o K L r s B V' a := by
  constructor
  · rintro incl _ _ ⟨x,m,p,T,S,E,y,b,hx,proof⟩
    exact ⟨x,m,p,T,S,E,y,b,incl x hx,proof⟩
  intro lift
  refine (thermal_pass_order w ee kc lp two loop other).mpr ?_
  intro x m hx xx
  obtain ⟨y,n,hy,yy,mn⟩ := thermal_pass_radii w kc loop x m hx xx
  obtain ⟨i,pi,mi⟩ := mn
  have pn := ro_rise w (ro_diag w xx) pi mi
  have inside := thermal_pass_radii w kc loop y n hy yy
  have pass := (thermal_return_test w ee kc lp two three four six nine half loop pn).1.mpr inside
  exact thermal_inside_le w (thermal_weak (show ro_less Q e o m n from ⟨i,pi,mi⟩))
    (thermal_return_detect w ee kc lp two three four six nine half other pn (lift n pn pass))

/-- Each contact in a returning collection is surpassed by the
    contact of a compact diagonal already in the collection. -/
theorem thermal_return_no_nearest (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {R' : X → Prop} (loop : PairPass Q e o K L R' R') :
    ∀ z p, ¬ NearestContact Q e o R' z p := by
  rintro z p ⟨⟨x,hx,xz⟩,zz,least⟩
  obtain ⟨_,xx,_⟩ := ap_total w x x
  obtain ⟨b,m,v,q,xb,bb,em,am',near,hit,_,mq⟩ := thermal_return_contact w ee kc lp xx
  have hb := ((thermal_pass_period w ee kc lp two R').mp loop b).mp (.inl ⟨x,x,hx,hx,xb⟩)
  have pm := (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp (ro_unit w)) em)
  obtain ⟨qp,tie⟩ := thermal_contact_floor w ee xx zz xz (thermal_weak am') pm mq
  obtain ⟨_,na,add⟩ := least b v q hb hit near.2.1
  have pq := (rc_add_zero w (thermal_gap_vanishes w add na qp am_refl)).mp add
  exact ro_strict w am' (tie pq)

#print axioms thermal_return_preserve
#print axioms thermal_return_order
#print axioms thermal_return_no_nearest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
