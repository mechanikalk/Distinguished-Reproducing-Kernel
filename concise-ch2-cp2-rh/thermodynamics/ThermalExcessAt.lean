import ThermalExcessGrid
import ThermalExcessContract
import ThermalExcessGain
import ThermalExcessTemperature
import ThermalExcessOrientation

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

/-- Read the excess from an emitted product and from positive
    finite counts on every fitting grid. The same report admits
    strictly finer energy precision at actual later counts. -/
theorem thermal_excess_at (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (gg : am_mul Q e o g g H) (half : am_mul Q e o r B e)
    (ni : ¬ SameRow Q i o) (energy : WeightedEnergy Q e o K L r s k i T S E) :
    ∃ m p F G a b A N U V z l j x y h n X₁ B₁ Z₁ X₂ B₂ Z₂ Z,
      rc_count Q e o m ∧ ¬ SameRow Q m o ∧ RadialLe Q e o i m ∧ am_mul Q e o m p e ∧
      CoupledModes Q e o K L r s m p T S F G a b A N U V ∧
      (∃ A' N', ContactModes Q e o K L r s i S p A' N') ∧
      am_mul Q e o s F z ∧ IntrinsicSum Q z c l ∧
      ro_less Q e o m l ∧ rc_count Q e o j ∧ ro_less Q e o l j ∧
      IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧ am_mul Q e o l x g ∧
      am_mul Q e o r x y ∧ (∃ t, am_mul Q e o H Z t ∧ am_mul Q e o s t y) ∧
      IntrinsicSum Q m e h ∧ IntrinsicSum Q h h n ∧ am_mul Q e o n T m ∧ am_mul Q e o n S e ∧
      ModeReading Q e o K L n m X₁ B₁ Z₁ ∧ ModeReading Q e o K L n e X₂ B₂ Z₂ ∧
      am_mul Q e o Z₁ Z₂ Z ∧ ro_positive Q e o Z ∧
      (∃ v, EmittedProduct Q e o K L n m e
        (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v ∧
        ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
      (∀ t, (∀ v, EmittedProduct Q e o K L n m e
        (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v → RadialLe Q e o v t) ↔
        RadialLe Q e o Z t) ∧
      ro_less Q e o B E ∧ (¬ SameRow Q E B) ∧
      (∀ t u, IntrinsicSum Q T T t → IntrinsicSum Q S S u →
        ro_positive Q e o u ∧ RadialLe Q e o u t ∧ ro_less Q e o t e) ∧
      (∃ t u P' C' h' j', IntrinsicSum Q T T t ∧ IntrinsicSum Q S S u ∧
        IntrinsicSum Q t u e ∧ am_mul Q e o t u P' ∧ am_mul Q e o F P' e ∧
        am_mul Q e o c P' C' ∧ IntrinsicSum Q s C' h' ∧ am_mul Q e o g P' j' ∧
        am_mul Q e o h' x j' ∧ ∀ y', am_mul Q e o h' y' j' ↔ SameRow Q y' x) ∧
      (∀ a, ro_positive Q e o a →
        ∃ b v, am_mul Q e o a g b ∧ am_mul Q e o a x v ∧
          (ro_less Q e o v e ↔ ro_less Q e o b l)) ∧
      (∀ a, rc_count Q e o a → ¬ SameRow Q a o →
        ∃ n, rc_count Q e o n ∧ ro_less Q e o i n ∧
          ∀ j, rc_count Q e o j → RadialLe Q e o n j →
            (∃ T' S' E', WeightedEnergy Q e o K L r s k j T' S' E') ∧
            ∀ T' S' E', WeightedEnergy Q e o K L r s k j T' S' E' →
              ∃ y v, IntrinsicSum Q B y E' ∧ ro_positive Q e o y ∧
                am_mul Q e o a y v ∧ ro_less Q e o v x) ∧
      ∃ q t a' b' y' u i', IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t ∧
        IntrinsicSum Q a' i' q ∧ IntrinsicSum Q b' u t ∧ am_mul Q e o u m i' ∧
        IntrinsicSum Q y' u e ∧ ro_positive Q e o u ∧
        SpanReach Q e o y' b' ∧ SpanReach Q e o y' t ∧
        ∀ v w', IntrinsicSum Q v w' e → ro_positive Q e o w' →
          SpanReach Q e o v b' → SpanReach Q e o v t →
          ∃ C₁ C₂ G₁ G₂ D J, IntrinsicSum Q q C₁ e ∧ IntrinsicSum Q a' C₂ e ∧
            IntrinsicSum Q t G₁ e ∧ IntrinsicSum Q b' G₂ e ∧
            WindowBox Q e o v w' C₁ C₂ G₁ G₂ D ∧ WindowBox Q e o v w' i' i' u u J ∧
            rc_count Q e o D ∧ ro_positive Q e o D ∧ rc_count Q e o J ∧ ro_positive Q e o J ∧
            am_mul Q e o D Z J ∧
            ∀ D' J', WindowBox Q e o v w' C₁ C₂ G₁ G₂ D' → WindowBox Q e o v w' i' i' u u J' →
              ∀ W, (∃ f' h' a'' b'', am_mul Q e o r W f' ∧ am_mul Q e o D' f' h' ∧
                am_mul Q e o H J' a'' ∧ am_mul Q e o s a'' b'' ∧ IntrinsicSum Q D' b'' h') ↔ SameRow Q W E := by
  obtain ⟨m,p,F,G,a,b,A,N,U,V,z,l,j,x,y,h,n,X₁,B₁,Z₁,X₂,B₂,Z₂,Z,cm,nm,im,mp,pair,
    contact,sf,zc,ml,cj,lj,bx,px,lx,rx,scale,mh,hh,tm,se,first,last,prod,pz,sample,sup⟩ :=
    thermal_excess_core w ee kc lp two three five four six nine gg half ni energy
  have be : ro_less Q e o B E := ⟨x,px,bx⟩
  have pl := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp ⟨roc_nonnegative w cm,nm⟩) ml)
  exact ⟨m,p,F,G,a,b,A,N,U,V,z,l,j,x,y,h,n,X₁,B₁,Z₁,X₂,B₂,Z₂,Z,cm,nm,im,mp,pair,
    contact,sf,zc,ml,cj,lj,bx,px,lx,rx,scale,mh,hh,tm,se,first,last,prod,pz,sample,sup,
    be,fun eq => ro_strict w be (am_rev eq),
    thermal_excess_order w two three four cm nm mp pair,
    thermal_excess_temperature w two three four six mp pair sf zc lx,
    thermal_excess_gain w pl lx,
    thermal_excess_contract w ee kc lp two three five four six nine gg half ni energy bx,
    thermal_excess_grid w kc lp two three five six half cm nm mp pair bx rx scale
      mh hh tm se first last prod⟩

#print axioms thermal_excess_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
