import ThermalRawFour
import ThermalPairOrder
import ThermalCoupledEnergy

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Both matched channel products, both squared-radius sums and
    the combined displacement and diagonal grow, for arbitrary
    ordered positive count radii with the complementary readings. -/
theorem thermal_coupled_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {T' S' t' u' F' G' a' b' A' N' U' V' : X}
    (cm : rc_count Q e o m) (cn : rc_count Q e o n)
    (nm : ¬ SameRow Q m o) (mn : ro_less Q e o m n)
    (mp : am_mul Q e o m p e) (nv : am_mul Q e o n v e)
    (tt : IntrinsicSum Q T T t) (ss : IntrinsicSum Q S S u) (tu : IntrinsicSum Q t u e)
    (tt' : IntrinsicSum Q T' T' t') (ss' : IntrinsicSum Q S' S' u') (tu' : IntrinsicSum Q t' u' e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V)
    (later : CoupledModes Q e o K L r s n v T' S' F' G' a' b' A' N' U' V') :
    ro_less Q e o F F' ∧ ro_less Q e o G G' ∧
    ro_less Q e o a a' ∧ ro_less Q e o b b' ∧
    ro_less Q e o A A' ∧ ro_less Q e o N N' := by
  obtain ⟨ma,ab,ra,fg,pf,pg,_,_,_,⟨x,z,rb,sx,cg⟩,_,_,_,_,_,fi,gj,ci,sh,dj⟩ :=
    thermal_coupled_products w two three four nine mp tt ss tu pair
  obtain ⟨nb,ab',ra',fg',_,pg',_,_,_,⟨y,h,rb',sy,cg'⟩,_,_,_,_,_,fi',gj',ci',sh',dj'⟩ :=
    thermal_coupled_products w two three four nine nv tt' ss' tu' later
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  have pn := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pm) mn)
  have an := (thermal_reciprocal_sum w cm nm mp ma).2.2 n cn mn
  have aa := thermal_le_lt w an ⟨v,inverse_positive w pn nv,nb⟩
  have ff := (thermal_translate w ra ra').mp aa
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have pc := ro_times w pr pr four
  have gg := thermal_pair_order_transfer w pc (ro_times w ps ps nine) pf pg' ff
    fi gj ci sh dj fi' gj' ci' sh' dj'
  have xy := (ro_dilate w ps sx sy).mpr ((ro_dilate w pc cg cg').mp gg)
  have bb := (thermal_translate w rb rb').mpr xy
  exact ⟨ff,gg,aa,bb,thermal_add_lt w aa bb ab ab',
    thermal_positive_product_lt w pf pg ff gg fg fg'⟩

/-- There is a single positive energy increment. The raw and
    normalized sums have the same increment because they differ
    by precisely one unit at both ends. -/
theorem thermal_coupled_change (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {T' S' t' u' F' G' a' b' A' N' U' V' : X}
    (cm : rc_count Q e o m) (cn : rc_count Q e o n)
    (nm : ¬ SameRow Q m o) (mn : ro_less Q e o m n)
    (mp : am_mul Q e o m p e) (nv : am_mul Q e o n v e)
    (tt : IntrinsicSum Q T T t) (ss : IntrinsicSum Q S S u) (tu : IntrinsicSum Q t u e)
    (tt' : IntrinsicSum Q T' T' t') (ss' : IntrinsicSum Q S' S' u') (tu' : IntrinsicSum Q t' u' e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V)
    (later : CoupledModes Q e o K L r s n v T' S' F' G' a' b' A' N' U' V') :
    IntrinsicSum Q e U V ∧ IntrinsicSum Q e U' V' ∧
    ∃ g, ro_positive Q e o g ∧ IntrinsicSum Q U g U' ∧ IntrinsicSum Q V g V' := by
  obtain ⟨_,_,_,bb,aa,_⟩ := thermal_coupled_order w two three four nine cm cn nm mn mp nv tt ss tu tt' ss' tu' pair later
  obtain ⟨shift,_,_,ra,ab,cv⟩ := thermal_coupled_energy w two three four tt ss tu pair
  obtain ⟨shift',_,_,ra',ab',cv'⟩ := thermal_coupled_energy w two three four tt' ss' tu' later
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have lt := thermal_add_lt w ((ro_dilate w pr ra ra').mp aa) bb ab ab'
  obtain ⟨g,pg,rise⟩ := (ro_dilate w (ro_times w pr pr four) cv cv').mpr lt
  exact ⟨shift,shift',g,pg,an_swap w (az_difference w rise shift' shift),rise⟩

#print axioms thermal_coupled_order
#print axioms thermal_coupled_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
