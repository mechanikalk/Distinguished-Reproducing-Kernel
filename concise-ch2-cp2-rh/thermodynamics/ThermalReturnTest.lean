import ThermalReturnRange
import ThermalColdInterval
import ThermalColdScale
import ThermalExcessGain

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

/-- Any single gain passed by a measured excess gives an
    attained, strictly larger squared radius. -/
theorem thermal_return_detect (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (half : am_mul Q e o r B e)
    {R' : X → Prop} (loop : PairPass Q e o K L R' R') (pa : ro_positive Q e o a)
    (test : ResolvesEnergy Q e o K L r s B R' a) :
    InsideRadii Q e o R' a := by
  obtain ⟨_,_,_,_,_,_,_,_,hx,read,by',ay,be⟩ := test
  obtain ⟨_,_,_,hit,pl,bz,_,lz,_⟩ := thermal_return_range w ee kc lp two three four six nine half loop hx read
  obtain ⟨_,_,ag,az,crit⟩ := thermal_excess_gain w pl lz a pa
  have yz := (an_group w).cancel by' bz am_refl
  have lt := crit.mp (ro_lt_rows w be (am_congr w ay az am_refl yz) am_refl)
  have eg := (thermal_excess_units w two three four six).2.2.1
  have at' := (ro_dilate w pa (am_one_right w (ad_axis w ag)) ag).mp eg
  exact thermal_inside_le w (thermal_weak (ro_trans w at' lt)) hit

/-- A radius exceeding the gain supplies, in the very same
    collection, an actual reading resolving both the energy
    difference and the cold entropy interval at this gain. -/
theorem thermal_return_joint (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (half : am_mul Q e o r B e)
    {R' : X → Prop} (loop : PairPass Q e o K L R' R') (pa : ro_positive Q e o a)
    (hit : InsideRadii Q e o R' a) :
    ∃ x m p T S E y b W R j A G N l u v, R' x ∧
      DiagonalEnergy Q e o K L r s x m p T S E ∧
      IntrinsicSum Q B y E ∧ ro_positive Q e o y ∧ am_mul Q e o a y b ∧ ro_less Q e o b e ∧
      ModeGeometry Q e o K L r s S W R p j A G N ∧
      EntropyBand Q e o A N l u ∧ IntrinsicSum Q A A u ∧
      ro_positive Q e o S ∧ ro_less Q e o S p ∧ ro_less Q e o p l ∧
      RadialLe Q e o l u ∧ am_mul Q e o a u v ∧ ro_less Q e o v e := by
  obtain ⟨cg,_,_,cg'⟩ := thermal_excess_units w two three four six
  obtain ⟨b,ag,_⟩ := am_total w (am_star_axis w (ro_self w pa.1)) g
  have scale : InsideRadii Q e o R' g := by
    obtain ⟨_,_,hx,_⟩ := hit
    exact thermal_inside_count w kc loop hx cg
  obtain ⟨x,_,hx,xx,ba⟩ := thermal_inside_product w kc loop hit scale pa.1 ag
  obtain ⟨m,p,T,S,E,read⟩ := thermal_return_reading w ee kc lp two three x
  obtain ⟨_,y,ml,_,pl,by',py,ly,mp,ps,grow⟩ :=
    thermal_return_range w ee kc lp two three four six nine half loop hx read
  have bm := ro_trans w ba (grow _ xx)
  obtain ⟨_,b',ag',ay,crit⟩ := thermal_excess_gain w pl ly a pa
  have be := crit.mpr (ro_lt_rows w (ro_trans w bm ml) (am_congr w ag ag' am_refl am_refl) am_refl)
  have full := read
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨W,R,j,A,G,N,_,cold,_⟩,_⟩ := read
  obtain ⟨l,u,band,aa,lo,lu,_⟩ := thermal_cold_interval w two three cold ps
  obtain ⟨t,cp,ut,sp⟩ := thermal_cold_scale w two three four cold ps aa
  obtain ⟨v,au,_⟩ := am_total w (ad_axis w ag) u
  obtain ⟨_,at',_⟩ := am_total w (ad_axis w ag) t
  obtain ⟨_,ac,_⟩ := am_total w (ad_axis w ag) c
  have dp := am_compose w ac cp at'
  have pp := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp ps) sp)
  have dm := ro_trans w ((ro_dilate w pa ac ag).mp cg') bm
  have te := (ro_dilate w pp (aq_comm w dp (ad_axis w (am_reverse w mp))) (am_reverse w mp)).mp dm
  exact ⟨x,m,p,T,S,E,y,b',W,R,j,A,G,N,l,u,v,hx,full,by',py,ay,be,cold,band,aa,
    ps,sp,lo,lu,au,ro_trans w ((ro_dilate w pa au at').mp ut) te⟩

/-- Every positive scalar gain has the same answer under the
    geometric test, the energy test and the joint test. -/
theorem thermal_return_test (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (half : am_mul Q e o r B e)
    {R' : X → Prop} (loop : PairPass Q e o K L R' R') (pa : ro_positive Q e o a) :
    (ResolvesEnergy Q e o K L r s B R' a ↔ InsideRadii Q e o R' a) ∧
    (ResolvesEnergy Q e o K L r s B R' a ↔ ∃ x m p T S E y b W R j A G N l u v, R' x ∧
      DiagonalEnergy Q e o K L r s x m p T S E ∧
      IntrinsicSum Q B y E ∧ ro_positive Q e o y ∧ am_mul Q e o a y b ∧ ro_less Q e o b e ∧
      ModeGeometry Q e o K L r s S W R p j A G N ∧
      EntropyBand Q e o A N l u ∧ IntrinsicSum Q A A u ∧
      ro_positive Q e o S ∧ ro_less Q e o S p ∧ ro_less Q e o p l ∧
      RadialLe Q e o l u ∧ am_mul Q e o a u v ∧ ro_less Q e o v e) := by
  have read := thermal_return_detect w ee kc lp two three four six nine half loop pa
  have joint := thermal_return_joint w ee kc lp two three four six nine half loop pa
  have project : (∃ x m p T S E y b W R j A G N l u v, R' x ∧
      DiagonalEnergy Q e o K L r s x m p T S E ∧
      IntrinsicSum Q B y E ∧ ro_positive Q e o y ∧ am_mul Q e o a y b ∧ ro_less Q e o b e ∧
      ModeGeometry Q e o K L r s S W R p j A G N ∧
      EntropyBand Q e o A N l u ∧ IntrinsicSum Q A A u ∧
      ro_positive Q e o S ∧ ro_less Q e o S p ∧ ro_less Q e o p l ∧
      RadialLe Q e o l u ∧ am_mul Q e o a u v ∧ ro_less Q e o v e) → ResolvesEnergy Q e o K L r s B R' a := by
    rintro ⟨x,m,p,T,S,E,y,b,_,_,_,_,_,_,_,_,_,hx,energy,by',_,ay,be,_⟩
    exact ⟨x,m,p,T,S,E,y,b,hx,energy,by',ay,be⟩
  exact ⟨⟨read,fun hit => project (joint hit)⟩,⟨fun pass => joint (read pass),project⟩⟩

#print axioms thermal_return_detect
#print axioms thermal_return_joint
#print axioms thermal_return_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
