import ThermalReturnOrder
import ThermalPassGreatest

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

/-- Full scalar precision singles out exactly one returning
    collection. Existence uses the recovered supply of large rows.
    Full precision is a conclusion for that collection. -/
theorem thermal_return_greatest (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (half : am_mul Q e o r B e) :
    let F := PairedOutputs Q e o K L
    let G' := fun z => ∃ W' : X → Prop, W' z ∧ ∀ a, W' a → F W' a
    PairPass Q e o K L G' G' ∧ (∀ a, ro_positive Q e o a → ResolvesEnergy Q e o K L r s B G' a) ∧
    ∀ R', PairPass Q e o K L R' R' →
      ((∀ z, R' z ↔ G' z) ↔ ∀ a, ro_positive Q e o a → ResolvesEnergy Q e o K L r s B R' a) := by
  intro F G'
  obtain ⟨fixed,rich,_⟩ := thermal_pass_greatest w ee kc lp
  have loop := thermal_pass_step fixed
  have all : ∀ a, ro_positive Q e o a → ResolvesEnergy Q e o K L r s B G' a :=
    fun a pa => (thermal_return_test w ee kc lp two three four six nine half loop pa).1.mpr (rich a pa.1)
  refine ⟨loop,all,?_⟩
  intro R' other
  have up := thermal_return_order w ee kc lp two three four six nine half other loop
  have down := thermal_return_order w ee kc lp two three four six nine half loop other
  refine ⟨fun same a pa => down.mp (fun z => (same z).mpr) a pa (all a pa),?_⟩
  intro full z
  exact ⟨up.mpr (fun a pa _ => all a pa) z,down.mpr (fun a pa _ => full a pa) z⟩

/-- After any finite positive passage a returning collection has
    exactly its old rows. In particular it cannot restart at the unit,
    attain a greatest radius or have a nearest contact. -/
theorem thermal_return_no_restart (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) {R' : X → Prop} (loop : PairPass Q e o K L R' R')
    {V' : X → Prop} (run : PairPass Q e o K L R' V') :
    (∀ z, V' z ↔ R' z) ∧ (∀ x m, ¬ RadiusPeak Q e o V' x m) ∧
    (∀ z p, ¬ NearestContact Q e o V' z p) ∧ ¬ (∀ z, V' z ↔ SameRow Q e z) := by
  have fixed := (thermal_pass_period w ee kc lp two R').mp loop
  have same := thermal_pass_fixed fixed run
  have self : PairPass Q e o K L V' V' := by
    apply thermal_pass_step
    intro z
    exact Iff.trans
      ⟨thermal_pair_map Q e o K L (fun y => (same y).mp) z,
       thermal_pair_map Q e o K L (fun y => (same y).mpr) z⟩ ((fixed z).trans (same z).symm)
  obtain ⟨top,_,_⟩ := thermal_diagonal_closed w ee kc lp two (U':=V')
    (fun y d vy yd => ((thermal_pass_period w ee kc lp two V').mp self d).mp (.inl ⟨y,y,vy,vy,yd⟩))
  refine ⟨same,top,thermal_return_no_nearest w ee kc lp two self,?_⟩
  intro unit
  obtain ⟨y,_,vy,yy,lt⟩ := thermal_pass_radii w kc self e e ((unit e).mpr am_refl) (ap_scalar w am_unit)
  have ey := (unit y).mp vy
  exact ro_strict w lt (ap_unique w (ap_compat w (ap_scalar w am_unit) ey ey am_refl) yy)

#print axioms thermal_return_greatest
#print axioms thermal_return_no_restart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
