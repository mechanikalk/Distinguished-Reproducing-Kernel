import RHBareLevel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- In the original units, any one area test gives exactly the
    same answer as all tests. The arithmetic is an interpretation
    of the point operation in any available frame. -/
theorem bare_formula (w : rw_marked Q e o f M D P) :
    (∀ x y p, ∃ a, ∀ z, ContactArea (ContactLevel Q) x y p z ↔ Contact.Row Q z a) ∧
    (∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ∀ u v k l i j, ContactColumn (ContactLevel Q) x y u i → ContactColumn (ContactLevel Q) x y v j →
      ∃ t, ContactMinor (ContactLevel Q) u v k l z t ∧ ContactMinor (ContactLevel Q) i j k l p t) ∧
    (∀ x y, ∃ r c, ap_value Q e o x y r ∧ ac_shift Q e o r c) ∧
    ∀ x y r c, ap_value Q e o x y r → ac_shift Q e o r c →
      ∀ p z, ContactArea (ContactLevel Q) x y p z ↔ am_mul Q e o c p z := by
  obtain ⟨loop,side⟩ := bare_level w
  obtain ⟨⟨_,v⟩,pair,shift,mul⟩ := bare_transfer w side
  have total (x y : X) : ∃ r c, ap_value Q e o x y r ∧ ac_shift Q e o r c := by
    obtain ⟨a,xa,_⟩ := ap_total w x y
    obtain ⟨b,ab,_⟩ := ac_shift_total w xa.1
    exact ⟨a,b,xa,ab⟩
  have formula (x y r c : X) (xr : ap_value Q e o x y r) (rc : ac_shift Q e o r c)
      (p z : X) : ContactArea (ContactLevel Q) x y p z ↔ am_mul Q e o c p z :=
    ((bare_cubic v loop x y).2 r c (pair _ _ _ xr) (shift _ _ rc) p z).trans
      (mul c p z).symm
  refine ⟨?_,?_,total,formula⟩
  · intro x y p
    obtain ⟨r,c,xr,rc⟩ := total x y
    obtain ⟨a,pa⟩ := bare_total v loop x y p
    have pz := (formula x y r c xr rc p a).mp ((pa a).mpr am_refl)
    exact ⟨a,fun z => (formula x y r c xr rc p z).trans
      ⟨fun h => am_congr w h pz am_refl am_refl,fun h => am_move w pz am_refl am_refl (am_rev h)⟩⟩
  intro x y p z
  obtain ⟨d,base⟩ := hs_total v true am_unit am_unit x y
  obtain ⟨c,cube,_⟩ := denominator_cube v (hs_axis v base)
  exact (bare_power v loop base cube).2

/-- Derive the geometric rule, totality and the cubic formula
    directly from the formal datum before comparison with any
    kernel table or solution. -/
theorem bare_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o, Origin Q o ∧ DistinctAxis Q e ∧ ContactLevel Q e e ∧
    (∀ x y p, ∃ a, ∀ z, ContactArea (ContactLevel Q) x y p z ↔ Contact.Row Q z a) ∧
    (∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ∀ u v k l i j, ContactColumn (ContactLevel Q) x y u i → ContactColumn (ContactLevel Q) x y v j →
      ∃ t, ContactMinor (ContactLevel Q) u v k l z t ∧ ContactMinor (ContactLevel Q) i j k l p t) ∧
    (∀ x y, ∃ r c, ap_value Q e o x y r ∧ ac_shift Q e o r c) ∧
    ∀ x y r c, ap_value Q e o x y r → ac_shift Q e o r c →
      ∀ p z, ContactArea (ContactLevel Q) x y p z ↔ am_mul Q e o c p z := by
  obtain ⟨e,⟨o,f,M,D,P,w⟩,pin⟩ := rw_comparison.mp (op_prior.mpr h)
  exact ⟨e,o,ra_origin w,pin,(bare_level w).1,bare_formula w⟩

#print axioms bare_formula
#print axioms bare_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
