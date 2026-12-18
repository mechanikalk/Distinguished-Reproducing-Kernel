import RHBareBalance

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


/-- The universal balance needs no nondegeneracy test. The
    recovered columns e,f already witness a nonblank starting area. -/
theorem bare_sample (w : rw_marked Q e o f M D P) (loop : Q e e)
    (all : ∀ u v k l i j, ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t) :
    ContactArea Q x y p z := by
  obtain ⟨i,ei⟩ := back_total w true x y e
  obtain ⟨j,fj⟩ := back_total w true x y f
  have ui := (bare_column w loop).mpr ei
  have vj := (bare_column w loop).mpr fj
  exact ⟨e,f,e,f,i,j,e,e,ui,vj,(bare_basic w loop (wa_unit w)).mpr am_one_left,
    ⟨e,loop⟩,all e f e f i j ui vj⟩

/-- The two quantifier orders coincide, and the scalar formula
    is a consequence of the comparison calculation. -/
theorem bare_power (w : rw_marked Q e o f M D P) (loop : Q e e)
    (base : hs_pair Q e o true e x e y d) (cube : hs_cube Q e o d c) :
    (ContactArea Q x y p z ↔ am_mul Q e o c p z) ∧
    (ContactArea Q x y p z ↔ ∀ u v k l i j, ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t) := by
  have forward : ContactArea Q x y p z → am_mul Q e o c p z := bare_cancel w loop base cube
  have all : am_mul Q e o c p z → ∀ u v k l i j, ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t := bare_all w loop base cube
  exact ⟨⟨forward,fun m => bare_sample w loop (all m)⟩,
    ⟨fun hit => all (forward hit),bare_sample w loop⟩⟩

/-- Every pair and every input has a unique output row.
    This proof does not use either of the selected tables. -/
theorem bare_total (w : rw_marked Q e o f M D P) (loop : Q e e) (x y p : X) :
    ∃ a, ∀ z, ContactArea Q x y p z ↔ Contact.Row Q z a := by
  obtain ⟨d,base⟩ := hs_total w true am_unit am_unit x y
  obtain ⟨c,cube,rc⟩ := denominator_cube w (hs_axis w base)
  obtain ⟨a,pa,one⟩ := am_total w rc p
  exact ⟨a,fun z => (bare_power w loop base cube).1.trans
    ⟨one z,fun h => am_move w pa am_refl am_refl (am_rev h)⟩⟩

/-- The shifted cubic at every pair, with all readings and
    powers constructed on this frame. -/
theorem bare_cubic (w : rw_marked Q e o f M D P) (loop : Q e e) (x y : X) :
    (∃ r c, ap_value Q e o x y r ∧ ac_shift Q e o r c) ∧
    ∀ r c, ap_value Q e o x y r → ac_shift Q e o r c →
      ∀ p z, ContactArea Q x y p z ↔ am_mul Q e o c p z := by
  constructor
  · obtain ⟨a,xa,_⟩ := ap_total w x y
    obtain ⟨b,ab,_⟩ := ac_shift_total w xa.1
    exact ⟨a,b,xa,ab⟩
  rintro r c xr ⟨d,t,er,dd,dt⟩ p z
  have base : hs_pair Q e o true e x e y d := (hs_affine w).mpr ⟨r,r,xr,am_refl,er⟩
  exact (bare_power w loop base ⟨t,dd,dt⟩).1

#print axioms bare_sample
#print axioms bare_power
#print axioms bare_total
#print axioms bare_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
