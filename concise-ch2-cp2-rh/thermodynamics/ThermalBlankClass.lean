import ThermalContactSplit
import ThermalBlankShell
import ThermalNearestContact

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

/-- The three counts of distinguishable blank rows separate three
    disjoint alternatives in the scalar order. -/
theorem thermal_blank_cases (w : rw_marked Q e o f M D P) {V' : X → Prop}
    (nq : ro_real_square Q e o q) (nt : ro_real_square Q e o t)
    (low : ro_less Q e o q t → ¬ ∃ z, BlankOn Q e o L V' q z)
    (tie : SameRow Q q t → SingleBlank Q e o L V' q)
    (high : ro_less Q e o t q → SplitBlank Q e o L V' q) :
    ((¬ ∃ z, BlankOn Q e o L V' q z) ↔ ro_less Q e o q t) ∧
    (SingleBlank Q e o L V' q ↔ SameRow Q q t) ∧
    (SplitBlank Q e o L V' q ↔ ro_less Q e o t q) := by
  have cases := ro_total w (ro_self w nq) (ro_self w nt)
  refine ⟨⟨?_,low⟩,⟨?_,tie⟩,⟨?_,high⟩⟩
  · intro none
    rcases cases with eq|lt|gt
    · obtain ⟨z,hz,_⟩ := tie eq
      exact False.elim (none ⟨z,hz⟩)
    · exact lt
    obtain ⟨z,_,hz,_⟩ := high gt
    exact False.elim (none ⟨z,hz⟩)
  · intro one
    rcases cases with eq|lt|gt
    · exact eq
    · obtain ⟨z,hz,_⟩ := one
      exact False.elim (low lt ⟨z,hz⟩)
    exact False.elim (thermal_blank_disjoint one (high gt))
  intro many
  rcases cases with eq|lt|gt
  · exact False.elim (thermal_blank_disjoint (tie eq) many)
  · obtain ⟨z,_,hz,_⟩ := many
    exact False.elim (low lt ⟨z,hz⟩)
  exact gt

/-- Count actual blank rows on each shell. The test itself does not
    compare radii or search for an extremum. -/
theorem thermal_blank_class (w : rw_marked Q e o f M D P) (ee : Q e e)
    {V' : X → Prop} (test : ∀ x y, L x y o ↔ Q x y)
    (two : IntrinsicSum Q e e r) (vd : V' d) (du : am_mul Q e o d u e)
    (au : am_star Q e o u u) (uu : am_mul Q e o u u p)
    (near : NearestContact Q e o V' u p)
    (only : ∀ z a, NearestContact Q e o V' z a → SameRow Q z u ∧ SameRow Q a p)
    (first : RadialCell Q e o x t p) (cell : RadialCell Q e o h q a) :
    ((¬ ∃ z, BlankOn Q e o L V' q z) ↔ ro_less Q e o q t) ∧
    (SingleBlank Q e o L V' q ↔ SameRow Q q t) ∧
    (SplitBlank Q e o L V' q ↔ ro_less Q e o t q) := by
  apply thermal_blank_cases w (thermal_cell_read w cell).2.1 (thermal_cell_read w first).2.1
  · rintro lt ⟨z,⟨read,y,vy,blank⟩⟩
    have le := near.2.2 y z a vy ((test y z).mp blank) (thermal_blank_point w cell read)
    exact ro_strict w (thermal_le_lt w le ((thermal_cell_order w cell first).1.mpr lt)) am_refl
  · intro eq
    have ap := (thermal_cell_order w cell first).2.mpr eq
    obtain ⟨⟨y,vy,yu⟩,diag,least⟩ := near
    have ua := ap_compat w diag am_refl am_refl (am_rev ap)
    refine ⟨u,⟨thermal_blank_read w cell ua,y,vy,(test y u).mpr yu⟩,?_⟩
    rintro z ⟨read,i,vi,blank⟩
    have zp := ap_compat w (thermal_blank_point w cell read) am_refl am_refl ap
    exact (only z p ⟨⟨i,vi,(test i z).mp blank⟩,zp,least⟩).1
  intro gt
  obtain ⟨y,z,dy,dz,yy,zz,ne⟩ := thermal_contact_split w ee two du au uu
    ((thermal_cell_order w first cell).1.mpr gt)
  exact ⟨y,z,⟨thermal_blank_read w cell yy,d,vd,(test d y).mpr dy⟩,
    ⟨thermal_blank_read w cell zz,d,vd,(test d z).mpr dz⟩,ne⟩

#print axioms thermal_blank_cases
#print axioms thermal_blank_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
