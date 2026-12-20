import ThermalLabelReadback
import ThermalRetentionExample
import ThermalContactStep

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

/-- The contact cell supplies the two labels of the first return.
    The positive test is the same nearest contact recovered at the
    second retained stage. Feeding the labels back returns the unit
    in both slots. This is a genuine two-cycle on rows. -/
theorem thermal_label_cycle (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ret : CommonLabelReturn Q o) :
    let B := RetainedRows Q e o K L (RetainedRows Q e o K L (SameRow Q o))
    ∃ d u m p t, IntrinsicSum Q e e t ∧ hs_cube Q e o t d ∧
      RadiusPeak Q e o B d m ∧ NearestContact Q e o B u p ∧
      am_mul Q e o d u e ∧ am_mul Q e o m p e ∧
      K e e d ∧ L e e o ∧ K d o e ∧ L d o e ∧ ¬ SameRow Q e o ∧
      Q d u ∧ ¬ Q o u ∧ ¬ (∀ k, Contact.A Q k u) ∧
      (∀ x y, Q x y ↔ K x y d ∧ L x y o) ∧
      ∀ x y a b, Q x y → K x y a → L x y b →
        SameRow Q a d ∧ SameRow Q b o ∧ K a b e ∧ L a b e := by
  intro B
  have first := (thermal_retention_example w k' l').2.1
  obtain ⟨d,m,u,p,kd,top,_,_,_,_,du,_,mp,_,hit,_,least,_⟩ :=
    thermal_contact_step w ee k' l' first (V':=B) (fun _ => Iff.rfl)
  obtain ⟨t,plus,cube⟩ := (hs_compact w).mp ((k' _ _ _).mp kd)
  have one := norm_pair_axis w (p:=e) (n:=e) ⟨e,am_star_one,am_one_left⟩
  have two := (shell_equations (m:=o) w one).1.mp plus
  have read := (thermal_contact_cell w ee k' l').2
  have blank := (read e e).1.mpr ee
  have back := (thermal_label_readback w ee k' l' ret).2.2
  have unit := back e e o blank ee d
  have cell (x y : X) : Q x y ↔ K x y d ∧ L x y o :=
    ⟨fun h => ⟨(((read x y).2 h).2 d).mpr kd,(read x y).1.mpr h⟩,
      fun h => (read x y).1.mp h.2⟩
  refine ⟨d,u,m,p,t,two,cube,top,least,du,mp,kd,blank,unit.1,unit.2,am_one_live w,
    hit,ra_origin w u,?_,cell,?_⟩
  · intro all
    exact (thermal_common_iff ret ee (ra_origin w e)).mp all d (w.1 _ _ hit)
  intro x y a b xy ka lb
  have pair := (cell x y).mp xy
  exact ⟨(compact_entries w k').2.1 _ _ _ _ ka pair.1,
    (partner_entries w l').2.1 _ _ _ _ lb pair.2,back x y b lb xy a⟩

#print axioms thermal_label_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
