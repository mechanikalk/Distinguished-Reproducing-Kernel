import RHIncidenceDatum
import RHIncidenceCubic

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

theorem incidence_cubic (w : rw_marked Q e o f M D P) :
    PathCubic Q e a z ↔ ac_shift Q e o a z :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr (incidence_sum w) (and_congr (incidence_mul w) (incidence_mul w))

theorem incidence_compact (w : rw_marked Q e o f M D P) :
    PathCompact Q e x y z ↔ ac_compact Q e o x y z :=
  exists_congr fun _ => and_congr (incidence_value w) (incidence_cubic w)

theorem incidence_partner (w : rw_marked Q e o f M D P) :
    PathPartner Q e x y z ↔ ac_partner Q e o x y z := by
  have inv (c : X) : (((∀ t, ¬ Q c t) ∧ (∀ t, ¬ Q z t)) ∨ PathMul Q e c z e) ↔
      ac_recip Q e o c z :=
    or_congr (and_congr (am_is_zero w) (am_is_zero w)) (incidence_mul w)
  constructor
  · rintro ⟨r,a,b,c,blank,val,ab,bc,cz⟩
    have neg := (ag_rows w am_refl am_refl ((am_is_zero w).mp blank)).mp
      ((incidence_sum w).mp ab)
    exact ⟨a,b,c,(incidence_value w).mp val,neg,(incidence_cubic w).mp bc,(inv c).mp cz⟩
  rintro ⟨a,b,c,val,ab,bc,cz⟩
  exact ⟨o,a,b,c,ra_origin w,(incidence_value w).mpr val,(incidence_sum w).mpr ab,
    (incidence_cubic w).mpr bc,(inv c).mpr cz⟩

/-- At any admissible mark the point formulas themselves are a
    solution. The old observation rule accepts exactly those graphs,
    including the partner's blank at a pole. -/
theorem incidence_equation (s : rax_solution Q e K L) :
    rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
    (∀ U V, Concise.ContactInput.observe Q e U V ↔
      (∀ x y z, U x y z ↔ PathCompact Q e x y z) ∧
      (∀ x y z, V x y z ↔ PathPartner Q e x y z)) ∧
    (∀ x y z, K x y z ↔ PathCompact Q e x y z) ∧
    (∀ x y z, L x y z ↔ PathPartner Q e x y z) := by
  obtain ⟨o,f,M,D,P,w,first,second⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,
    fun _ _ _ => incidence_compact w,fun _ _ _ => incidence_partner w⟩),?_,
    fun x y z => (first x y z).trans (incidence_compact w).symm,
    fun x y z => (second x y z).trans (incidence_partner w).symm⟩
  intro U V
  apply ((rax_literal w).trans (rax_formula w)).trans
  exact and_congr
    ⟨fun h x y z => (h x y z).trans (incidence_compact w).symm,
      fun h x y z => (h x y z).trans (incidence_compact w)⟩
    ⟨fun h x y z => (h x y z).trans (incidence_partner w).symm,
      fun h x y z => (h x y z).trans (incidence_partner w)⟩

#print axioms incidence_cubic
#print axioms incidence_compact
#print axioms incidence_partner
#print axioms incidence_equation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
