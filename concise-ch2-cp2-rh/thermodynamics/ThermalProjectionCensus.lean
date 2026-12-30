import ThermalProjectionGrid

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

/-- Count the observed rows and ordered pairs by the ends of their
    ranges of indices. Neither endpoint is given a formula here. -/
def ProjectionCensus (Q : X → X → Prop) (e o m h c : X) : Prop :=
  rc_count Q e o h ∧ rc_count Q e o c ∧
    (∀ a, rc_count Q e o a → (ShellProjection Q e o m a ↔ ro_less Q e o a h)) ∧
    ∀ i, (∃ a b, ShellReports Q e o m a b ∧ ProjectionIndex Q e o h a b i) ↔
      rc_count Q e o i ∧ ro_less Q e o i c

theorem thermal_index_cut (w : rw_marked Q e o f M D P)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (cut : ∀ i, rc_count Q e o i → (ro_less Q e o i a ↔ ro_less Q e o i b)) :
    SameRow Q a b := by
  rcases ro_total w (rc_self w ca) (rc_self w cb) with eq|lt|gt
  · exact eq
  · exact False.elim (ro_strict w ((cut a ca).mpr lt) am_refl)
  exact False.elim (ro_strict w ((cut b cb).mp gt) am_refl)

theorem thermal_index_move (w : rw_marked Q e o f M D P) (same : SameRow Q h H) :
    ProjectionIndex Q e o h a b i → ProjectionIndex Q e o H a b i := by
  rintro ⟨p,ha,pb⟩
  exact ⟨p,am_move w ha same am_refl am_refl,pb⟩

/-- Both ranges end at measured values, uniquely as rows. The proof
    counts observations without using the interval weight. -/
theorem thermal_census_shape (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (em : IntrinsicSum Q e m h) (hh : am_mul Q e o h h c) :
    ProjectionCensus Q e o m A B ↔ SameRow Q A h ∧ SameRow Q B c := by
  have ch := rc_succ cm (an_swap w em)
  have cc := count_mul w ch ch hh
  have sides := fun a (ca : rc_count Q e o a) => (thermal_projection_count w cm ca em).1
  have grid := (thermal_projection_grid w cm em hh).2.2.2
  constructor
  · rintro ⟨ca,cb,left,both⟩
    have ah := thermal_index_cut w ca ch (fun i ci => (left i ci).symm.trans (sides i ci))
    refine ⟨ah,thermal_index_cut w cb cc ?_⟩
    intro i ci
    constructor
    · intro lt
      obtain ⟨a,b,pair,tag⟩ := (both i).mpr ⟨ci,lt⟩
      exact ((grid i).mp ⟨a,b,pair,thermal_index_move w ah tag⟩).2
    intro lt
    obtain ⟨a,b,pair,tag⟩ := (grid i).mpr ⟨ci,lt⟩
    exact ((both i).mp ⟨a,b,pair,thermal_index_move w (am_rev ah) tag⟩).2
  rintro ⟨ah,bc⟩
  refine ⟨count_move w ch (am_rev ah),count_move w cc (am_rev bc),?_,?_⟩
  · intro i ci
    exact (sides i ci).trans ⟨fun lt => ro_lt_rows w lt am_refl (am_rev ah),
      fun lt => ro_lt_rows w lt am_refl ah⟩
  intro i
  constructor
  · rintro ⟨a,b,pair,tag⟩
    obtain ⟨ci,lt⟩ := (grid i).mp ⟨a,b,pair,thermal_index_move w ah tag⟩
    exact ⟨ci,ro_lt_rows w lt am_refl (am_rev bc)⟩
  rintro ⟨ci,lt⟩
  obtain ⟨a,b,pair,tag⟩ := (grid i).mpr ⟨ci,ro_lt_rows w lt am_refl bc⟩
  exact ⟨a,b,pair,thermal_index_move w (am_rev ah) tag⟩

#print axioms ProjectionCensus
#print axioms thermal_index_cut
#print axioms thermal_index_move
#print axioms thermal_census_shape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
