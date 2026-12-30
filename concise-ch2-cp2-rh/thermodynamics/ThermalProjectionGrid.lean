import ThermalProjectionIndex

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

/-- All ordered pairs of count readings from the same shell.
    The inputs to the two slots may vary independently. -/
def ShellReports (Q : X → X → Prop) (e o m a b : X) : Prop :=
  rc_count Q e o a ∧ rc_count Q e o b ∧ ShellProjection Q e o m a ∧ ShellProjection Q e o m b

/-- This is the existing band grid up to row agreement. Every pair
    has an index and the index comparison detects both readings. -/
theorem thermal_projection_grid (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (em : IntrinsicSum Q e m h) (hh : am_mul Q e o h h c) :
    (∀ a b, ShellReports Q e o m a b ↔ ∃ u v, BandCell Q e o m a b u v) ∧
    (∀ a b, ShellReports Q e o m a b → ∃ i, ProjectionIndex Q e o h a b i) ∧
    (∀ a b x y i j, ShellReports Q e o m a b → ShellReports Q e o m x y →
      ProjectionIndex Q e o h a b i → ProjectionIndex Q e o h x y j →
        (SameRow Q i j ↔ SameRow Q a x ∧ SameRow Q b y)) ∧
    (∀ i, (∃ a b, ShellReports Q e o m a b ∧ ProjectionIndex Q e o h a b i) ↔
      rc_count Q e o i ∧ ro_less Q e o i c) := by
  have ch := rc_succ cm (an_swap w em)
  have ph := ro_rise w (roc_nonnegative w cm) (ro_unit w) (an_swap w em)
  have cut := fun a (ha : rc_count Q e o a) => thermal_projection_count w cm ha em
  refine ⟨?_,?_,?_,?_⟩
  · intro a b
    refine Iff.trans ?_ band_cell_iff.symm
    constructor
    · rintro ⟨ca,cb,aa,bb⟩
      exact ⟨ca,cb,((cut a ca).1.trans (cut a ca).2).mp aa,((cut b cb).1.trans (cut b cb).2).mp bb⟩
    rintro ⟨ca,cb,aa,bb⟩
    exact ⟨ca,cb,((cut a ca).1.trans (cut a ca).2).mpr aa,((cut b cb).1.trans (cut b cb).2).mpr bb⟩
  · intro a b _
    obtain ⟨p,ha,_⟩ := am_total w (ad_axis w hh) a
    obtain ⟨i,pb⟩ := (an_group w).reversible.toProbeSum.total p b
    exact ⟨i,p,ha,pb⟩
  · rintro a b x y i j ⟨ca,cb,_,bb⟩ ⟨cx,cy,_,yy⟩
    exact thermal_index_same w ph ca cx (roc_nonnegative w cb) (roc_nonnegative w cy)
      ((cut b cb).1.mp bb) ((cut y cy).1.mp yy)
  intro i
  constructor
  · rintro ⟨a,b,⟨ca,cb,aa,bb⟩,p,ha,pb⟩
    exact ⟨count_add w (count_mul w ch ca ha) cb pb,thermal_index_below w ph ca ch
      ((cut a ca).1.mp aa) ((cut b cb).1.mp bb) ⟨p,ha,pb⟩ hh⟩
  rintro ⟨ci,ic⟩
  obtain ⟨a,p,b,t,ca,ha,pb,cb,ct,bt,nt⟩ := count_remainder w ci ch ph.2
  have ah := (ro_dilate w ph ha hh).mpr (thermal_le_lt w ⟨b,roc_nonnegative w cb,pb⟩ ic)
  have bh : ro_less Q e o b h := ⟨t,⟨roc_nonnegative w ct,nt⟩,bt⟩
  exact ⟨a,b,⟨ca,cb,(cut a ca).1.mpr ah,(cut b cb).1.mpr bh⟩,p,ha,pb⟩

#print axioms ShellReports
#print axioms thermal_projection_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
