import ParticleCensus

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f m n h k c C : X}

/-- The indices of ordered reports from the two shells fill the count
    range ending just before c. Use any representative of the second
    shell's stride. The endpoint has no prescribed formula. -/
def ReportRectangle (Q : X → X → Prop) (e o m n c : X) : Prop :=
  rc_count Q e o c ∧ ∀ k, IntrinsicSum Q n e k →
    ∀ i, (∃ a b, rc_count Q e o a ∧ rc_count Q e o b ∧
      ShellProjection Q e o m a ∧ ShellProjection Q e o n b ∧ ProjectionIndex Q e o k a b i) ↔
        rc_count Q e o i ∧ ro_less Q e o i c

/-- Each pair has an index. Agreement of indices detects agreement
    in both slots, and dividing by the stride recovers a pair at
    every count below the product. -/
theorem particle_rectangle_grid (w : rw_marked Q e o f M D₀ P)
    (cm : rc_count Q e o m) (cn : rc_count Q e o n)
    (mh : IntrinsicSum Q m e h) (nk : IntrinsicSum Q n e k) (hk : am_mul Q e o h k C) :
    (∀ a b, rc_count Q e o a → rc_count Q e o b → ShellProjection Q e o m a →
      ShellProjection Q e o n b → ∃ i, ProjectionIndex Q e o k a b i) ∧
    (∀ a b x y i j, rc_count Q e o a → rc_count Q e o b → rc_count Q e o x → rc_count Q e o y →
      ShellProjection Q e o n b → ShellProjection Q e o n y →
      ProjectionIndex Q e o k a b i → ProjectionIndex Q e o k x y j →
        (SameRow Q i j ↔ SameRow Q a x ∧ SameRow Q b y)) ∧
    ∀ i, (∃ a b, rc_count Q e o a ∧ rc_count Q e o b ∧
      ShellProjection Q e o m a ∧ ShellProjection Q e o n b ∧ ProjectionIndex Q e o k a b i) ↔
        rc_count Q e o i ∧ ro_less Q e o i C := by
  have ch := rc_succ cm mh
  have ck := rc_succ cn nk
  have pk := ro_rise w (roc_nonnegative w cn) (ro_unit w) nk
  have kh := aq_comm w hk (am_star_axis w (rc_self w ck))
  have left := fun a (ca : rc_count Q e o a) => (thermal_projection_count w cm ca (an_swap w mh)).1
  have right := fun b (cb : rc_count Q e o b) => (thermal_projection_count w cn cb (an_swap w nk)).1
  refine ⟨?_,?_,?_⟩
  · intro a b _ _ _ _
    obtain ⟨p,ka,_⟩ := am_total w (ad_axis w kh) a
    obtain ⟨i,pb⟩ := (an_group w).reversible.toProbeSum.total p b
    exact ⟨i,p,ka,pb⟩
  · intro a b x y i j ca cb cx cy bb yy
    exact thermal_index_same w pk ca cx (roc_nonnegative w cb) (roc_nonnegative w cy)
      ((right b cb).mp bb) ((right y cy).mp yy)
  intro i
  constructor
  · rintro ⟨a,b,ca,cb,aa,bb,p,ka,pb⟩
    exact ⟨count_add w (count_mul w ck ca ka) cb pb,thermal_index_below w pk ca ch
      ((left a ca).mp aa) ((right b cb).mp bb) ⟨p,ka,pb⟩ kh⟩
  rintro ⟨ci,ic⟩
  obtain ⟨a,p,b,t,ca,ka,pb,cb,ct,bt,nt⟩ := count_remainder w ci ck pk.2
  have ah := (ro_dilate w pk ka kh).mpr (thermal_le_lt w ⟨b,roc_nonnegative w cb,pb⟩ ic)
  have bk : ro_less Q e o b k := ⟨t,⟨roc_nonnegative w ct,nt⟩,bt⟩
  exact ⟨a,b,ca,cb,(left a ca).mpr ah,(right b cb).mpr bk,p,ka,pb⟩

/-- The unique stop of the two-shell census is the product of
    the two single-report counts, up to agreement of rows. -/
theorem particle_rectangle (w : rw_marked Q e o f M D₀ P)
    (cm : rc_count Q e o m) (cn : rc_count Q e o n)
    (mh : IntrinsicSum Q m e h) (nk : IntrinsicSum Q n e k) (hk : am_mul Q e o h k C) :
    ReportRectangle Q e o m n c ↔ SameRow Q c C := by
  have cc := count_mul w (rc_succ cm mh) (rc_succ cn nk) hk
  constructor
  · rintro ⟨count,cut⟩
    have grid := (particle_rectangle_grid w cm cn mh nk hk).2.2
    refine thermal_index_cut w count cc ?_
    intro i ci
    exact ⟨fun lt => ((grid i).mp ((cut k nk i).mpr ⟨ci,lt⟩)).2,
      fun lt => ((cut k nk i).mp ((grid i).mpr ⟨ci,lt⟩)).2⟩
  intro same
  refine ⟨count_move w cc (am_rev same),?_⟩
  intro K nK
  have hK := am_move w hk am_refl ((an_group w).single nk nK) (am_rev same)
  exact (particle_rectangle_grid w cm cn mh nK hK).2.2

#print axioms ReportRectangle
#print axioms particle_rectangle_grid
#print axioms particle_rectangle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
