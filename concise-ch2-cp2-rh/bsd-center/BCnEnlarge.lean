import BCnAverage

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G H : X → X → Prop}
variable {e o f n l u v a b : X}

/-- Scale each entry actually read. No value away from this scan is
    required, so the rule also applies to a partially defined slice. -/
theorem bcn_enlarge_scan (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hu : rc_count Q e o u)
    (term : ∀ d x y, rc_count Q e o d → ¬ SameRow Q d o →
      F d x → am_mul Q e o u x y → Whole Q e o x ∧ H d y)
    (scan : BOScan Q e o F o n a) (ua : am_mul Q e o u a b) :
    Whole Q e o a ∧ BOScan Q e o H o n b := by
  refine scan (fun i x => ∀ y, rc_count Q e o i → am_mul Q e o u x y →
    Whole Q e o x ∧ BOScan Q e o H o i y) ?_ ?_ b hn ua
  · intro i x io xo y _ ux
    exact ⟨.inl (rc_null xo),bo_start io ((am_zero w ux).mpr (.inr xo))⟩
  intro i d p x hi ih id' step y hd ux
  obtain ⟨hit,z,dz,pz⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨q,up,_⟩ := am_total w (cd_axis w hu) p
  obtain ⟨r,uz,_⟩ := am_total w (cd_axis w hu) z
  obtain ⟨hp,prev⟩ := ih q hi up
  obtain ⟨hz,dr⟩ := term d z r hd (roc_live w hi id') dz uz
  exact ⟨whole_add w hp hz pz,
    bo_next hi prev id' (.inl ⟨hit,r,dr,ag_distrib w pz up uz ux⟩)⟩

/-- Replacing l by ul multiplies both the reciprocal prefixes and
    their running sum by u, with the same signed input at every d. -/
theorem bcn_enlarge (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (hu : rc_count Q e o u)
    (ul : am_mul Q e o u l v) (mean : BOTotal Q e o (BSpSlice Q e o G l) n a)
    (ua : am_mul Q e o u a b) :
    Whole Q e o a ∧ BOTotal Q e o (BSpSlice Q e o G v) n b := by
  refine bcn_enlarge_scan (F:=BOScan Q e o (BSpSlice Q e o G l) o)
    (H:=BOScan Q e o (BSpSlice Q e o G v) o) w hn hu ?_ mean ua
  intro i x y hi _ scan ux
  refine bcn_enlarge_scan (F:=BSpSlice Q e o G l) (H:=BSpSlice Q e o G v)
    w hi hu ?_ scan ux
  rintro d z t hd nd ⟨q,g,hq,dq,dg,qg⟩ uz
  obtain ⟨p,hp,qu⟩ := cd_mul w hq hu
  have dp := bhc_assoc w dq qu (aq_comm w ul (cd_axis w hl))
  exact ⟨whole_mul w (.inl hq) (data.2.1 d g hd nd dg) qg,
    p,g,hp,dp,dg,am_compose w (aq_comm w qu (cd_axis w hu)) qg uz⟩

theorem bcn_enlarge_cover (w : rw_marked Q e o f M D P)
    (_hu : rc_count Q e o u) (hl : rc_count Q e o l)
    (ul : am_mul Q e o u l v) (cover : BCnCovers Q e o n u) : BCnCovers Q e o n v := by
  intro d b c x y hd nd dn db bc dc bx
  exact cd_trans w (cover d b c x y hd nd dn db bc dc bx) ⟨l,hl,ul⟩

#print axioms bcn_enlarge_scan
#print axioms bcn_enlarge
#print axioms bcn_enlarge_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
