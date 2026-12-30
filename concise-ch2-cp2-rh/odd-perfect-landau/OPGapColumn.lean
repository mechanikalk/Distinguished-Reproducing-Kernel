import OPGapGeneration

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The projection tests only the sum of three rows. Zero gaps
    would reproduce the original pair and are excluded. -/
def OPGapHit (Q : X → X → Prop) (e o y : X) (T : X → X → X → Prop) : Prop :=
  ∃ u v k a, rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ rc_count Q e o v ∧
    (¬ SameRow Q v o) ∧ rc_count Q e o k ∧ (¬ SameRow Q k o) ∧
    IntrinsicSum Q k u a ∧ IntrinsicSum Q a v y ∧ T u v k

/-- A positive state projecting to y gives two new coordinates
    above the unit. This direction needs no parity hypothesis. -/
theorem op_gap_blocked (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (hit : OPGapHit Q e o y (OPGapState Q e o)) : ¬ CountCover Q e o n := by
  obtain ⟨u,v,k,a,hu,nu,hv,nv,hk,nk,ku,av,i,j,l,kk,uv,jj,le⟩ := hit
  obtain ⟨h,hh,he⟩ := (rc_cases hk).resolve_left nk
  have plus := (an_group w).reversible.toProbeSum.total
  have bigger (r s : X) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
      (kr : IntrinsicSum Q k r s) : Smaller Q e o e s := by
    obtain ⟨z,hz⟩ := plus h r
    have nz : ¬ SameRow Q z o := fun zo => nr (ro_proper w (roc_nonnegative w hh)
      (roc_nonnegative w hr) ((ag_rows w am_refl am_refl zo).mp hz)).2
    exact ⟨z,count_add w hh hr hz,nz,az_rotate w (an_swap w he) hz kr⟩
  obtain ⟨b,kv⟩ := plus k v
  have ha := count_add w hk hu ku
  have hb := count_add w hk hv kv
  obtain ⟨g,_,aa⟩ := cd_mul w ha ha
  obtain ⟨t,_,bb⟩ := cd_mul w hb hb
  exact op_diagonal w hy yy ce ha (bigger u a hu nu ku) hb (bigger v b hv nv kv) aa bb
    ((op_gap_identity w hu hv hk ku kv av yy ce aa bb kk uv jj).mpr le)

/-- Either the whole image is immediate or a positive pair of
    gaps exists. The second alternative supplies an actual triple. -/
theorem op_gap_choice (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n) :
    CountCover Q e o n ∨ OPGapHit Q e o y (OPGapState Q e o) := by
  rcases op_column_choice w two hy ny dy yy ce with cover|⟨a,b,g,h,ha,ea,hb,eb,aa,bb,gh⟩
  · exact .inl cover
  obtain ⟨u,v,k,hu,nu,hv,nv,hk,nk,ku,kv,av⟩ := op_gap_corners w hy yy ce ha ea hb eb aa bb gh
  obtain ⟨i,_,kk⟩ := cd_mul w hk hk
  obtain ⟨j,_,uv⟩ := cd_mul w hu hv
  obtain ⟨l,jj⟩ := (an_group w).reversible.toProbeSum.total j j
  exact .inr ⟨u,v,k,a,hu,nu,hv,nv,hk,nk,ku,av,i,j,l,kk,uv,jj,
    (op_gap_identity w hu hv hk ku kv av yy ce aa bb kk uv jj).mp gh⟩

/-- A finite quadratic test and its additive generation test
    characterize the same immediate image, based at the unit. -/
theorem op_gap_column (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n) :
    (CountCover Q e o n ↔ ¬ OPGapHit Q e o y (OPGapState Q e o)) ∧
      (CountCover Q e o n ↔ ¬ OPGapHit Q e o y (OPGapGenerated Q e o)) := by
  have test : CountCover Q e o n ↔ ¬ OPGapHit Q e o y (OPGapState Q e o) :=
    ⟨fun cover hit => op_gap_blocked w hy yy ce hit cover,
     fun miss => (op_gap_choice w two hy ny dy yy ce).resolve_right miss⟩
  refine ⟨test,test.trans ⟨?_,?_⟩⟩
  · rintro miss ⟨u,v,k,a,hu,nu,hv,nv,hk,nk,ku,av,gen⟩
    exact miss ⟨u,v,k,a,hu,nu,hv,nv,hk,nk,ku,av,(op_gap_generation w two hu hv hk).mpr gen⟩
  rintro miss ⟨u,v,k,a,hu,nu,hv,nv,hk,nk,ku,av,rel⟩
  exact miss ⟨u,v,k,a,hu,nu,hv,nv,hk,nk,ku,av,(op_gap_generation w two hu hv hk).mp rel⟩

#print axioms OPGapHit
#print axioms op_gap_blocked
#print axioms op_gap_choice
#print axioms op_gap_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
