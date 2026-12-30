import ParticleSupport
import ParticlePath
import ParticleSpectrum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop} {K : X → X → X → Prop}
variable {e o f b j k l r t : X}

/-- A zero coefficient detects a label at a strictly earlier count.
    Conversely, a later nonblank coefficient would project from the
    earlier shell onto a count strictly above that shell. -/
theorem particle_zero_before (w : rw_marked Q e o f M D₀ P)
    (path : ZCoeff Q e o l k b) :
    SameRow Q b o ↔ ∃ j, rc_count Q e o j ∧ ro_less Q e o j k ∧ ZLabel Q e o j l := by
  constructor
  · intro bo
    refine path (fun k b => SameRow Q b o →
      ∃ j, rc_count Q e o j ∧ ro_less Q e o j k ∧ ZLabel Q e o j l)
      (fun eo => (am_one_live w eo).elim) ?_ bo
    intro i m a c hi _ ih step co
    obtain ⟨s,t,q,u,v,im,ms,is',lq,qa,_,vc⟩ := step
    rcases (am_zero w qa).mp ((am_zero w vc).mpr (.inr co)) with qo|ao
    · exact ⟨i,hi,roc_next w im,m,s,im,ms,
        am_move w is' am_refl am_refl (am_rev ((rc_add_zero w qo).mp lq))⟩
    obtain ⟨j,hj,ji,label⟩ := ih ao
    exact ⟨j,hj,ro_trans w ji (roc_next w im),label⟩
  rintro ⟨j,hj,jk,label⟩
  apply (ro_cases w b).resolve_right
  intro nb
  have obs := (particle_support w hj label path).mp nb
  exact ro_strict w (thermal_le_lt w ((thermal_projection_iff w).mp obs).2 jk) am_refl

/-- The observed section orders fill the count interval before
    the fourth successor, with comparisons made on rows throughout. -/
theorem particle_order_range (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) :
    SectionOrder Q e o K j ↔ rc_count Q e o j ∧ ro_less Q e o j k := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have co : rc_count Q e o o := rc_null am_refl
  have ce := count_one w
  have cr := rc_succ ce two
  have ct := rc_succ cr three
  refine (particle_spectrum w kc two three).trans ?_
  constructor
  · have tk := roc_next w four
    have rk := ro_trans w (roc_next w three) tk
    have ek := ro_trans w (roc_next w two) rk
    have ok := ro_trans w (roc_next w (zero e).1) ek
    rintro (jo|je|jr|jt)
    · exact ⟨count_move w co (am_rev jo),ro_lt_rows w ok (am_rev jo) am_refl⟩
    · exact ⟨count_move w ce (am_rev je),ro_lt_rows w ek (am_rev je) am_refl⟩
    · exact ⟨count_move w cr (am_rev jr),ro_lt_rows w rk (am_rev jr) am_refl⟩
    exact ⟨count_move w ct (am_rev jt),ro_lt_rows w tk (am_rev jt) am_refl⟩
  rintro ⟨hj,jk⟩
  have descend : ∀ {a b}, rc_count Q e o a → IntrinsicSum Q a e b →
      ro_less Q e o j b → SameRow Q j a ∨ ro_less Q e o j a := by
    intro a b ha ab jb
    obtain ⟨d,hd,jd⟩ := (thermal_projection_count w ha hj (an_swap w ab)).2.mp jb
    rcases ro_cases w d with dz|nd
    · exact .inl ((rc_add_zero w dz).mp jd)
    exact .inr ((roc_gap w hj ha).mpr ⟨d,hd,nd,jd⟩)
  rcases descend ct four jk with jt|lt
  · exact .inr (.inr (.inr jt))
  rcases descend cr three lt with jr|lr
  · exact .inr (.inr (.inl jr))
  rcases descend ce two lr with je|le
  · exact .inr (.inl je)
  obtain ⟨d,hd,jd⟩ := (thermal_projection_count w co hj (zero e).2).2.mp le
  exact .inl (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w hd) jd).1

/-- The normalized flux chain vanishes at the fourth successor
    exactly for labels of orders present in the compact section span. -/
theorem particle_truncate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) (path : ZCoeff Q e o l k b) :
    SameRow Q b o ↔ ∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l := by
  refine (particle_zero_before w path).trans ?_
  constructor
  · rintro ⟨j,hj,jk,label⟩
    exact ⟨j,(particle_order_range w kc two three four).mpr ⟨hj,jk⟩,label⟩
  rintro ⟨j,order,label⟩
  obtain ⟨hj,jk⟩ := (particle_order_range w kc two three four).mp order
  exact ⟨j,hj,jk,label⟩

#print axioms particle_zero_before
#print axioms particle_order_range
#print axioms particle_truncate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
