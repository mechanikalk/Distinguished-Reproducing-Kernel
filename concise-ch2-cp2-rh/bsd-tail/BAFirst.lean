import BAFold

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {G : X → X → Prop}
variable {e o f n b i t u : X}

/-- If the later coefficients through b are blank, every nonempty
    prefix through b reads exactly the total at spacing one. -/
theorem ba_first (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (unit : G e e) (hn : rc_count Q e o n) (atN : BKAt Q e o (BAOnes Q e) n e t)
    (blank : ∀ d x, rc_count Q e o d → ¬ SameRow Q d o → ¬ SameRow Q d e →
      Within Q e o d b → G d x → SameRow Q x o)
    (ni : ¬ SameRow Q i o) (ib : Within Q e o i b)
    (part : BOScan Q e o (BLAt Q e o (BAOnes Q e) G n) o i u) : SameRow Q u t := by
  have obs := bl_at_data w (ba_ones w) data hn
  have first : BLAt Q e o (BAOnes Q e) G n e t := ⟨e,t,unit,atN,am_one_left⟩
  refine (part (fun d v => (SameRow Q d o → SameRow Q v o) ∧
    (¬ SameRow Q d o → Within Q e o d b → SameRow Q v t)) ?_ ?_).2 ni ib
  · exact fun _ _ do' vo => ⟨fun _ => vo,fun nd _ => (nd do').elim⟩
  intro j d s v hj prev jd step
  refine ⟨fun do' => (roc_live w hj jd do').elim,?_⟩
  intro nd db
  have hd := rc_succ hj jd
  obtain ⟨_,z,dz,sz⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  rcases hs_row_cases w j o with jo|nj
  · have de := am_rev ((rc_add_zero w jo).mp (an_swap w jd))
    have zv := (rc_add_zero w (prev.1 jo)).mp (an_swap w sz)
    exact am_trans (am_rev zv) (obs.2.2 d e z t hd nd de dz first)
  have ne := fun de => nj (rc_injective w jd
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de)
  obtain ⟨x,y,dx,_,xy⟩ := dz
  have zo := (am_zero w xy).mpr (.inl (blank d x hd nd ne db dx))
  exact am_trans (am_rev ((rc_add_zero w zo).mp sz))
    (prev.2 nj (within_trans w ⟨e,count_one w,jd⟩ db))

#print axioms ba_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
