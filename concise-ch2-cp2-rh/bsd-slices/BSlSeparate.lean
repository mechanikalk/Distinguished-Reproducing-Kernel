import BSlSlice

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f d t p b c u : X}

/-- A nonzero reading from either smaller slice is a reading from the
    original slice. The divisibility test at p separates the two inputs. -/
def BSlSeparate (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (d t p c u : X) : Prop :=
  ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q x o →
    (BSlSlice Q e o d u G n x → ¬ CountDvd Q e o p n ∧ BSlSlice Q e o d t G n x) ∧
    (BSlSlice Q e o c u G n x → CountDvd Q e o p n ∧ BSlSlice Q e o d t G n x)

theorem bsl_separate (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (ht : rc_count Q e o t) (dt : CountDvd Q e o d t)
    (hp : CountPrime Q e o p) (miss : ¬ CountDvd Q e o p t)
    (hb : rc_count Q e o b) (pb : CountDvd Q e o p b) (clean : BSpAvoid Q e o t b)
    (bd : am_mul Q e o b d c) (bt : am_mul Q e o b t u) : BSlSeparate Q e o G d t p c u := by
  have tu : CountDvd Q e o t u := ⟨b,hb,aq_comm w bt (cd_axis w ht)⟩
  have pu := cd_trans w pb (show CountDvd Q e o b u from ⟨t,ht,bt⟩)
  intro n x _ _ nx
  constructor
  · intro hit
    obtain ⟨m,hm,dm,read⟩ := hit.resolve_right (fun no => nx no.2)
    obtain ⟨avoid,entry⟩ := read.resolve_left (fun no => nx no.2)
    refine ⟨?_,.inl ⟨m,hm,dm,.inr ⟨fun q hq qm qt => avoid q hq qm (cd_trans w qt tu),entry⟩⟩⟩
    intro pn
    rcases count_euclid w hp hd hm dm pn with pd|pm
    · exact miss (cd_trans w pd dt)
    exact avoid p hp pm pu
  intro hit
  obtain ⟨m,hm,cm,read⟩ := hit.resolve_right (fun no => nx no.2)
  obtain ⟨avoid,i,ci,ix⟩ := read.resolve_left (fun no => nx no.2)
  have pc := cd_trans w pb (show CountDvd Q e o b c from ⟨d,hd,bd⟩)
  obtain ⟨l,hl,bm⟩ := cd_mul w hb hm
  have db := aq_comm w bd (cd_axis w hd)
  refine ⟨cd_trans w pc ⟨m,hm,cm⟩,.inl ⟨l,hl,bhc_assoc w db bm cm,
    .inr ⟨?_,i,bhc_assoc w db bm ci,ix⟩⟩⟩
  intro q hq ql qt
  rcases count_euclid w hq hb hm bm ql with qb|qm
  · exact clean q hq qb qt
  exact avoid q hq qm (cd_trans w qt tu)

#print axioms BSlSeparate
#print axioms bsl_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
