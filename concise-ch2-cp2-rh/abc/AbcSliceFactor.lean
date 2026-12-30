import AbcOutputLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c z E G F p : X}

/-- Every prime image containing z also contains c. Its intersection
    over z therefore divides the radical E of c, leaving a positive factor. -/
theorem abc_slice_factor (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (hz : rc_count Q e o z)
    (rc : AbcRadical Q e o c E) (Ez : am_mul Q e o E z c) (rz : AbcRadical Q e o z G) :
    ∃ F, rc_count Q e o F ∧ (¬ SameRow Q F o) ∧ am_mul Q e o G F E ∧
      Within Q e o F c := by
  have zc : CountDvd Q e o z c := ⟨E,rc.1,aq_comm w Ez (cd_axis w hz)⟩
  obtain ⟨F,hF,GF⟩ := abc_divisor_radical w zc rz rc
  have nE := ((abc_radical_iff w hc nc).mp rc).2.1
  have FE : CountDvd Q e o F E := ⟨G,rz.1,aq_comm w GF (cd_axis w hF)⟩
  exact ⟨F,hF,fun Fo => nE ((am_zero w GF).mpr (.inr Fo)),GF,
    divisor_within w hF nc (cd_trans w FE ⟨z,hz,Ez⟩)⟩

/-- The primes left in F occur in c and disappear from z. A prime
    common to G and F would survive removal of one copy from E. -/
theorem abc_slice_factor_prime (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (hz : rc_count Q e o z)
    (rc : AbcRadical Q e o c E) (rz : AbcRadical Q e o z G)
    (hF : rc_count Q e o F) (GF : am_mul Q e o G F E) (hp : CountPrime Q e o p) :
    CountDvd Q e o p F ↔ CountDvd Q e o p c ∧ ¬ CountDvd Q e o p z := by
  have cover := (count_image_prime w hp.1 hp.2.1).mp hp
  have Ec := (rc.2 c hc).mpr (fun _ _ _ _ pc => pc)
  have Gz := (rz.2 z hz).mpr (fun _ _ _ _ pz => pz)
  constructor
  · intro pF
    have FE : CountDvd Q e o F E := ⟨G,rz.1,aq_comm w GF (cd_axis w hF)⟩
    refine ⟨cd_trans w (cd_trans w pF FE) Ec,?_⟩
    intro pz
    have pG := (rz.2 G rz.1).mp (cd_self w rz.1) p hp.1 hp.2.1 cover pz
    obtain ⟨d,hd,pd⟩ := pF
    obtain ⟨t,ht,Gd⟩ := cd_mul w rz.1 hd
    have pt := aq_comm w (am_compose w Gd (aq_comm w pd (cd_axis w hd)) GF) (cd_axis w hp.1)
    have nE := ((abc_radical_iff w hc nc).mp rc).2.1
    have nt : ¬ SameRow Q t o := fun to' => nE ((am_zero w pt).mpr (.inr to'))
    exact (abc_single_strip w hp ht nt pt (abc_radical_single w hc nc rc)).2
      (cd_trans w pG ⟨d,hd,Gd⟩)
  rintro ⟨pc,miss⟩
  have pE := (rc.2 E rc.1).mp (cd_self w rc.1) p hp.1 hp.2.1 cover pc
  exact (count_euclid w hp rz.1 hF GF pE).resolve_left (fun pG => miss (cd_trans w pG Gz))

#print axioms abc_slice_factor
#print axioms abc_slice_factor_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
