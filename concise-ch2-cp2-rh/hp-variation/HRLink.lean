import HRRun
import HRBase
import HRMass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i d z q c x u a v g m : X}
variable {K L : X → X → X → Prop}
variable {T : X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {Φ Ρ : ((X → X → X) × α × α) → X}

/-- Keeping both halves of the graph trial gives exactly the runs with
    blank source and the prescribed final comparison. -/
theorem hr_read (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (idx : IndexSum Q o I F) :
    HQRead Q e o (HQTrial Q e o K L d I F A) q c ↔
      ∃ x Φ Ρ, HRFixed Q e o I F ι A z q c x Φ Ρ := by
  constructor
  · rintro ⟨y,j,⟨x,h,r,first,rc,second⟩,last⟩
    obtain ⟨φ,ρ,one⟩ := hr_base w k' l' dd idx first
    obtain ⟨ψ,σ,two⟩ := hr_base w k' l' dd idx second
    exact ⟨x,HKPut φ ψ,HKPut ρ σ,y,j,⟨h,r,one,rc,two⟩,last⟩
  rintro ⟨x,Φ,Ρ,y,j,⟨h,r,one,rc,two⟩,last⟩
  exact ⟨y,j,⟨x,h,r,hr_trial w k' l' dd idx one,rc,hr_trial w k' l' dd idx two⟩,last⟩

/-- The first trial identifies the midpoint even when it is blank. -/
theorem hr_columns (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T)
    (fit : HKFit Q e o K L d I F A T) (idx : IndexSum Q o I F)
    (col : Columns Q e o (Gaussian Q e o i) K L z q u a v g)
    (rep : RepresentsForm Q e o q u a v g T)
    (fixed : HRFixed Q e o I F ι A z q c x Φ Ρ) :
    Diagonal Q u v g c ∧ SameRow Q x v := by
  obtain ⟨y,j,⟨h,r,one,rc,two⟩,last⟩ := fixed
  have first := hr_trial w k' l' dd idx one
  have run : HQRun Q o (HQTrial Q e o K L d I F A) q c y j :=
    ⟨x,h,r,first,rc,hr_trial w k' l' dd idx two⟩
  refine ⟨(hq_stop w hi k' l' path fit col rep run).mp last,?_⟩
  obtain ⟨_,rq,rx,rh,_,trial,read⟩ := (hq_trial fit).mp first
  obtain ⟨_,qx,_⟩ := am_total w rq x
  obtain ⟨_,qh,_⟩ := am_total w rq h
  have qv := (weak_second w rep rq rx rh trial read qx qh).1
  exact (am_cancel w (string_mark w hi path).2 qx qv).mpr am_refl

/-- If every position were blank, the right head would force a blank
    midpoint and the left half would contradict the initial reading. -/
theorem hr_positive (w : rw_marked Q e o f M D P)
    (ready : HKReady Q e o I F ι A) (cover : HKCover I I ι ι J)
    (sum : IndexSum Q o J H) (nq : ¬ SameRow Q q o)
    (fixed : HRFixed Q e o I F ι A z q c x Φ Ρ) (val : HRPair Q e o H Φ Φ m) :
    ro_positive Q e o m := by
  obtain ⟨_,_,run,_⟩ := fixed
  obtain ⟨square,test⟩ := ht_mass (φ:=Φ) w sum val
  refine ⟨square,?_⟩
  intro mo
  have blank := test.mp mo
  have mid := hr_mid ready.2.2.1 run
  have xo := am_trans (am_rev mid) (blank _ ((cover _).mpr (.inr ⟨ι,ready.2.1,rfl⟩)))
  obtain ⟨_,_,one,_⟩ := run
  exact hr_side_live w ready nq one xo (fun i hi => blank _ ((cover _).mpr (.inl ⟨i,hi,rfl⟩)))

#print axioms hr_read
#print axioms hr_columns
#print axioms hr_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
