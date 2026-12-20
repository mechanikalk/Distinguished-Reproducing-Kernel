import ThermalObservationEnergy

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

/-- At each positive count gain and every count from there onward,
    observations exist. Every such observation has a strictly positive
    contact energy below the requested reciprocal. The two shell totals
    give exact identities for both energy contributions. -/
theorem thermal_energy_precision (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s k u G₁ G₂, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      IntrinsicSum Q e u o ∧ am_mul Q e o s G₁ u ∧ am_mul Q e o r G₂ u ∧
      rc_count Q e o e ∧ (¬ SameRow Q e o) ∧ RadialLe Q e o e e ∧
      ∀ g, rc_count Q e o g → ¬ SameRow Q g o →
      ∀ i, rc_count Q e o i → RadialLe Q e o g i →
        (∃ E' x z m p T S A N U V l h,
          RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h) ∧
        ∀ E' x z m p T S A N U V l h,
          RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h →
          rc_count Q e o m ∧ RadialLe Q e o i m ∧ am_mul Q e o m p e ∧
          ∃ a Z₁ Z₂ D C A₁ A₂ B₁ B₂ C₁ C₂,
            rc_count Q e o a ∧ am_mul Q e o a T m ∧ am_mul Q e o a S e ∧
            ShellTotal Q e o K L a m G₁ G₂ Z₁ ∧ ShellTotal Q e o K L a e G₁ G₂ Z₂ ∧
            ro_positive Q e o Z₁ ∧ ro_positive Q e o Z₂ ∧ IntrinsicSum Q D C V ∧
            (∃ y b c d F H R I, ModeGeometry Q e o K L r s T y b c d F H R ∧
              SameRow Q c m ∧ IntrinsicSum Q y b I ∧ am_mul Q e o T I D) ∧
            (∃ y b c d F H R I, ModeGeometry Q e o K L r s S y b c d F H R ∧
              SameRow Q c p ∧ IntrinsicSum Q y b I ∧ am_mul Q e o S I C) ∧
            ro_positive Q e o D ∧ ro_less Q e o D m ∧ ro_positive Q e o C ∧ ro_less Q e o C p ∧
            am_mul Q e o r D A₁ ∧ am_mul Q e o s Z₁ B₁ ∧ am_mul Q e o r m C₁ ∧
            IntrinsicSum Q A₁ B₁ C₁ ∧ ro_less Q e o m A₁ ∧
            am_mul Q e o r C A₂ ∧ am_mul Q e o s Z₂ B₂ ∧ am_mul Q e o r p C₂ ∧
            IntrinsicSum Q A₂ B₂ C₂ ∧ ro_less Q e o p A₂ ∧
            ∃ y, am_mul Q e o g C y ∧ ro_positive Q e o y ∧ ro_less Q e o y e
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,s,_,_,_,_,_,u,G₁,G₂,two,three,_,_,_,_,_,_,_,_,_,eu,sg,rw,_⟩ :=
    thermal_raw_pair w kc lp
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  refine ⟨r,s,k,u,G₁,G₂,two,three,five,eu,sg,rw,count_one w,am_one_live w,thermal_le_same w am_refl,?_⟩
  intro g cg ng i ci gi
  have pg : ro_positive Q e o g := ⟨roc_nonnegative w cg,ng⟩
  have ni := ((ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp pg) gi)).2
  refine ⟨thermal_observation_exists w ee kc lp two three five ci ni,?_⟩
  intro E' x z m p T S A N U V l h one
  obtain ⟨cm,im,mp,a,Z₁,Z₂,D,C,A₁,A₂,B₁,B₂,C₁,C₂,ca,atm,ase,hot,cold,pz,pz',sum,
    outer,inner,pd,dm,pc,lt,rd,sz,rm,add,half,rc,sz',rp,add',half',test⟩ :=
    thermal_observation_energy w ee kc lp two three five eu sg rw ni one
  exact ⟨cm,im,mp,a,Z₁,Z₂,D,C,A₁,A₂,B₁,B₂,C₁,C₂,ca,atm,ase,hot,cold,pz,pz',sum,
    outer,inner,pd,dm,pc,lt,rd,sz,rm,add,half,rc,sz',rp,add',half',
    test g pg (thermal_le_trans w gi im)⟩

#print axioms thermal_energy_precision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
