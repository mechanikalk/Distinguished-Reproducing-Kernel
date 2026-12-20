import ThermalBlankRatios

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

/-- The contact ratio has a unit numerator. Its other count is
    exactly twice the form diagonal at the peak. The single-blank
    test forces that ratio and hence forces this count at the unit. -/
theorem thermal_blank_counts (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (ee : Q e e)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) {V' : X → Prop}
    (nz : ¬ SameRow Q n o) (run : RetentionAfter Q e o K L (SameRow Q o) n V') :
    ∃ y m h a S t, RadiusPeak Q e o V' y m ∧ rc_count Q e o m ∧ ro_positive Q e o m ∧
      IntrinsicSum Q e m h ∧ IntrinsicSum Q h h a ∧ rc_count Q e o a ∧ ro_less Q e o r a ∧
      ro_positive Q e o S ∧ am_mul Q e o a S e ∧ IntrinsicSum Q S S t ∧
      SingleBlank Q e o L V' t ∧
      (∀ Y q, IntrinsicSum Q Y Y q → (SingleBlank Q e o L V' q ↔ SameRow Q Y S)) ∧
      (∀ b, am_mul Q e o b S e ↔ SameRow Q b a) := by
  obtain ⟨y,m,_,p,x,t,cm,nm,top,mp,_,cell,_,one,_⟩ := thermal_blank_stage w ee k' l' two nz run
  obtain ⟨a,T,S,v,ca,atm,ase,_,_,_,ps,tt,ss,vt,_,_,test⟩ :=
    thermal_blank_ratios w k' l' two three cm nm mp cell one
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,ts⟩ := sum T S
  obtain ⟨i,jj⟩ := sum j j
  have ie := (an_group w).single (ag_distrib w ts (thermal_twice w two tt)
    (thermal_twice w two ss) (thermal_twice w two jj)) vt
  obtain ⟨h,aj,_⟩ := am_total w (ad_axis w atm) j
  have eh := an_swap w (ag_distrib w ts atm ase aj)
  have hh := ag_distrib w ((ag_rows w am_refl am_refl ie).mp jj) aj aj (am_one_right w (ad_axis w atm))
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  have high : ro_less Q e o e h := ⟨m,pm,eh⟩
  refine ⟨y,m,h,a,S,t,top,cm,pm,eh,hh,ca,thermal_add_lt w high high two hh,
    ps,ase,ss,(one t).mpr am_refl,fun _ _ yy => (test _ _ yy).1,?_⟩
  intro b
  exact ⟨fun bs => (am_cancel w ps.2 (am_reverse w bs) (am_reverse w ase)).mpr am_refl,
    fun ba => am_move w ase (am_rev ba) am_refl am_refl⟩

#print axioms thermal_blank_counts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
