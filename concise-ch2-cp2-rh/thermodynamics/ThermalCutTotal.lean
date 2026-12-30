import ThermalMassPoint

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

/-- Observe the upper bounds of the emitted differences. The
    coefficients G,W belong to the raw measurement. The relation
    reporting the weighted values is quantified here. Neither a
    formula for Z nor a restriction on the counts is part of the test. -/
def ShellTotal (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b G W Z : X) : Prop :=
  ∃ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T ∧
    ChannelComposition Q e o K L a b T ∧ ChannelWindow Q e o K L a b G W T ∧
    ∀ c, (∀ A, EmittedLoss Q e o K L a b T A → RadialLe Q e o A c) ↔ RadialLe Q e o Z c

/-- Changing the representatives of the raw coefficients has no
    effect on the interval comparison. -/
theorem thermal_cut_window (w : rw_marked Q e o f M D P)
    {T : X → X → X → X → Prop}
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u)
    (raw : ∃ i j d, IntrinsicSum Q e e i ∧ IntrinsicSum Q i e j ∧ IntrinsicSum Q e d o ∧
      am_mul Q e o j Y d ∧ am_mul Q e o i B d)
    (win : ChannelWindow Q e o K L a b G W T) :
    ChannelWindow Q e o K L a b Y B T := by
  obtain ⟨i,j,d,ee,ie,ed,jy,ib⟩ := raw
  have ri := (an_group w).single two ee
  have sj := (an_group w).single three ((ag_rows w ri am_refl am_refl).mpr ie)
  have ud := (an_group w).cancel eu ed am_refl
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have gy := (am_cancel w ps.2 sg (am_move w jy (am_rev sj) am_refl am_refl)).mpr ud
  have wb := (am_cancel w pr.2 rw (am_move w ib (am_rev ri) am_refl am_refl)).mpr ud
  intro x y q R S V H t E C J v U N A F I m nx step row ve loss hit af vu
  obtain ⟨p,l,k,ey,cb,ln,un,pk⟩ := loss
  exact win x y q R S V H t E C J v U N A F I m nx step row ve
    ⟨p,l,k,am_move w ey am_refl (am_rev gy) am_refl,am_move w cb am_refl (am_rev wb) am_refl,
      (ag_rows w am_refl am_refl wb).mpr ln,un,(ag_rows w am_refl am_refl gy).mpr pk⟩ hit af vu

/-- Mutual upper comparison forces equality even for a candidate
    with no prior order or reality declaration. -/
theorem thermal_cut_equal (w : rw_marked Q e o f M D P)
    (xy : RadialLe Q e o x y) (yx : RadialLe Q e o y x) : SameRow Q x y := by
  obtain ⟨p,np,xp⟩ := xy
  obtain ⟨q,nq,yq⟩ := yx
  obtain ⟨d,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  have xd := az_rotate w xp pq yq
  have do' := (an_group w).cancel xd ((rc_add_zero w am_refl).mpr am_refl) am_refl
  have po := (ro_proper w np nq ((ag_rows w am_refl am_refl do').mp pq)).1
  exact (rc_add_zero w po).mp xp

#print axioms ShellTotal
#print axioms thermal_cut_window
#print axioms thermal_cut_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
