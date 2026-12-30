import ThermalCutJump
import ThermalCutReference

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

/-- Every input admits a report and a difference. -/
theorem thermal_cut_read (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T : X → X → X → X → Prop}
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (cover : ChannelCoverage Q e o K L a b T) (x : X) :
    ∃ A, ShellLossAt Q e o K L a b T x A := by
  obtain ⟨y,q,R,S,V,step⟩ := thermal_step_exists w k' l' ca cb x
  obtain ⟨I,F,hit⟩ := cover R S ⟨x,y,q,V,step⟩
  obtain ⟨A,fa⟩ := (an_group w).reversible.onto F I
  exact ⟨A,y,q,R,S,V,I,F,step,hit,an_swap w fa⟩

/-- There is a fixed positive gap on every pair of successive
    emissions. Subtract it from any upper bound to get a strictly
    smaller upper bound. No growth law or count cofinality is used. -/
theorem thermal_cut_descent (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T : X → X → X → X → Prop}
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (bn : IntrinsicSum Q b b n)
    (hot : SameRow Q a n ∨ ro_less Q e o a n)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u)
    (cover : ChannelCoverage Q e o K L a b T)
    (law : ChannelComposition Q e o K L a b T)
    (win : ChannelWindow Q e o K L a b G W T) :
    ∃ A, ro_positive Q e o A ∧
      (∀ i z d B C h, K i i z → K z z d → ShellLossAt Q e o K L a b T z B →
        ShellLossAt Q e o K L a b T d C → IntrinsicSum Q B A h → ro_less Q e o h C) ∧
      ∀ Z, (∀ B, EmittedLoss Q e o K L a b T B → RadialLe Q e o B Z) →
        ∃ c, IntrinsicSum Q c A Z ∧ ro_less Q e o c Z ∧
          ∀ B, EmittedLoss Q e o K L a b T B → RadialLe Q e o B c := by
  obtain ⟨x,y,q,R,S,V,d,A,F,I,nx,kd,dr,step,pair,af,pa,pf⟩ :=
    thermal_cut_reference w k' l' ca cb na nb bn hot two three eu sg rw cover law win
  have jump := fun i z d' B C h (kz : K i i z) (kd' : K z z d')
      (one : ShellLossAt Q e o K L a b T z B) (last : ShellLossAt Q e o K L a b T d' C)
      (ba : IntrinsicSum Q B A h) =>
    thermal_cut_jump w k' l' ca cb nb bn hot two three eu sg rw cover law win
      nx step pair af pa pf kd dr kz kd' one last ba
  refine ⟨A,pa,jump,?_⟩
  intro Z upper
  obtain ⟨c,ac⟩ := (an_group w).reversible.onto A Z
  refine ⟨c,an_swap w ac,⟨A,pa,an_swap w ac⟩,?_⟩
  rintro B ⟨i,z,y',q',R',S',V',I',F',kz,first,hit,bf⟩
  have one : ShellLossAt Q e o K L a b T z B := ⟨y',q',R',S',V',I',F',first,hit,bf⟩
  obtain ⟨d',kd',_⟩ := (compact_entries w k').2.2 z
  obtain ⟨C,last⟩ := thermal_cut_read w k' l' ca cb cover d'
  obtain ⟨h,ba⟩ := (an_group w).reversible.toProbeSum.total B A
  have hc := jump i z d' B C h kz kd' one last ba
  obtain ⟨Y,Q',U,L',W',J,f',final,pair',cf⟩ := last
  have cz := upper C ⟨z,d',Y,Q',U,L',W',J,f',kd',final,pair',cf⟩
  exact thermal_le_cancel w (an_swap w ba) ac (thermal_weak (thermal_strict_weak w hc cz))

#print axioms thermal_cut_read
#print axioms thermal_cut_descent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
