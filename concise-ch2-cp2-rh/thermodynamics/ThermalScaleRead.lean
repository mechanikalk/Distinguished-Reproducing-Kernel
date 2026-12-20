import ThermalPartitionTally
import ThermalCensusComparison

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

/-- Place a trial pair G,N after the reference pair A,F. Compare
    the composed readings to the two actual totals V,W. Here l is
    the number of counted shells of the product. -/
def ScaleRead (Q : X → X → Prop) (e o l d c j V W A F a b G N : X) : Prop :=
  ∃ p q i z r s t g, am_mul Q e o c N p ∧ am_mul Q e o l a q ∧
    IntrinsicSum Q F p i ∧ IntrinsicSum Q V q i ∧
    am_mul Q e o d G z ∧ am_mul Q e o j N r ∧ am_mul Q e o l b s ∧
    IntrinsicSum Q z r t ∧ IntrinsicSum Q A t g ∧ IntrinsicSum Q g s W

/-- A scaled tally determines both readings. The lower term
    determines the mixed contribution before cancelling the upper. -/
theorem thermal_scale_read_unique (w : rw_marked Q e o f M D P)
    (nd : ¬ SameRow Q d o) (nc : ¬ SameRow Q c o)
    (one : ScaleRead Q e o l d c j V W A F a b G N)
    (other : ScaleRead Q e o l d c j V W A F a b x y) :
    SameRow Q G x ∧ SameRow Q N y := by
  obtain ⟨_,_,_,_,_,_,_,_,cn,la,fp,vq,dg,jn,lb,zr,at',gs⟩ := one
  obtain ⟨_,_,_,_,_,_,_,_,cy,la',fp',vq',dx,jy,lb',zr',at'',gs'⟩ := other
  have ii := (an_group w).single ((ag_rows w am_refl (am_congr w la la' am_refl am_refl)
    am_refl).mp vq) vq'
  have ny := (am_cancel w nc cn cy).mpr ((an_group w).cancel
    ((ag_rows w am_refl am_refl ii).mp fp) fp' am_refl)
  have gg := (an_group w).cancel ((ag_rows w (am_congr w lb lb' am_refl am_refl)
    am_refl am_refl).mp (an_swap w gs)) (an_swap w gs') am_refl
  have tt := (an_group w).cancel ((ag_rows w am_refl am_refl gg).mp at') at'' am_refl
  exact ⟨(am_cancel w nd dg dx).mpr ((an_group w).cancel
    ((ag_rows w (am_congr w jn jy am_refl ny) am_refl tt).mp (an_swap w zr))
    (an_swap w zr') am_refl),ny⟩

/-- Compare two measured shells. If their product can be counted,
    its full tally yields the same reading as transport through
    the first shell. -/
theorem thermal_scaled_tally (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ra : am_mul Q e o r a e) (sb : am_mul Q e o s b a)
    (row : ShellRow Q e o K L x k p d c j) (other : ShellRow Q e o K L y h t E C J)
    (first : StepLoss Q e o d c Y B A F) (second : StepLoss Q e o E C Y B G N)
    (kh : am_mul Q e o k h H) (el : IntrinsicSum Q e l H)
    (tally : PartitionTally Q e o l V W) :
    ScaleRead Q e o l d c j V W A F a b G N := by
  obtain ⟨z,H',_,_,_,_,joined,kh',_,de,cc,_⟩ := thermal_step w kc lp row other
  obtain ⟨_,_,_,_,_,_,dg,jn,cn,zr,at',fp,finalLoss⟩ :=
    thermal_loss_product w (thermal_coefficients w kc lp row).2.2.2 de cc first second
  obtain ⟨i,zz,_⟩ := ap_total w z z
  have ei := (shell_equations (m:=o) w zz).1.mp joined.1
  have il := (an_group w).cancel
    ((ag_rows w am_refl am_refl (am_congr w kh' kh am_refl am_refl)).mp ei) el am_refl
  have total := (thermal_tally_iff w kc lp).mp tally
  obtain ⟨_,_,la,lb,vq,gs⟩ := thermal_census_prefix w kc lp two three eu sy rb ra sb total
    z H' _ _ _ _ _ _ (ap_compat w zz am_refl am_refl il) joined finalLoss
  exact ⟨_,_,_,_,_,_,_,_,cn,la,fp,vq,dg,jn,lb,zr,at',gs⟩

#print axioms ScaleRead
#print axioms thermal_scale_read_unique
#print axioms thermal_scaled_tally
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
