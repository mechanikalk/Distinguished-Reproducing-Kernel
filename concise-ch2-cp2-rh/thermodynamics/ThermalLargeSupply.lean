import ThermalPassPeriod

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

/-- Cubes of positive scalars at least one form a collection
    with radii above every nonnegative reading. Each such cube
    is itself produced by a matched pair from this collection. -/
theorem thermal_large_supply (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ B' : X → Prop, (∀ r, ro_real_square Q e o r → InsideRadii Q e o B' r) ∧
      ∀ z, B' z → PairedOutputs Q e o K L B' z := by
  let B' := fun z => ∃ a p, ro_real_square Q e o p ∧ IntrinsicSum Q e p a ∧ hs_cube Q e o a z
  have add := (an_group w).reversible.toProbeSum.total
  have rich : ∀ r, ro_real_square Q e o r → InsideRadii Q e o B' r := by
    intro r nr
    obtain ⟨h,er⟩ := add e r
    have ph := ro_rise w nr (ro_unit w) (an_swap w er)
    obtain ⟨d,hd,rd⟩ := denominator_cube w (am_star_axis w (ro_self w ph.1))
    have pd := cube_positive w hd ph
    obtain ⟨s,dd,_⟩ := am_total w rd d
    have ds := norm_pair_axis w (p:=d) ⟨d,ro_self w pd.1,dd⟩
    have ed : RadialLe Q e o e d := by
      obtain ⟨g,eg,ng,_⟩ := cube_loss w (ro_unit w).1 ph
        (show hs_cube Q e o e e from ⟨e,am_one_left,am_one_left⟩) hd er nr
      exact ⟨g,ng,eg⟩
    refine ⟨d,s,⟨h,r,nr,er,hd⟩,ds,?_⟩
    obtain ⟨_,hh,hc⟩ := hd
    exact thermal_strict_weak w (thermal_inside_diagonal w nr er hh hc)
      (thermal_le_scale w pd.1 ed (am_one_right w rd) dd)
  refine ⟨B',rich,?_⟩
  rintro z ⟨a,p,np,ep,az⟩
  have pa := ro_rise w np (ro_unit w) (an_swap w ep)
  have self := ro_self w pa.1
  obtain ⟨n,mul,_⟩ := am_total w (am_star_axis w self) a
  have aa := hs_pair_product w self mul
  obtain ⟨t,tr⟩ := add a a
  obtain ⟨g,pgap⟩ := add p a
  have gap := az_rotate w ep pgap tr
  have pg := ro_rise w np pa pgap
  have eg := thermal_le_trans w (show RadialLe Q e o e a from ⟨p,np,ep⟩)
    ⟨p,np,an_swap w pgap⟩
  obtain ⟨i,nn⟩ := add n n
  obtain ⟨x,r,bx,xx,ir⟩ := rich i (ro_add w (ro_diag w aa) (ro_diag w aa) nn)
  obtain ⟨_,rg,_⟩ := am_total w xx.1 g
  have lt := thermal_strict_weak w ir (thermal_le_scale w (ro_diag w xx) eg
    (am_one_right w xx.1) rg)
  exact .inr (thermal_trace_output w ee kc lp bx xx aa self tr gap pg rg nn lt az)

#print axioms thermal_large_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
