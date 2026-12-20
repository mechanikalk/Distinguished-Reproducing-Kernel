import ThermalFactorSurplus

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

/-- The two factors also determine a sum and a product. This
    intermediate case is derived after the second multiplication. -/
def FactorPair (Q : X → X → Prop) (e o r : X) (allow : X → Prop) (A B : X) : Prop :=
  ∃ x y E N, allow x ∧ allow y ∧ (∃ z, hs_pair Q e o true e z e z x) ∧
    (∃ z, hs_pair Q e o true e z e z y) ∧ IntrinsicSum Q x y E ∧ am_mul Q e o x y N ∧
    ShiftFit Q e o e E N A ∧ ShiftFit Q e o r E N B

variable {allow : X → Prop}

theorem thermal_factor_pair (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (ax : allow x) (ay : allow y)
    (sx : ShellFactor Q e o x u v) (sy : ShellFactor Q e o y a b)
    (ua : am_mul Q e o u a A) (vb : am_mul Q e o v b B) :
    FactorPair Q e o r allow A B := by
  obtain ⟨i,xx,ei,_⟩ := thermal_factor_expand w sx
  obtain ⟨j,yy,ej,_⟩ := thermal_factor_expand w sy
  obtain ⟨E,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  obtain ⟨N,prod,_⟩ := am_total w (thermal_factor_axis w sx.1).2 y
  exact ⟨x,y,E,N,ax,ay,sx.1,sy.1,xy,prod,
    thermal_fit_product w xy prod am_one_left sx.2.1 am_one_left sy.2.1 ua,
    thermal_fit_product w xy prod (thermal_twice w two xx) ei (thermal_twice w two yy) ej vb⟩

/-- For two form diagonals, the product dominates each input.
    Hence x+y+N ≤ 3N. This is the entry condition for the third step. -/
theorem thermal_factor_third (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (pair : FactorPair Q e o r allow A B)
    (step : ShellFactor Q e o x u v) (ua : am_mul Q e o u A C)
    (vb : am_mul Q e o v B E) : FactorSurplus Q e o C E := by
  obtain ⟨y,z,F,N,_,_,hy,hz,yz,prod,first,second⟩ := pair
  obtain ⟨d,l,fn',diff⟩ := thermal_factor_differences w two first second
  obtain ⟨py,ry⟩ := thermal_factor_axis w hy
  obtain ⟨pz,rz⟩ := thermal_factor_axis w hz
  obtain ⟨a,ea,pa⟩ := (shell_compact_range w).mp hy
  obtain ⟨b,eb,pb⟩ := (shell_compact_range w).mp hz
  have ey : RadialLe Q e o e y := ⟨a,pa,ea⟩
  have yn := thermal_le_scale w py.1 ⟨b,pb,eb⟩ (am_one_right w ry) prod
  have zn := thermal_le_scale w pz.1 ey (am_one_right w rz) (aq_comm w prod rz)
  have nd := ro_add w (ro_add w py.1 pz.1 yz) (ro_product w py.1 pz.1 prod) fn'
  refine thermal_factor_enter w diff nd (thermal_le_trans w ey yn) ?_ step ua vb
  intro j k nn nj
  exact thermal_le_add w (thermal_le_add w yn zn yz nn) (thermal_le_same w am_refl)
    fn' (an_swap w nj)

/-- The actual pair has d=N+x+y with x+y strictly above the unit.
    The comparison survives changes of representatives. -/
theorem thermal_factor_exclude (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (hx : ∃ z, hs_pair Q e o true e z e z x)
    (hy : ∃ z, hs_pair Q e o true e z e z y)
    (xy : IntrinsicSum Q x y E)
    (first : ShiftFit Q e o e E N A) (second : ShiftFit Q e o r E N B) :
    ¬ FactorSurplus Q e o A B := by
  rintro ⟨a,b,c,t,other,_,_,be,at'⟩
  obtain ⟨d,l,en,diff⟩ := thermal_factor_differences w two first second
  obtain ⟨da,nb⟩ := thermal_factor_identify w two diff other
  have ba := (ag_rows w nb am_refl da).mp (an_swap w en)
  have le := thermal_le_cancel w ba be at'
  obtain ⟨p,ep,np⟩ := (shell_compact_range w).mp hx
  have lt : ro_less Q e o x E := ⟨y,(thermal_factor_axis w hy).1,xy⟩
  have ee := thermal_le_lt w le (thermal_le_lt w ⟨p,np,ep⟩ lt)
  exact ro_strict w ee am_refl

#print axioms FactorPair
#print axioms thermal_factor_pair
#print axioms thermal_factor_third
#print axioms thermal_factor_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
