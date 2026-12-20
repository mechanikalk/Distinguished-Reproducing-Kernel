import ThermalTotalFamily
import ThermalWeightSign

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

/-- A finite measured difference at one specified input. -/
def ShellLossAt (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b : X) (T : X → X → X → X → Prop) (x A : X) : Prop :=
  ∃ y q R S V I F, WeightedStep Q e o K L a b x y q R S V ∧
    T R S I F ∧ IntrinsicSum Q A F I

/-- The two measurements must use the very same diagonal output.
    Neither a total nor any normalized mode enters this observation. -/
def EmittedProduct (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b c : X) (T S : X → X → X → X → Prop) (v : X) : Prop :=
  ∃ z x A B, K z z x ∧ ShellLossAt Q e o K L a b T x A ∧
    ShellLossAt Q e o K L a c S x B ∧ am_mul Q e o A B v

/-- An actual diagonal output is never the origin. The weight sign
    and the report gap therefore give strict inequalities at both ends. -/
theorem thermal_mass_point (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T : X → X → X → X → Prop}
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a)
    (read : ModeReading Q e o K L a b Y B Z)
    (pb : ro_positive Q e o B) (pz : ro_positive Q e o Z)
    (rep : ReportsFrom Q e o K L a b Y B T)
    (kx : K z z x) (hit : ShellLossAt Q e o K L a b T x A) :
    ro_positive Q e o A ∧ ro_less Q e o A Z := by
  obtain ⟨y,q,R,S,V,I,F,step,h,af⟩ := hit
  have pair := rep R S ⟨x,y,q,V,step⟩ I F h
  obtain ⟨r,s,n,j,m,i,k,l,two,three,bb,nn,jn,sa,_,_,pn,_,_,_,_,_,mk,jl,kn,pos,_⟩ :=
    thermal_rates w ca cb nb
  have pk := pos.mpr (ro_lt_rows w low ((an_group w).single bd bb) am_refl)
  obtain ⟨ky,lb,zb⟩ := (thermal_modes_iff w k' l' ca cb nb two three bb nn jn sa mk jl).mp read
  obtain ⟨_,_,u,_,_,_,au,pu,_⟩ := thermal_report_gap w k' l' nb pz pb zb step pair af
  obtain ⟨⟨t,ry,ri⟩,⟨g,sb,sf⟩⟩ := pair
  have loss : StepLoss Q e o R S Y B A F := ⟨t,g,I,ry,sb,sf,af,ri⟩
  have live : ¬ SameRow Q x o := by
    intro xo
    obtain ⟨v,ev,nv,_⟩ := thermal_output w k' kx
      (ap_compat w (ap_zero w o) (am_rev xo) (am_rev xo) am_refl)
    exact (ro_rise w nv (ro_unit w) (an_swap w ev)).2 am_refl
  exact ⟨((thermal_weight_sign w k' l' two three bb nn jn sa mk jl kn pn pk
    ky lb nb step loss).2 live).1,u,pu,au⟩

#print axioms ShellLossAt
#print axioms EmittedProduct
#print axioms thermal_mass_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
