import ParticleLineAxis
import ParticleLineChart

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Compare the section before and after an actual shared motion. -/
def MotionGain (Q : X → X → Prop) (e o : X) (R' F' : X → X → Prop) (h : X) : Prop :=
  ∀ x y a b, R' x y → F' x a → F' y b → am_mul Q e o h a b

/-- Does every shared motion fixing the admitted unit preserve the
    scalar line of the section? No action on the other axis is specified. -/
def UnitLine (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (F' : X → X → Prop) : Prop :=
  ∀ R', TableAction K R' → TableAction L R' → R' e e → ∃ h, MotionGain Q e o R' F' h

/-- Test a proposed exponent by comparing the section gain with
    the motion measured on points perpendicular to the unit. -/
def AxisWeight (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (n : X) (F' : X → X → Prop) : Prop :=
  ∀ R', TableAction K R' → TableAction L R' → R' e e → ∀ s, AxisPhase Q e o R' s →
    ∃ h, rpow_at Q e o s n h ∧ MotionGain Q e o R' F' h

theorem particle_line_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kr : TableAction K R') (fix : R' e e) :
    ∃ s, NormAt Q e o s e ∧ AxisPhase Q e o R' s ∧
      ∀ t, AxisPhase Q e o R' t → SameRow Q t s := by
  obtain ⟨s,unit,act⟩ := particle_line_motion w kc lp kr fix
  refine ⟨s,unit,(particle_line_axis w kc lp kr fix s).mpr ⟨unit,act⟩,?_⟩
  intro t phase
  obtain ⟨other,move⟩ := (particle_line_axis w kc lp kr fix t).mp phase
  exact particle_line_phase_unique w kr other unit move act

theorem particle_line_realize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (unit : NormAt Q e o s e) :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧ AxisPhase Q e o R' s := by
  obtain ⟨R',kr,lr,fix,act⟩ := particle_transverse w kc lp unit
  exact ⟨R',kr,lr,fix,(particle_line_axis w kc lp kr fix s).mpr ⟨unit,act⟩⟩

theorem particle_line_coeff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (chart : SectionChart Q e o f F' a b c d)
    (kr : TableAction K R') (lr : TableAction L R') (fix : R' e e)
    (phase : AxisPhase Q e o R' s) (rh : Aligned Q e h) :
    MotionGain Q e o R' F' h ↔
      (¬ SameRow Q a o → rpow_at Q e o s o h) ∧
      (¬ SameRow Q b o → rpow_at Q e o s e h) ∧
      (¬ SameRow Q c o → rpow_at Q e o s r h) ∧
      (¬ SameRow Q d o → rpow_at Q e o s t h) := by
  obtain ⟨⟨_,_,unit⟩,act⟩ := (particle_line_axis w kc lp kr fix s).mp phase
  have rs := ad_axis w unit
  obtain ⟨p,ss,_⟩ := am_total w rs s
  obtain ⟨q,sp,_⟩ := am_total w rs p
  have one := rpow_one w rs
  have pair := rpow_succ one two ss
  have cube := rpow_succ pair three sp
  have test := particle_line_chart w kc lp two three four order sf chart kr lr act rs ss sp rh
  have same : ∀ {u v x}, rpow_at Q e o s u v →
      ((∃ z, am_mul Q e o v x z ∧ am_mul Q e o h x z) ↔
        (¬ SameRow Q x o → rpow_at Q e o s u h)) := by
    intro u v x pow
    constructor
    · rintro ⟨z,vx,hx⟩ nx
      exact rpow_move w pow am_refl am_refl (particle_action_cancel w nx vx hx)
    intro ok
    obtain ⟨z,vx,_⟩ := am_total w (rpow_axis w pow) x
    refine ⟨z,vx,?_⟩
    rcases ro_cases w x with xo | nx
    · exact am_move w (am_zero_right w rh) am_refl (am_rev xo)
        (am_rev ((am_zero w vx).mpr (.inr xo)))
    exact am_move w vx (rpow_unique w pow (ok nx)) am_refl am_refl
  constructor
  · intro gain
    obtain ⟨ha,hb,hc,hd⟩ := test.mp gain
    exact ⟨(same (rpow_zero rs)).mp ⟨a,am_one_left,ha⟩,(same one).mp hb,
      (same pair).mp hc,(same cube).mp hd⟩
  rintro ⟨ha,hb,hc,hd⟩
  obtain ⟨_,ea,aa⟩ := (same (rpow_zero rs)).mpr ha
  exact test.mpr ⟨am_move w aa am_refl am_refl (am_congr w ea am_one_left am_refl am_refl),
    (same one).mpr hb,(same pair).mpr hc,(same cube).mpr hd⟩

#print axioms MotionGain
#print axioms UnitLine
#print axioms AxisWeight
#print axioms particle_line_phase
#print axioms particle_line_realize
#print axioms particle_line_coeff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
