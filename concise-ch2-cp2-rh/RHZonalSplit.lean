import RHZonalReflection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- The shifted square of the difference of two complementary readings
    uses exactly the same shift as the count grid. -/
theorem zonal_split_square (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e) (td : IntrinsicSum Q t d s)
    (cz : IntrinsicSum Q c e z) :
    Casimir Q e o s c ↔ am_mul Q e o d d z := by
  have square : ∀ a b, Casimir Q e o s a → IntrinsicSum Q a e b → am_mul Q e o d d b := by
    rintro a b ⟨u,q,x,y,su,prod,neg,xx,yy⟩ ab
    have ut := (an_group w).cancel su st am_refl
    exact shift_square w st (am_move w prod am_refl ut am_refl) neg xx yy ab td
  refine ⟨fun hc => square c z hc cz,?_⟩
  intro dd
  obtain ⟨a,ra,unique⟩ := casimir_total w pin rs
  obtain ⟨b,ab⟩ := (an_group w).reversible.toProbeSum.total a e
  have dd' := square a b ((unique a).mpr rfl) ab
  exact (unique c).mpr (pin (rw_exact pin ra) (rc_injective w cz ab
    (am_congr w dd dd' am_refl am_refl)))

/-- This comparison is downstream of the native development. Quantify
    over the entire recovered axis. No analytic zero, selected packet,
    boundary condition or preferred value of s occurs in the input. -/
def ZonalSplit (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  (∀ s t d c z, Aligned Q e s → IntrinsicSum Q s t e → IntrinsicSum Q t d s →
    IntrinsicSum Q c e z → (Casimir Q e o s c ↔ am_mul Q e o d d z)) ∧
  (∀ s, Aligned Q e s → ∃ c a, (∀ z, Casimir Q e o s z ↔ z = c) ∧
    ZResponse Q e o K L c (ZCoeff Q e o c) ∧
    (∀ A, ZResponse Q e o K L c A → ∀ j b, A j b ↔ ZCoeff Q e o c j b) ∧
    (∀ j, rc_count Q e o j → ∃ b, ZCoeff Q e o c j b ∧ ∀ v, ZCoeff Q e o c j v → v = b) ∧
    ZCoeff Q e o c e a ∧ (∃ r, IntrinsicSum Q a a r ∧ IntrinsicSum Q c r o) ∧
    (∀ u d b, Aligned Q e d → Casimir Q e o u d → ZCoeff Q e o d e b →
      (a = b ↔ c = d) ∧ (c = d ↔ s = u ∨ IntrinsicSum Q s u e)) ∧
    (¬ am_star Q e o s s →
      (∀ j b, ZCoeff Q e o c j b → ¬ SameRow Q b o) ∧
      (am_star Q e o a a ↔ Critical Q e o s) ∧
      ((∀ j b, ZCoeff Q e o c j b → am_star Q e o b b) ↔ Critical Q e o s))) ∧
  (∃ s, Aligned Q e s ∧ ¬ am_star Q e o s s ∧ Critical Q e o s) ∧
  (∃ s, Aligned Q e s ∧ ¬ am_star Q e o s s ∧ ¬ Critical Q e o s)

theorem zonal_split (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ZonalSplit Q e o K L := by
  refine ⟨fun _ _ _ _ _ => zonal_split_square w pin,?_,(line_examples w).1,(line_examples w).2.1⟩
  intro s rs
  obtain ⟨c,rc,one⟩ := casimir_total w pin rs
  have hc := (one c).mpr rfl
  have response := zcoeff_response w pin k' l' rc
  obtain ⟨a,path⟩ := zcoeff_total w pin rc (count_one w)
  refine ⟨c,a,one,response,fun _ => zresponse_unique w pin k' l' rc,?_,path,
    zonal_linear w pin rc path,fun _ _ _ rd hu => zonal_fibre w pin hc hu rc rd path,
    fun nr => ⟨fun _ _ => zonal_nontermination w pin hc nr,zonal_critical w pin hc nr rc path⟩⟩
  intro j hj
  obtain ⟨b,p⟩ := zcoeff_total w pin rc hj
  exact ⟨b,p,fun _ other => zcoeff_single w pin other p⟩

#print axioms zonal_split_square
#print axioms ZonalSplit
#print axioms zonal_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
