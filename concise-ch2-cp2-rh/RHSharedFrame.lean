import RHFrameMarker
import RHRawScale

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
variable {R S T : X → X → Prop}

/-- The joint diagonal and orbit laws. The common scale test uses
    the raw outputs, before taking any quotient or root. -/
def SharedFrame (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  ShellLaws Q e o K L ∧ ShellLimit Q e o ∧
  (∀ x y a b p q c, K x x a → L x x b → K y y p → L y y q →
    am_mul Q e o c a p → am_mul Q e o c b q → c = e ∧ a = p ∧ b = q) ∧
  (∀ R, TableAction K R ↔ TableAction L R) ∧
  (∀ x R, TableAction K R → SameRow Q x o → R x x) ∧
  (∀ x y n, ap_value Q e o x x n →
    ((∃ z, K x x z ∧ K y y z) ∨ (∃ z, L x x z ∧ L y y z) ↔ ap_value Q e o y y n) ∧
    (ap_value Q e o y y n ↔ ∃ R, TableAction K R ∧ TableAction L R ∧ R x y)) ∧
  ∀ u n, ap_value Q e o u u n → ¬ SameRow Q n o → ∃ v, PlaneFrame Q e o n u v ∧
    (∀ R, TableAction K R → R u u →
      ∃ a, NormAt Q e o a e ∧ FixLabel Q e o K u v R a ∧
        ∀ b, FixLabel Q e o K u v R b → b = a) ∧
    (∀ a, NormAt Q e o a e → ∃ R, FixLabel Q e o K u v R a ∧ TableAction L R ∧
      ∀ S, FixLabel Q e o K u v S a → Equivalent S R) ∧
    ∀ R S a b c, FixLabel Q e o K u v R a → FixLabel Q e o K u v S b →
      am_mul Q e o a b c → FixLabel Q e o K u v (Chain R S) c

theorem shared_frame (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : SharedFrame Q e o K L := by
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  refine ⟨shell_laws w pin k' l',shell_limit w pin,fun _ _ _ _ _ _ _ => raw_scale w pin k' l',
    fun _ => (hs_same_group sol _).2,fun _ _ => frame_origin w k' l',?_,?_⟩
  · intro x y n xx
    obtain ⟨hit,move,_⟩ := shell_orbit (y:=y) w k' l' xx
    exact ⟨hit,move⟩
  intro u n uu live
  obtain ⟨v,s,_⟩ := frame_complete w uu live
  exact ⟨v,s,fun _ => fix_classify w pin k' l' s,fun _ => fix_realize w k' l' s,
    fun _ _ _ _ _ => fix_compose w k' l'⟩

/-- Finite evaluation is a scalar-valued function on the specified domain. -/
def ValueLaws (Q : X → X → Prop) (e o : X) (B : X → Prop) (W : X → X → X → Prop) :=
  (∃ F, SectionSpan Q e o B W F) ∧ ∀ F, SectionSpan Q e o B W F → ∀ x,
    (B x → ∃ a, F x a) ∧ (∀ a, F x a → B x ∧ Aligned Q e a) ∧
      (∀ a b, F x a → F x b → a = b)

theorem value_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ValueLaws Q e o (fun _ => True) K ∧ ValueLaws Q e o (rball Q e o) L := by
  have kt : ∀ x y, ∃ a, K x y a := by
    intro x y
    obtain ⟨a,h,_⟩ := (ac_total w x y).1
    exact ⟨a,(k' x y a).mpr h⟩
  have lt : ∀ x y, ∃ a, L x y a := by
    intro x y
    obtain ⟨a,h,_⟩ := (ac_total w x y).2
    exact ⟨a,(l' x y a).mpr h⟩
  obtain ⟨ka,ks,_⟩ := compact_entries w k'
  obtain ⟨la,ls,_⟩ := partner_entries w l'
  exact ⟨⟨⟨fun x z => True ∧ K x o z,fun _ col _ _ _ => col o True.intro⟩,
      fun _ => section_value w pin kt ka ks⟩,
    ⟨fun x z => rball Q e o x ∧ L x o z,fun _ col _ _ _ => col o (rball_origin w)⟩,
      fun _ => section_value w pin lt la ls⟩

#print axioms SharedFrame
#print axioms shared_frame
#print axioms ValueLaws
#print axioms value_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
