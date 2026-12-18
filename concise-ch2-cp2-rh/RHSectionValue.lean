import RHSectionSpan
import RHFrameAdjoint
import RHShellScale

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
variable {R S T : X → X → Prop} {A B C E F G H I J N U V W Y Z : X}

variable {Dmn : X → Prop} {W : X → X → X → Prop}

/-- A witnessed graph on the permitted domain has one exact scalar value
    there. It has no values off that domain. -/
theorem section_value (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (all : ∀ x t, ∃ a, W x t a)
    (axis : ∀ x t a, W x t a → Aligned Q e a)
    (single : ∀ x t a b, W x t a → W x t b → SameRow Q a b)
    (sec : SectionSpan Q e o Dmn W S) (x : X) :
    (Dmn x → ∃ a, S x a) ∧ (∀ a, S x a → Dmn x ∧ Aligned Q e a) ∧
      (∀ a b, S x a → S x b → a = b) := by
  refine sec (fun F => (Dmn x → ∃ a, F x a) ∧ (∀ a, F x a → Dmn x ∧ Aligned Q e a) ∧
    (∀ a b, F x a → F x b → a = b)) ?_ ?_ ?_ ?_
  · intro t _
    refine ⟨?_,fun _ h => ⟨h.1,axis _ _ _ h.2⟩,fun _ _ h g =>
      pin (rw_exact pin (axis _ _ _ g.2)) (single _ _ _ _ h.2 g.2)⟩
    intro h
    obtain ⟨a,v⟩ := all x t
    exact ⟨a,h,v⟩
  · rintro a F ra ⟨tot,ax,eq⟩
    refine ⟨?_,?_,?_⟩
    · intro h
      obtain ⟨b,hb⟩ := tot h
      obtain ⟨c,ab,_⟩ := am_total w ra b
      exact ⟨c,b,hb,ab⟩
    · rintro _ ⟨_,hb,ab⟩
      exact ⟨(ax _ hb).1,am_closed w ab (ax _ hb).2⟩
    rintro _ _ ⟨b,hb,ab⟩ ⟨c,hc,ac⟩
    have bc := eq b c hb hc
    subst c
    exact pin (rw_exact pin (am_closed w ac (ax b hb).2)) (am_congr w ab ac am_refl am_refl)
  · rintro F G ⟨tf,af,ef⟩ ⟨tg,ag,eg⟩
    refine ⟨?_,?_,?_⟩
    · intro h
      obtain ⟨a,ha⟩ := tf h
      obtain ⟨b,hb⟩ := tg h
      obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
      exact ⟨c,a,b,ha,hb,ab⟩
    · rintro _ ⟨_,_,ha,hb,ab⟩
      exact ⟨(af _ ha).1,an_sum_axis w (af _ ha).2 (ag _ hb).2 ab⟩
    rintro _ _ ⟨a,b,ha,hb,ab⟩ ⟨c,d,hc,hd,cd⟩
    have ca := ef c a hc ha
    have db := eg d b hd hb
    subst c
    subst d
    exact pin (rw_exact pin (an_sum_axis w (af a ha).2 (ag b hb).2 cd)) ((an_group w).single ab cd)
  rintro F G ⟨tot,ax,eq⟩ same
  refine ⟨?_,fun a h => ax a ((same x a).mpr h),
    fun a b h g => eq a b ((same x a).mpr h) ((same x b).mpr g)⟩
  intro bx
  obtain ⟨a,fa⟩ := tot bx
  exact ⟨a,(same x a).mp fa⟩

theorem action_ball (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (r : TableAction K R) : KeepsDomain (rball Q e o) R := by
  intro x y xy
  obtain ⟨a,xx,_⟩ := ap_total w x x
  obtain ⟨m,h⟩ := hs_total w false am_unit am_unit x x
  have yy := (hs_action_linear w k' l' r).1 xy xy xx
  have eq := (shell_equations (p:=o) (m:=m) w xx).2.mp h
  exact (hs_ball w h).trans ((hs_ball w
    ((shell_equations (p:=o) (m:=m) w yy).2.mpr eq)).symm)

theorem section_rows (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    TableAction K (SameRow Q) ∧ TableAction L (SameRow Q) := by
  have g : TableAction K (SameRow Q) := hs_pair_to_action w k' l'
    (fun x => ⟨x,am_refl⟩) am_trans (fun a b h => ap_compat w h a b am_refl)
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  exact ⟨g,(hs_same_group sol _).2.mp g⟩

#print axioms section_value
#print axioms action_ball
#print axioms section_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
