import RHFrameAction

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

/-- An equal diagonal in either table already determines the full orbit.
    The second branch includes the totalized pole of the partner table. -/
theorem shell_orbit (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xx : ap_value Q e o x x n) :
    ((∃ z, K x x z ∧ K y y z) ∨ (∃ z, L x x z ∧ L y y z) ↔ ap_value Q e o y y n) ∧
    (ap_value Q e o y y n ↔ ∃ R, TableAction K R ∧ TableAction L R ∧ R x y) ∧
    ((∃ R, TableAction K R ∧ TableAction L R ∧ R x y) →
      (∀ a, K x x a ↔ K y y a) ∧ (∀ b, L x x b ↔ L y y b)) := by
  have move (yy : ap_value Q e o y y n) :
      ∃ R, TableAction K R ∧ TableAction L R ∧ R x y := by
    rcases ro_cases w n with z|live
    · have xy := am_trans ((ah_anisotropic w xx).mp z) (am_rev ((ah_anisotropic w yy).mp z))
      have act := (hs_phase_central w k' l' am_star_one am_one_left
        (R:=am_mul Q e o e) (fun _ _ => Iff.rfl)).1
      have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
      exact ⟨_,act,(hs_same_group sol _).2.mp act,am_move w am_one_left am_refl am_refl xy⟩
    obtain ⟨_,s,_⟩ := frame_complete w xx live
    obtain ⟨_,t,_⟩ := frame_complete w yy live
    obtain ⟨R,h,g,xy,_⟩ := frame_action w k' l' s t
    exact ⟨R,h,g,xy⟩
  refine ⟨⟨?_,?_⟩,⟨move,?_⟩,?_⟩
  · rintro (h|h)
    · exact hs_single_diagonal w (.inl k') h xx
    exact hs_single_diagonal w (.inr l') h xx
  · intro yy
    obtain ⟨R,h,_,xy⟩ := move yy
    obtain ⟨z,kx,_⟩ := (ac_total w x x).1
    have val := (k' x x z).mpr kx
    exact .inl ⟨z,val,(h.compares xy xy z).mp val⟩
  · rintro ⟨R,h,_,xy⟩
    exact (hs_action_linear w k' l' h).1 xy xy xx
  rintro ⟨R,h,g,xy⟩
  exact ⟨h.compares xy xy,g.compares xy xy⟩

theorem frame_origin (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (a : TableAction K R) (z : SameRow Q x o) : R x x := by
  obtain ⟨y,xy⟩ := a.total x
  have xx := ap_null w ((am_is_zero w).mpr z) x
  have yo := (ah_anisotropic w ((hs_action_linear w k' l' a).1 xy xy xx)).mp am_refl
  exact a.respects am_refl ((hs_point_rows w k' l' y x).2.mp (am_trans yo (am_rev z))) xy

/-- Holding the first direction fixed leaves just a unit phase on the
    second. Read it by dividing one mixed entry by the common diagonal. -/
theorem frame_phase (w : rw_marked Q e o f M D P)
    (s : PlaneFrame Q e o n u v) (t : PlaneFrame Q e o n u y) :
    ∃ a, NormAt Q e o a e ∧ am_mul Q e o a v y := by
  obtain ⟨m,yv,_⟩ := ap_total w y v
  obtain ⟨a,an'⟩ := ap_divide w s.2.1.1 yv.1 s.1
  have ra := ad_axis w an'
  obtain ⟨p,av,_⟩ := am_total w ra v
  have pv := ap_linear w s.2.2.1 av an'
  have pu := ap_linear w (ap_swap w s.2.2.2 am_star_zero) av (am_zero_right w ra)
  have py := frame_separates w s pu (ap_swap w t.2.2.2 am_star_zero) pv yv
  have ay := am_move w av am_refl am_refl py
  obtain ⟨g,b,ab,prod⟩ := scalar_norm w ra
  obtain ⟨h,gn,_⟩ := am_total w (am_closed w prod (am_star_axis w (am_star_rev w ab))) n
  have hn := ap_unique w (aq_norm w s.2.2.1 ay ab prod gn) t.2.2.1
  have ge := (am_cancel w s.1 (aq_comm w gn s.2.1.1) (am_one_right w s.2.1.1)).mpr hn
  exact ⟨a,⟨b,ab,am_move w prod am_refl am_refl ge⟩,ay⟩

theorem frame_twist (w : rw_marked Q e o f M D P)
    (s : PlaneFrame Q e o n u v) (unit : NormAt Q e o a e) (av : am_mul Q e o a v y) :
    PlaneFrame Q e o n u y := by
  obtain ⟨b,ab,prod⟩ := unit
  exact ⟨s.1,s.2.1,aq_norm w s.2.2.1 av ab prod am_one_left,
    aq_second w s.2.2.2 ab av (am_zero_right w (ad_axis w (am_reverse w prod)))⟩

#print axioms shell_orbit
#print axioms frame_origin
#print axioms frame_phase
#print axioms frame_twist
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
