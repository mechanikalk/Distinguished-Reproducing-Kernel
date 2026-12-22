import RRAction
import RRSigns

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {W : X → X → X → Prop} {T U : X → X → Prop}

/-- The same view advances the first order and reproduces the base.
    This condition refers only to the observed graph and the return. -/
def RRSameAction (Q : X → X → Prop) (e o : X) (W : X → X → X → Prop) : Prop :=
  ∃ T, SameViews Q T ∧ RRStepView Q e o W T ∧
    ∀ h, W o o h → RRReads Q e h T

/-- Existence and uniqueness of the action, with no sign or target
    condition imposed on candidate views. -/
def RRSelected (Q : X → X → Prop) (e o n : X) (W : X → X → X → Prop) : Prop :=
  RRDivision Q e o n W ∧ (∃ U, SameViews Q U ∧ RRReads Q e n U) ∧
  (∃ T, SameViews Q T ∧ RRStepView Q e o W T ∧
    ∀ R, SameViews Q R → RRStepView Q e o W R → ∀ x y, R x y ↔ T x y) ∧
  (∀ U T, SameViews Q U → RRReads Q e n U → SameViews Q T →
    (RRStepView Q e o W T ↔ RRNeutral Q U T) ∧
    ∀ k j i t x, rc_count Q e o k → rc_count Q e o j → IntrinsicSum Q k e i →
      W k j t → W i j x →
      (∀ a, T t a ↔ ReadThrough Q U (ReadThrough Q T U) x a) ∧
      ((∃ a, T t a ∧ Q x a) ↔ (∃ a, Q x a) ∧ RRNeutral Q U T) ∧
      ((∀ a, T t a ↔ Q x a) ↔ Origin Q x ∨ RRNeutral Q U T)) ∧
  ∀ T, SameViews Q T → RRStepView Q e o W T →
    ∀ h, RRReads Q e h T ↔ RRInitial Q e o n h

theorem rr_selected (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (pn : ro_positive Q e o n) (steps : RRDivision Q e o n W) :
    RRSelected Q e o n W := by
  have contact := ((rr_contact_law w sol ee).2 n pn).1
  obtain ⟨U,u,read⟩ := contact.1
  obtain ⟨T,t,_,all,unique,_⟩ := contact.2.2.2
  have act := (rr_step_view_iff w sol ee steps u read t).mpr (all U u read)
  refine ⟨steps,⟨U,u,read⟩,⟨T,t,act,?_⟩,?_,?_⟩
  · intro R r action
    have eq := unique U R u read r
    exact eq.2.mp (eq.1.mp ((rr_step_view_iff w sol ee steps u read r).mp action))
  · intro V R v rd r
    refine ⟨rr_step_view_iff w sol ee steps v rd r,?_⟩
    intro k j i z x ck cj ki wz wx
    have nx := steps.2 k j i z x ck cj ki wz wx
    exact ⟨rr_transport w sol ee v rd r nx,rr_one_entry w sol ee v rd r nx,rr_transition w sol ee v rd r nx⟩
  · intro R r action h
    have hit := (unique U R u read r).1.mp ((rr_step_view_iff w sol ee steps u read r).mp action)
    have rn := am_star_axis w (ro_self w pn.1)
    obtain ⟨b,_,_,_,nb,_⟩ := am_inverse w rn pn.2
    have sym := bare_symmetric (polar_recover sol ee).2.1
    exact rr_view_iff w sol ee pn nb ((rr_undo_hit sym ee rn).mpr ⟨.inl r,hit⟩)

/-- Among all splits the same-view condition fixes precisely the
    arithmetic graph. A zero base is ruled out in the proof. -/
theorem rr_same_iff (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e)
    (ub : IntrinsicSum Q u b e) (split : RRSplit Q e o u b h W) :
    RRSameAction Q e o W ↔ ∀ k j t, rc_count Q e o k → rc_count Q e o j →
      (W k j t ↔ RRWeight Q e o n k j t) := by
  have pu := cut_inverse w pn nu
  have ru := am_star_axis w (ro_self w pu.1)
  obtain ⟨d,uu,_⟩ := am_total w ru u
  have native := rr_native_split w pn nu ub ((rr_initial w pn nu).mpr uu)
  refine Iff.trans ?_ (rr_split_equal w ru (az_diff_axis w ru am_unit ub) split native).symm
  have get : ¬ Origin Q h → RRSelected Q e o n W :=
    fun nh => rr_selected w sol ee pn (rr_split_division w nu ru nh split)
  constructor
  · rintro ⟨T,t,act,base⟩
    have read := base h ((split.1 o o h am_refl am_refl).mpr am_refl)
    have sym := bare_symmetric (polar_recover sol ee).2.1
    obtain ⟨a,ea,hit⟩ := overlap_hit sym ee (views_product sym t (views_product sym (views_self Q) t))
    have ha := (read.2 Q (views_self Q) a ea).mpr hit
    have chosen := get (fun blank => blank a ha)
    have init := (chosen.2.2.2.2 T t act h).mp read
    exact am_congr w ((rr_initial w pn nu).mp init) uu am_refl am_refl
  · intro hd
    have nh : ¬ Origin Q h := by
      intro blank
      have dz := am_trans (am_rev hd) ((am_is_zero w).mp blank)
      exact pu.2 (((am_zero w uu).mp dz).elim id id)
    have chosen := get nh
    obtain ⟨T,t,act,_⟩ := chosen.2.2.1
    refine ⟨T,t,act,?_⟩
    intro r wr
    have rd := am_trans ((split.1 o o r am_refl am_refl).mp wr) hd
    exact (chosen.2.2.2.2 T t act r).mpr ((rr_initial w pn nu).mpr
      (am_move w uu am_refl am_refl (am_rev rd)))

def RRSignTest (Q : X → X → Prop) (e o n : X) : Prop :=
  ∃ h T R, RRWeight Q e o n o o h ∧ SameViews Q T ∧ SameViews Q R ∧
    RRReads Q e h T ∧ RRReads Q e h R ∧
    RRStepView Q e o (RRWeight Q e o n) T ∧ ¬ RRStepView Q e o (RRWeight Q e o n) R ∧
    ∀ U, SameViews Q U → RRReads Q e n U → RRNeutral Q U T ∧ ¬ RRNeutral Q U R

theorem rr_sign_test (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e)
    (init : RRInitial Q e o n h) (wh : RRWeight Q e o n o o h)
    (chosen : RRSelected Q e o n (RRWeight Q e o n)) : RRSignTest Q e o n := by
  obtain ⟨_,T,R,_,_,t,r,_,_,pos,neg,tp,rp,_⟩ := rr_sign_pair w sol ee pn nu init
  obtain ⟨U,v,rd⟩ := chosen.2.1
  have given := polar_recover sol ee
  have good := (chosen.2.2.2.1 U T v rd t).1.mpr ((rr_neutral_iff given ee v rd t).mpr pos)
  refine ⟨h,T,R,wh,t,r,tp,rp,good,?_,?_⟩
  · exact fun bad => neg ((rr_neutral_iff given ee v rd r).mp ((chosen.2.2.2.1 U R v rd r).1.mp bad))
  · intro V s read
    exact ⟨(rr_neutral_iff given ee s read t).mpr pos,
      fun back => neg ((rr_neutral_iff given ee s read r).mp back)⟩

def RRSelection (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ n, ro_positive Q e o n →
    RRSelected Q e o n (RRWeight Q e o n) ∧ RRSameAction Q e o (RRWeight Q e o n) ∧
    RRSignTest Q e o n ∧
    (∀ p t x y, IntrinsicSum Q p e n → IntrinsicSum Q x y t →
      am_mul Q e o p x y → am_mul Q e o n x t) ∧
    ∀ u b h W, am_mul Q e o n u e → IntrinsicSum Q u b e → RRSplit Q e o u b h W →
      (¬ Origin Q h → RRSelected Q e o n W) ∧
      (RRSameAction Q e o W ↔ ∀ k j t, rc_count Q e o k → rc_count Q e o j →
        (W k j t ↔ RRWeight Q e o n k j t))

theorem rr_selection (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e) : RRSelection Q e o := by
  intro n pn
  obtain ⟨u,h,nu,init⟩ := (rr_signs w sol ee n pn).1
  have pu := cut_inverse w pn nu
  have ru := am_star_axis w (ro_self w pu.1)
  have uu := (rr_initial w pn nu).mp init
  have live : ¬ Origin Q h := fun blank =>
    pu.2 (((am_zero w uu).mp ((am_is_zero w).mp blank)).elim id id)
  obtain ⟨b,ub⟩ := (an_group w).reversible.onto u e
  have native := rr_native_split w pn nu ub init
  have chosen := rr_selected w sol ee pn (rr_split_division w nu ru live native)
  have same := (rr_same_iff w sol ee pn nu ub native).mpr (fun _ _ _ _ _ => Iff.rfl)
  have wh := (native.1 o o h am_refl am_refl).mpr am_refl
  refine ⟨chosen,same,rr_sign_test w sol ee pn nu init wh chosen,
    fun _ _ _ _ => rr_index_product w,?_⟩
  intro x y d W nx xy split
  exact ⟨fun nd => rr_selected w sol ee pn (rr_split_division w nx
    (am_star_axis w (ro_self w (cut_inverse w pn nx).1)) nd split),
    rr_same_iff w sol ee pn nx xy split⟩

#print axioms RRSameAction
#print axioms RRSelected
#print axioms rr_selected
#print axioms rr_same_iff
#print axioms RRSignTest
#print axioms rr_sign_test
#print axioms RRSelection
#print axioms rr_selection

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
