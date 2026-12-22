import RRInitial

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

variable {T R : X → X → Prop}

/-- An admissible view sending the input row to the reference row.
    Keep the original empty alternative until the unit rules it out. -/
def RRUndo (Q : X → X → Prop) (e n : X) (T : X → X → Prop) : Prop :=
  (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧ ∀ a, T n a ↔ Q e a

/-- Precisely the scalar restriction and all tests in the second
    return equality. No scalar operations appear in this test. -/
def RRReads (Q : X → X → Prop) (e h : X) (T : X → X → Prop) : Prop :=
  Contact.A Q e h ∧ ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
    (S h a ↔ ReadThrough Q T (ReadThrough Q S T) e a)

/-- Search for the row reproduced by the undoing view. -/
def RRRaw (Q : X → X → Prop) (e n h : X) : Prop :=
  ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧ T n e ∧ RRReads Q e h T

theorem rr_undo_live (ee : Q e e) (undo : RRUndo Q e n T) : SameViews Q T :=
  undo.1.elim id (fun blank => (blank n e ((undo.2 e).mpr ee)).elim)

/-- A single original entry is equivalent to specifying the full
    inverse row. The input only needs to lie on the reference axis. -/
theorem rr_undo_hit (sym : ∀ x y, Q x y → Q y x) (ee : Q e e) (rn : Aligned Q e n) :
    RRUndo Q e n T ↔ (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧ T n e := by
  constructor
  · exact fun t => ⟨t.1,(t.2 e).mpr ee⟩
  · rintro ⟨ok,hit⟩
    have t := ok.elim id (fun blank => (blank n e hit).elim)
    have pair := repeat_paired.mp (views_paired sym t)
    obtain ⟨x,nx⟩ := pair.1.1 n
    have ex := ge_touch ((pair.1.2.2 nx e).mp rn) ee ((nx e).mp hit)
    exact ⟨ok,fun a => (nx a).trans (ex a).symm⟩

/-- Either orientation of the contact gives the same test at an
    arithmetic input. It is unnecessary to choose a face to read first. -/
theorem rr_hit_swap (w : rw_marked Q e o f M D P)
    (sym : ∀ x y, Q x y → Q y x) (pn : ro_positive Q e o n)
    (ok : SameViews Q T ∨ ∀ i j, ¬ T i j) : T n e ↔ T e n := by
  rcases ok with t | blank
  · have pair := repeat_paired.mp (views_paired sym t)
    obtain ⟨u,eu⟩ := pair.1.1 e
    obtain ⟨x,nx⟩ := pair.1.1 n
    have un : am_mul Q e o u n x := am_of pair eu nx
    have nn := ro_self w pn.1
    have rn := am_star_axis w nn
    exact (nx e).trans ((am_adjoint w nn (aq_comm w un rn)
      (am_one_right w rn)).trans (eu n).symm)
  · exact ⟨fun hn => (blank n e hn).elim,fun he => (blank e n he).elim⟩

/-- Every reciprocal supplies a view, with no simultaneous choice. -/
theorem rr_undo_exists (w : rw_marked Q e o f M D P)
    (sym : ∀ x y, Q x y → Q y x) (pn : ro_positive Q e o n)
    (nu : am_mul Q e o n u e) : ∃ T, RRUndo Q e n T := by
  rcases aq_comm w nu (am_star_axis w (ro_self w (cut_inverse w pn nu).1)) with
    ⟨_,eo⟩ | ⟨H,G,p,_,ne⟩
  · exact ((ro_unit w).2 eo).elim
  obtain ⟨T,t,row,_⟩ := views_table sym (repeat_paired.mpr (am_exact w p))
  exact ⟨T,.inl t,row n e ne⟩

/-- Pinning the image of n pins the image of e. -/
theorem rr_undo_unit (w : rw_marked Q e o f M D P)
    (sym : ∀ x y, Q x y → Q y x) (ee : Q e e) (pn : ro_positive Q e o n)
    (nu : am_mul Q e o n u e) (undo : RRUndo Q e n T) :
    ∀ a, T e a ↔ Q u a := by
  have pair := repeat_paired.mp (views_paired sym (rr_undo_live ee undo))
  obtain ⟨x,ex⟩ := pair.1.1 e
  have xn : am_mul Q e o x n e := am_of pair ex undo.2
  have xu := (am_cancel w pn.2 (aq_comm w xn (ad_axis w nu)) nu).mpr am_refl
  exact fun a => (ex a).trans (xu a)

/-- For a view with first image x, the two appearances of that view
    act by the square of x. This holds on every column. -/
theorem rr_sign_full (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e) (t : SameViews Q T)
    (ex : ∀ a, T e a ↔ Q x a) (xx : am_mul Q e o x x h) :
    ∀ S, SameViews Q S → ∀ a, S h a ↔ ReadThrough Q T (ReadThrough Q S T) e a := by
  obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local (polar_recover sol ee)
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have pair := repeat_paired.mp (views_paired sym t)
  obtain ⟨b,xb⟩ := pair.1.1 x
  have mul : am_mul Q e o x x b := am_of pair ex xb
  have bh := am_congr w mul xx am_refl am_refl
  have xh : ∀ a, T x a ↔ Q h a := fun a => (xb a).trans (bh a)
  intro S s a
  exact ((views_through (views_product sym s t) ex).trans
    ((overlap_commute live bare s t x a).trans (views_through s xh))).symm

/-- The restricted tests of the original return already determine the
    square. They do not require a particular sign for the first image. -/
theorem rr_sign_square (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e) (t : SameViews Q T)
    (ex : ∀ a, T e a ↔ Q x a) : RRReads Q e h T ↔ am_mul Q e o x x h := by
  constructor
  · intro read
    obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local (polar_recover sol ee)
    have pair := repeat_paired.mp (views_paired (bare_symmetric bare) t)
    obtain ⟨d,xd⟩ := pair.1.1 x
    have xx : am_mul Q e o x x d := am_of pair ex xd
    have hd : Contact.Row Q h d := by
      apply pencil_scalar_eq bare ret ee read.1 (frame_direction.mpr (am_closed w xx (ad_axis w xx)))
      intro S s
      have adj := polar_adj bare s
      exact (read.2 _ adj e (frame_direction.mpr am_unit)).trans
        (rr_sign_full w sol ee t ex xx _ adj e).symm
    exact am_move w xx am_refl am_refl (am_rev hd)
  · intro xx
    exact ⟨frame_direction.mpr (am_closed w xx (ad_axis w xx)),
      fun S s a _ => rr_sign_full w sol ee t ex xx S s a⟩

/-- The full sandwich is forced on every column, even though the
    original equality tests only scalar columns. -/
theorem rr_view_full (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e)
    (undo : RRUndo Q e n T) (uu : am_mul Q e o u u h) :
    ∀ S, SameViews Q S → ∀ a, S h a ↔ ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric (polar_recover sol ee).2.1
  exact rr_sign_full w sol ee (rr_undo_live ee undo) (rr_undo_unit w sym ee pn nu undo) uu

/-- Necessity uses just the allowed column e, varying S over the
    transposed views. Sufficiency follows for the full set of tests. -/
theorem rr_view_iff (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e)
    (undo : RRUndo Q e n T) :
    RRReads Q e h T ↔ RRInitial Q e o n h := by
  have sym := bare_symmetric (polar_recover sol ee).2.1
  exact (rr_sign_square w sol ee (rr_undo_live ee undo) (rr_undo_unit w sym ee pn nu undo)).trans
    (rr_initial w pn nu).symm

/-- Without the requirement that this particular view undo n, the
    original existential test has every scalar as a possible target. -/
theorem rr_free_view (sol : rax_solution Q e K L) (ee : Q e e) :
    (∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧ RRReads Q e h T) ↔ Aligned Q e h := by
  constructor
  · exact fun ⟨_,_,test⟩ => frame_direction.mp test.1
  · intro rh
    have eh := frame_direction.mpr rh
    obtain ⟨T,t,ret⟩ := (polar_recover sol ee).2.2 e h ee eh
    exact ⟨T,t,eh,ret⟩

/-- There is no ambiguity concerning which view to use once its
    first image has to be the reciprocal. -/
theorem rr_undo_iff (w : rw_marked Q e o f M D P)
    (sym : ∀ x y, Q x y → Q y x) (ee : Q e e) (pn : ro_positive Q e o n)
    (nu : am_mul Q e o n u e) :
    RRUndo Q e n T ↔ SameViews Q T ∧ ∀ a, T e a ↔ Q u a := by
  constructor
  · exact fun t => ⟨rr_undo_live ee t,rr_undo_unit w sym ee pn nu t⟩
  · rintro ⟨t,eu⟩
    have pair := repeat_paired.mp (views_paired sym t)
    obtain ⟨x,nx⟩ := pair.1.1 n
    have mul : am_mul Q e o u n x := am_of pair eu nx
    have xe := am_congr w (aq_comm w mul (ad_axis w nu)) nu am_refl am_refl
    exact ⟨.inl t,fun a => (nx a).trans (xe a)⟩

def RRViewLaw (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ h, (∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧ RRReads Q e h T) ↔ Aligned Q e h) ∧
  ∀ n, ro_positive Q e o n →
    (∃ T, RRUndo Q e n T) ∧
    (∀ u T, am_mul Q e o n u e → (RRUndo Q e n T ↔ SameViews Q T ∧ ∀ a, T e a ↔ Q u a)) ∧
    (∀ T, RRUndo Q e n T ↔ (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧ T n e) ∧
    (∀ T R, RRUndo Q e n T → RRUndo Q e n R → ∀ x y, T x y ↔ R x y) ∧
    (∀ h, RRRaw Q e n h ↔ RRInitial Q e o n h) ∧
    (∀ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) → (T n e ↔ T e n)) ∧
    ∀ T, RRUndo Q e n T →
      (∀ u, am_mul Q e o n u e → ∀ a, T e a ↔ Q u a) ∧
      (∀ h, RRReads Q e h T ↔ RRInitial Q e o n h) ∧
      ∀ h, RRInitial Q e o n h → ∀ S, SameViews Q S → ∀ a,
        S h a ↔ ReadThrough Q T (ReadThrough Q S T) e a

theorem rr_view_law (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e) : RRViewLaw Q e o := by
  obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local (polar_recover sol ee)
  have sym := bare_symmetric bare
  refine ⟨fun _ => rr_free_view sol ee,?_⟩
  intro n pn
  obtain ⟨u,_,_,_,nu,_⟩ := am_inverse w (am_star_axis w (ro_self w pn.1)) pn.2
  obtain ⟨T,t⟩ := rr_undo_exists w sym pn nu
  refine ⟨⟨T,t⟩,fun _ _ => rr_undo_iff w sym ee pn,
    fun _ => rr_undo_hit sym ee (ad_axis w nu),?_,?_,fun _ => rr_hit_swap w sym pn,?_⟩
  · intro R S r s
    exact pencil_pin bare ret ee (rr_undo_live ee r) (rr_undo_live ee s)
      (fun a => (rr_undo_unit w sym ee pn nu r a).trans (rr_undo_unit w sym ee pn nu s a).symm)
  · intro h
    constructor
    · rintro ⟨R,r,hit,read⟩
      have undo : RRUndo Q e n R := (rr_undo_hit sym ee (ad_axis w nu)).mpr ⟨r,hit⟩
      exact (rr_view_iff w sol ee pn nu undo).mp read
    · exact fun init => ⟨T,t.1,(t.2 e).mpr ee,(rr_view_iff w sol ee pn nu t).mpr init⟩
  · intro R r
    exact ⟨fun _ nx => rr_undo_unit w sym ee pn nx r,fun _ => rr_view_iff w sol ee pn nu r,
      fun _ init => rr_view_full w sol ee pn nu r ((rr_initial w pn nu).mp init)⟩

#print axioms RRUndo
#print axioms RRReads
#print axioms RRRaw
#print axioms rr_undo_live
#print axioms rr_undo_hit
#print axioms rr_hit_swap
#print axioms rr_undo_exists
#print axioms rr_undo_unit
#print axioms rr_sign_full
#print axioms rr_sign_square
#print axioms rr_view_full
#print axioms rr_view_iff
#print axioms rr_free_view
#print axioms rr_undo_iff
#print axioms RRViewLaw
#print axioms rr_view_law

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
