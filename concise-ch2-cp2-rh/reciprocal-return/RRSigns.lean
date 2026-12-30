import RRView

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P T R W : X → X → Prop}
variable {e o f a b h n u v x y : X} {K L : X → X → X → Prop}

/-- A blank view cannot reproduce this same target. The contradiction
    uses a column allowed by the original scalar restriction. -/
theorem rr_sign_live (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (t : SameViews Q T) (first : RRReads Q e h T)
    (ok : SameViews Q W ∨ ∀ i j, ¬ W i j) (other : RRReads Q e h W) : SameViews Q W := by
  rcases ok with live | blank
  · exact live
  have q := views_self Q
  obtain ⟨a,ea,hit⟩ := overlap_hit sym ee (views_product sym t (views_product sym q t))
  obtain ⟨_,_,j,_,bad⟩ := (other.2 Q q a ea).mp ((first.2 Q q a ea).mpr hit)
  exact (blank j a bad).elim

/-- The two tables agree on the full return for h but disagree at (n,e).
    Every allowed witness for that h agrees cell by cell with one of them.
    The orientation test concerns the first image. -/
def RRSignPair (Q : X → X → Prop) (e o n u h : X) : Prop :=
  ∃ v T R, IntrinsicSum Q u v o ∧ ¬ SameRow Q u v ∧
    SameViews Q T ∧ SameViews Q R ∧
    (∀ a, T e a ↔ Q u a) ∧ (∀ a, R e a ↔ Q v a) ∧
    T n e ∧ ¬ R n e ∧ RRReads Q e h T ∧ RRReads Q e h R ∧
    ∀ W, (SameViews Q W ∨ ∀ i j, ¬ W i j) → RRReads Q e h W →
      SameViews Q W ∧
      ((∀ i j, W i j ↔ T i j) ∨ (∀ i j, W i j ↔ R i j)) ∧
      (W n e ↔ ∃ x, ro_positive Q e o x ∧ ∀ a, W e a ↔ Q x a) ∧
      ∀ S, SameViews Q S → ∀ a, S h a ↔ ReadThrough Q W (ReadThrough Q S W) e a

theorem rr_sign_pair (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e)
    (init : RRInitial Q e o n h) : RRSignPair Q e o n u h := by
  obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local (polar_recover sol ee)
  have sym := bare_symmetric bare
  have uu := (rr_initial w pn nu).mp init
  have pu := cut_inverse w pn nu
  have g := an_group w
  obtain ⟨m,em,_⟩ := g.inverse e
  obtain ⟨v,uv,_⟩ := g.inverse u
  have diff : ¬ SameRow Q u v :=
    fun eq => pu.2 (ro_proper w pu.1 (ro_pos_transfer w pu eq).1 uv).1
  have mm := (an_left w em).mpr (an_swap w em)
  have mu := (an_left w em).mpr uv
  have vv := aq_quad w mm uu mu mu am_one_left
  obtain ⟨T,undo⟩ := rr_undo_exists w sym pn nu
  have t := rr_undo_live ee undo
  have eu := rr_undo_unit w sym ee pn nu undo
  obtain ⟨H,G,p,ev,_⟩ := vv.resolve_left
    (fun z => pu.2 (((am_zero w uu).mp z.2).elim id id))
  obtain ⟨R,r,row,_⟩ := views_table sym (repeat_paired.mpr (am_exact w p))
  have rev := row e v ev
  have first := (rr_sign_square w sol ee t eu).mpr uu
  have second := (rr_sign_square w sol ee r rev).mpr vv
  have no : ¬ R n e := by
    intro hit
    have back : RRUndo Q e n R :=
      (rr_undo_hit sym ee (ad_axis w nu)).mpr ⟨.inl r,hit⟩
    exact diff (fun a => (rr_undo_unit w sym ee pn nu back a).symm.trans (rev a))
  refine ⟨v,T,R,uv,diff,t,r,eu,rev,(undo.2 e).mpr ee,no,first,second,?_⟩
  intro W ok read
  have live := rr_sign_live sym ee t first ok read
  obtain ⟨x,ex⟩ := (views_paired sym live).1.1 e
  have xx := (rr_sign_square w sol ee live ex).mp read
  have roots := rr_square_split w uu xx
  refine ⟨live,?_,?_,rr_sign_full w sol ee live ex xx⟩
  · rcases roots with ux | minus
    · exact .inl (pencil_pin bare ret ee live t
        (fun a => (ex a).trans ((ux a).symm.trans (eu a).symm)))
    have xv := g.cancel minus uv am_refl
    exact .inr (pencil_pin bare ret ee live r
      (fun a => (ex a).trans ((xv a).trans (rev a).symm)))
  · constructor
    · intro hit
      have back : RRUndo Q e n W :=
        (rr_undo_hit sym ee (ad_axis w nu)).mpr ⟨ok,hit⟩
      exact ⟨u,pu,rr_undo_unit w sym ee pn nu back⟩
    · rintro ⟨y,py,ey⟩
      have yy := (rr_sign_square w sol ee live ey).mp read
      have uy := (rr_square_split w uu yy).resolve_right
        (fun neg => pu.2 (ro_proper w pu.1 py.1 neg).1)
      have back : RRUndo Q e n W := (rr_undo_iff w sym ee pn nu).mpr
        ⟨live,fun a => (ey a).trans (uy a).symm⟩
      exact (back.2 e).mpr ee

def RRSigns (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ n, ro_positive Q e o n →
    (∃ u h, am_mul Q e o n u e ∧ RRInitial Q e o n h) ∧
    ∀ u h, am_mul Q e o n u e → RRInitial Q e o n h → RRSignPair Q e o n u h

theorem rr_signs (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e) : RRSigns Q e o := by
  intro n pn
  obtain ⟨u,ru,_,_,nu,_⟩ := am_inverse w (am_star_axis w (ro_self w pn.1)) pn.2
  obtain ⟨h,uu,_⟩ := am_total w ru u
  exact ⟨⟨u,h,nu,(rr_initial w pn nu).mpr uu⟩,fun _ _ => rr_sign_pair w sol ee pn⟩

#print axioms rr_sign_live
#print axioms RRSignPair
#print axioms rr_sign_pair
#print axioms RRSigns
#print axioms rr_signs

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
