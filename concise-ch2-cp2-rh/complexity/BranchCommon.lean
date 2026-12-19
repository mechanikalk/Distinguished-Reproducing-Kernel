import BranchFaces

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- Agreement at fixed t,u propagates to every further demand on either
    face. No supplied list of tests or bound on its length is needed. -/
theorem branch_extend (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ x y, Q x y ↔ Links L x y)
    (col : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links L x t ↔ Links K x u)
    (xt : Q x t) (yt : Q y t) (tu : IntrinsicSum Q t u o) (apart : ¬ SameRow Q x y)
    (A : X → Prop) :
    ((∃ v, Links L x v ∧ Links L y v ∧ ∀ z, A z → Links L z v) ↔
      ∀ z, A z → Links L z t) ∧
    ((∃ v, Links K x v ∧ Links K y v ∧ ∀ z, A z → Links K z v) ↔
      ∀ z, A z → Links K z u) := by
  have move := (col t u).mp tu
  have lx := (back _ _).mp xt
  have ly := (back _ _).mp yt
  have keep {v : X} (xv : Links L x v) (yv : Links L y v) (z : X) :
      Links L z v → Links L z t := by
    have tv := branch_unique w ee apart xt yt ((back _ _).mpr xv) ((back _ _).mpr yv)
    exact fun h => (back _ _).mp ((rw_column w.1 tv).mpr ((back _ _).mpr h))
  refine ⟨⟨?_,fun h => ⟨t,lx,ly,h⟩⟩,⟨?_,fun h => ⟨u,(move x).mp lx,(move y).mp ly,h⟩⟩⟩
  · rintro ⟨v,xv,yv,all⟩ z az
    exact keep xv yv z (all z az)
  rintro ⟨v,xv,yv,all⟩ z az
  obtain ⟨r,_,rv⟩ := (an_group w).inverse v
  have cross := (col r v).mp rv
  exact (move z).mp (keep ((cross x).mpr xv) ((cross y).mpr yv) z
    ((cross z).mpr (all z az)))

/-- The very same shared reading supplies the obstruction or the
    witnesses on both faces. In the transverse case neither face can
    gain another witness row by adding further contacts. -/
theorem branch_common (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ x y, Q x y ↔ Links L x y)
    (col : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links L x t ↔ Links K x u)
    (x y : X) :
    let shared := fun p =>
      (∃ b, ap_value Q e o x p b ∧ ap_value Q e o y p b) ∧
      ∀ t b, ap_value Q e o x t b → ap_value Q e o y t b → ap_value Q e o p t b
    ∃ p a, shared p ∧ (∀ r, shared r ↔ SameRow Q p r) ∧ ap_value Q e o p p a ∧
      ((Origin Q p ∧ (¬ ∃ t, Links L x t ∧ Links L y t) ∧
                     (¬ ∃ u, Links K x u ∧ Links K y u)) ∨
       (¬ SameRow Q a o ∧ ∃ t u, am_mul Q e o a t p ∧ IntrinsicSum Q t u o ∧
         (∀ v, am_mul Q e o a v p → SameRow Q t v) ∧
         Links L x t ∧ Links L y t ∧ Links K x u ∧ Links K y u ∧
         (SameRow Q x y ∨ (¬ Contact.A Q x y ∧ ∀ A : X → Prop,
           ((∃ v, Links L x v ∧ Links L y v ∧ ∀ z, A z → Links L z v) ↔
             ∀ z, A z → Links L z t) ∧
           ((∃ v, Links K x v ∧ Links K y v ∧ ∀ z, A z → Links K z v) ↔
             ∀ z, A z → Links K z u))))) := by
  intro shared
  obtain ⟨p,atP,pin⟩ := branch_pin w x y
  obtain ⟨a,pp,answer⟩ := branch_normal w ee atP pin
  refine ⟨p,a,⟨atP,pin⟩,?_,pp,?_⟩
  · intro r
    constructor
    · exact fun h => branch_pin_unique w atP h.1 pin h.2
    intro pr
    obtain ⟨b,xp,yp⟩ := atP
    exact ⟨⟨b,ap_compat w xp am_refl pr am_refl,ap_compat w yp am_refl pr am_refl⟩,
      fun _ _ xt yt => ap_compat w (pin _ _ xt yt) pr am_refl am_refl⟩
  rcases answer with ⟨blank,none⟩|⟨live,t,scale,xt,yt,only⟩
  · have miss : ¬ ∃ t, Links L x t ∧ Links L y t := by
      rintro ⟨t,xt,yt⟩
      exact none ⟨t,(back _ _).mpr xt,(back _ _).mpr yt⟩
    refine .inl ⟨blank,miss,?_⟩
    rintro ⟨u,xu,yu⟩
    obtain ⟨t,_,tu⟩ := (an_group w).inverse u
    have move := (col t u).mp tu
    exact miss ⟨t,(move x).mpr xu,(move y).mpr yu⟩
  obtain ⟨u,tu,_⟩ := (an_group w).inverse t
  have move := (col t u).mp tu
  have lx := (back _ _).mp xt
  have ly := (back _ _).mp yt
  refine .inr ⟨live,t,u,scale,tu,only,lx,ly,(move x).mp lx,(move y).mp ly,?_⟩
  rcases hs_row_cases w x y with same|apart
  · exact .inl same
  exact .inr ⟨fun dir => dir.elim (fun h => apart (am_rev h))
    (fun no => no ⟨t,xt,yt⟩),branch_extend w ee back col xt yt tu apart⟩

#print axioms branch_extend
#print axioms branch_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
