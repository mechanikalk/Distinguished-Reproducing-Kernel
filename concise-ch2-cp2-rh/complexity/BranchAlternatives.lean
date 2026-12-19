import BranchSquare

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

/-- A blank input stays blank in every table with the same views. -/
theorem branch_silent (s : SameViews Q S) (blank : Origin Q x) (i : X) : ¬ S x i := by
  obtain ⟨j,ij⟩ := views_row (views_transpose (views_reverse s)) i
  exact fun h => blank j ((ij x).mp h)

/-- A silent outer table can reproduce exactly the blank axis row. -/
theorem branch_empty (w : rw_marked Q e o f M D P) (axis : Contact.A Q e x)
    (empty : ∀ i j, ¬ T i j) :
    (∀ S, SameViews Q S → ∀ t, Contact.A Q e t →
      (S x t ↔ ReadThrough Q T (ReadThrough Q S T) e t)) ↔ Origin Q x := by
  have miss (S : X → X → Prop) (i t : X) :
      ¬ ReadThrough Q T (ReadThrough Q S T) i t := by
    rintro ⟨_,_,j,_,jt⟩
    exact empty j t jt
  constructor
  · intro ret
    have cmp : Contact.Agree Q e x o := fun t h =>
      ⟨fun xt => (miss Q e t ((ret Q (views_self Q) t h).mp xt)).elim,
       fun ot => (ra_origin w t ot).elim⟩
    exact (am_is_zero w).mpr (ap_sep w (frame_direction.mp axis)
      (am_star_axis w am_star_zero) ((frame_directional w.1).mp cmp))
  exact fun blank _ s t _ =>
    ⟨fun h => (branch_silent s blank t h).elim,fun h => (miss _ _ _ h).elim⟩

/-- Two same-view tables with the same action on the unit agree at
    every entry. This also proves necessity at the unit. -/
theorem branch_same_scale (w : rw_marked Q e o f M D P)
    (r : SameViews Q R) (s : SameViews Q S)
    (ea : ∀ t, R e t ↔ Q a t) (eb : ∀ t, S e t ↔ Q b t) :
    (∀ i j, R i j ↔ S i j) ↔ SameRow Q a b := by
  constructor
  · exact fun eq t => (ea t).symm.trans ((eq e t).trans (eb t))
  intro ab i j
  obtain ⟨u,iu⟩ := views_row (views_reverse r) i
  obtain ⟨v,iv⟩ := views_row (views_reverse s) i
  have au : am_mul Q e o a i u := am_of (repeat_paired.mp (views_paired w.1 r)) ea iu
  have bv : am_mul Q e o b i v := am_of (repeat_paired.mp (views_paired w.1 s)) eb iv
  exact (iu j).trans ((am_congr w au bv ab am_refl j).trans (iv j).symm)

/-- One local return condition forces the complete composite on every
    input row. A nonblank input has precisely two table choices. -/
theorem branch_alternatives (w : rw_marked Q e o f M D P) (ee : Q e e)
    (x : X) (axis : Contact.A Q e x) :
    let returns := fun T =>
      (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ t, Contact.A Q e t →
        (S x t ↔ ReadThrough Q T (ReadThrough Q S T) e t)
    (∃ T, returns T) →
    (∀ i, ∃ j, am_mul Q e o x i j ∧ ∀ T, returns T → ∀ S, SameViews Q S →
      ∀ t, ReadThrough Q T (ReadThrough Q S T) i t ↔ S j t) ∧
    ((Origin Q x ∧ ∀ T, returns T ↔ ∀ i j, ¬ T i j) ∨
     (¬ Origin Q x ∧ ∃ T U a b, returns T ∧ returns U ∧
       (∀ t, T e t ↔ Q a t) ∧ (∀ t, U e t ↔ Q b t) ∧
       IntrinsicSum Q a b o ∧ ¬ (∀ i j, T i j ↔ U i j) ∧
       ∀ V, returns V → (∀ i j, T i j ↔ V i j) ∨ (∀ i j, U i j ↔ V i j))) := by
  intro returns supplied
  have root {T : X → X → Prop} (ret : returns T) (r : SameViews Q T) :
      ∃ a, (∀ t, T e t ↔ Q a t) ∧ am_mul Q e o a a x ∧ ¬ Origin Q x := by
    obtain ⟨a,ea,_⟩ := branch_scale w r
    have aa := (branch_square w axis r ea).mp ret.2
    obtain ⟨t,et⟩ := (branch_identify w ee r).1
    have live : ¬ SameRow Q a o := fun h => ra_origin w t ((h t).mp ((ea t).mp et))
    exact ⟨a,ea,aa,fun blank =>
      ((am_zero w aa).mp ((am_is_zero w).mp blank)).elim live live⟩
  constructor
  · intro i
    obtain ⟨j,xi,_⟩ := am_total w (frame_direction.mp axis) i
    refine ⟨j,xi,?_⟩
    intro T ret S s t
    rcases ret.1 with r|empty
    · obtain ⟨_,ea,aa,_⟩ := root ret r
      exact branch_twice w r ea aa s xi t
    have blank := (branch_empty w axis empty).mp ret.2
    have silent := (am_is_zero w).mpr ((am_zero w xi).mpr (.inl ((am_is_zero w).mp blank)))
    constructor
    · rintro ⟨_,_,v,_,vt⟩
      exact (empty v t vt).elim
    exact fun h => (branch_silent s silent t h).elim
  obtain ⟨T,ret⟩ := supplied
  rcases ret.1 with r|empty
  · obtain ⟨a,ea,aa,live⟩ := root ret r
    obtain ⟨b,U,ab,diff,bb,s,eb⟩ := branch_other w aa (fun h => live ((am_is_zero w).mpr h))
    refine .inr ⟨live,T,U,a,b,ret,⟨.inl s,(branch_square w axis s eb).mpr bb⟩,
      ea,eb,ab,fun h => diff ((branch_same_scale w r s ea eb).mp h),?_⟩
    intro V hv
    have v := hv.1.resolve_right (fun no => live ((branch_empty w axis no).mp hv.2))
    obtain ⟨c,ec,cc,_⟩ := root hv v
    rcases rr_square_split w aa cc with same|ac
    · exact .inl ((branch_same_scale w r v ea ec).mpr same)
    exact .inr ((branch_same_scale w s v eb ec).mpr ((an_group w).cancel ab ac am_refl))
  have blank := (branch_empty w axis empty).mp ret.2
  exact .inl ⟨blank,fun V => ⟨fun h => h.1.resolve_left
    (fun s => (root h s).elim (fun _ t => t.2.2 blank)),
    fun no => ⟨.inr no,(branch_empty w axis no).mpr blank⟩⟩⟩

#print axioms branch_silent
#print axioms branch_empty
#print axioms branch_same_scale
#print axioms branch_alternatives
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
