import BranchDiagonal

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

variable {m : X}

/-- Reading the product at the unit computes the product of the two
    observed actions. -/
theorem branch_product (w : rw_marked Q e o f M D P)
    (s : SameViews Q S) (ea : ∀ t, R e t ↔ Q a t) (eb : ∀ t, S e t ↔ Q b t)
    (ba : am_mul Q e o b a c) : ∀ t, ReadThrough Q R S e t ↔ Q c t := by
  obtain ⟨z,az⟩ := views_row (views_reverse s) a
  have bz := am_of (e:=e) (o:=o) (repeat_paired.mp (views_paired w.1 s)) eb az
  exact fun t => (views_through s ea).trans
    ((az t).trans (am_congr w bz ba am_refl am_refl t))

/-- The literal return at a live input is equivalent to asking that
    self-composition have that unit row. -/
theorem branch_local (w : rw_marked Q e o f M D P) (axis : Contact.A Q e x)
    (live : ¬ Origin Q x) (T : X → X → Prop) :
    ((SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) ↔
    SameViews Q T ∧ ∀ i, ReadThrough Q T T e i ↔ Q x i := by
  constructor
  · rintro ⟨ok,ret⟩
    have r := ok.resolve_right (fun no => live ((branch_empty w axis no).mp ret))
    obtain ⟨a,ea,_⟩ := branch_scale w r
    exact ⟨r,branch_product w r ea ea ((branch_square w axis r ea).mp ret)⟩
  rintro ⟨r,out⟩
  obtain ⟨a,ea,map⟩ := branch_scale w r
  exact ⟨.inl r,(branch_square w axis r ea).mpr ((map a x).mp
    (fun i => (views_through r ea).symm.trans (out i)))⟩

/-- The power test has the right base and exactly the transition
    obtained by feeding the whole return table back through itself. -/
theorem branch_feedback (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) :
    let stage := fun d x (T : X → X → Prop) =>
      SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
    let returns := fun x T =>
      (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)
    (∀ x T, stage e x T ↔ SameViews Q T ∧ ∀ i, T e i ↔ Q x i) ∧
    (∀ x, Contact.A Q e x → ¬ Origin Q x → ∀ T, stage t x T ↔ returns x T) ∧
    (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ x T,
      stage m x T ↔ SameViews Q T ∧ stage d x (ReadThrough Q T T)) := by
  intro stage returns
  have base (x : X) (T : X → X → Prop) :
      stage e x T ↔ SameViews Q T ∧ ∀ i, T e i ↔ Q x i := by
    constructor
    · rintro ⟨r,a,ea,h⟩
      have aa := ad_axis w (am_of (e:=e) (o:=o) (repeat_paired.mp (views_paired w.1 r)) ea ea)
      exact ⟨r,fun i => (ea i).trans (rpow_unique w (rpow_one w aa) h i)⟩
    rintro ⟨r,ex⟩
    have ax := ad_axis w (am_of (e:=e) (o:=o) (repeat_paired.mp (views_paired w.1 r)) ex ex)
    exact ⟨r,x,ex,rpow_one w ax⟩
  have step (d m : X) (hd : rc_count Q e o d) (dd : IntrinsicSum Q d d m)
      (x : X) (T : X → X → Prop) :
      stage m x T ↔ SameViews Q T ∧ stage d x (ReadThrough Q T T) := by
    have both (r : SameViews Q T) {a : X} (ea : ∀ i, T e i ↔ Q a i) :
        rpow_at Q e o a m x ↔ stage d x (ReadThrough Q T T) := by
      have ax := ad_axis w (am_of (e:=e) (o:=o) (repeat_paired.mp (views_paired w.1 r)) ea ea)
      obtain ⟨b,aa,_⟩ := am_total w ax a
      obtain ⟨u,_,power,_⟩ := rpow_total w ax hd
      have eb := branch_product w r ea ea aa
      have split := (rpow_add_iff w (z:=x) power power dd).trans (rpow_product w aa power power).symm
      refine ⟨fun h => ⟨views_product w.1 r r,b,eb,split.mp h⟩,?_⟩
      rintro ⟨_,c,ec,h⟩
      exact split.mpr (rpow_base w h (fun i => (ec i).symm.trans (eb i)))
    constructor
    · rintro ⟨r,a,ea,h⟩
      exact ⟨r,(both r ea).mp h⟩
    rintro ⟨r,h⟩
    obtain ⟨a,ea,_⟩ := branch_scale w r
    exact ⟨r,a,ea,(both r ea).mpr h⟩
  refine ⟨base,?_,step⟩
  intro x axis live T
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  refine (step e t he two x T).trans (Iff.trans ?_ (branch_local w axis live T).symm)
  exact ⟨fun h => ⟨h.1,((base x _).mp h.2).2⟩,
    fun h => ⟨h.1,(base x _).mpr ⟨views_product w.1 h.1 h.1,h.2⟩⟩⟩

#print axioms branch_product
#print axioms branch_local
#print axioms branch_feedback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
