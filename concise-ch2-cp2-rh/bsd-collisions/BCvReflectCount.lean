import BCvReflectFlip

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Reflect each hit at the predecessor of its scan index. If each
    image passes the second test, the original count is no greater. -/
theorem bcv_reflect_inject (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (left : CountRead Q e o C p a i) (right : CountRead Q e o H' p b j)
    (send : ∀ i x, rc_count Q e o x → Smaller Q e o x p → IntrinsicSum Q x e i → C i →
      ∃ y, rc_count Q e o y ∧ Smaller Q e o y p ∧ BCvFlip Q e o p y x ∧
        ∀ k, IntrinsicSum Q y e k → H' k) : Within Q e o a b := by
  refine bcv_inject (R:=fun i j => ∃ x y, rc_count Q e o x ∧ Smaller Q e o x p ∧
    IntrinsicSum Q x e i ∧ IntrinsicSum Q y e j ∧ BCvFlip Q e o p y x) w left right ?_ ?_
  · rintro i ⟨hi,ni,ip,ci⟩
    obtain ⟨x,hx,xi⟩ := (rc_cases hi).resolve_left ni
    have xp := bh_up w ⟨e,count_one w,am_one_live w,xi⟩ ip
    obtain ⟨y,hy,yp,yx,hit⟩ := send i x hx xp xi ci
    obtain ⟨j,yj⟩ := (an_group w).reversible.toProbeSum.total y e
    exact ⟨j,rc_succ hy yj,roc_live w hy yj,bcv_less w yp yj,
      fun k jk => hit k ((ag_rows w am_refl am_refl jk).mp yj),x,y,hx,xp,xi,yj,yx⟩
  rintro i j r s _ _ ⟨x,y,hx,xp,xi,yr,yx⟩ ⟨u,v,hu,up,uj,vs,vu⟩ rs
  have xu := bcv_flip_unique w hp hx hu xp up
    (bcv_flip_move w yx (rc_injective w yr vs rs) am_refl) vu
  exact (an_group w).single ((ag_rows w xu am_refl am_refl).mp xi) uj

/-- Reflecting the original cubic fibre preserves its cardinality.
    The inverse sends each reflected hit back to its own witness. -/
theorem bcv_permute (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (xs : BCvRow Q e o p C (fun x => BCvValue Q e o A B p x t))
    (ys : BCvRow Q e o p H' (fun y => ∃ x, rc_count Q e o x ∧ Smaller Q e o x p ∧
      BCvFlip Q e o p x y ∧ BCvValue Q e o A B p x t))
    (left : CountRead Q e o C p a i) (right : CountRead Q e o H' p b j) : SameRow Q a b := by
  refine count_bound_antisymm w (bcv_reflect_inject w hp left right ?_)
    (bcv_reflect_inject w hp right left ?_)
  · intro i x hx xp xi ci
    obtain ⟨y,hy,yp,xy⟩ := bcv_flip w hp hx
    exact ⟨y,hy,yp,bcv_flip_swap w xy,fun k yk =>
      (ys k y hy yp yk).mpr ⟨x,hx,xp,xy,(xs i x hx xp xi).mp ci⟩⟩
  intro j y hy yp yj hj
  obtain ⟨x,hx,xp,xy,xt⟩ := (ys j y hy yp yj).mp hj
  exact ⟨x,hx,xp,xy,fun k xk => (xs k x hx xp xk).mpr xt⟩

#print axioms bcv_reflect_inject
#print axioms bcv_permute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
