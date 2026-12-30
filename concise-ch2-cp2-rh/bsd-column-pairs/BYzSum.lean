import BYzScan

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem byz_cubic (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hx : rc_count Q e o x) :
    ∃ a, BYzCubic Q e o A x a := by
  obtain ⟨_,_,r,s,a,_,_,cube,Ax,rs,_⟩ := bu_error w hA hA (.inl hx) (.inl hx)
  exact ⟨a,r,s,cube,Ax,rs⟩

theorem byz_whole (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hx : rc_count Q e o x)
    (read : BYzCubic Q e o A x a) : Whole Q e o a := by
  obtain ⟨_,_,cube,Ax,rs⟩ := read
  exact whole_add w (bp_whole_cube w (.inl hx) cube) (whole_mul w hA (.inl hx) Ax) rs

theorem byz_cubic_same (w : rw_marked Q e o f M D P)
    (xy : SameRow Q x y) (left : BYzCubic Q e o A x a) (right : BYzCubic Q e o A y b) :
    SameRow Q a b := by
  obtain ⟨_,_,⟨_,xx,xm⟩,Ax,rs⟩ := left
  obtain ⟨_,_,⟨_,yy,yn⟩,Ay,tu⟩ := right
  have eq := am_congr w xm yn xy (am_congr w xx yy xy xy)
  exact (an_group w).single ((ag_rows w eq (am_congr w Ax Ay am_refl xy) am_refl).mp rs) tu

theorem byz_start (po : SameRow Q p o) (so : SameRow Q s o) :
    BYzSum Q e o p F s := bo_start po so

theorem byz_next (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (pq : IntrinsicSum Q p e q) (left : BYzSum Q e o p F a)
    (val : F p b) (ab : IntrinsicSum Q a b c) :
    BYzSum Q e o q F c :=
  bo_next hp left pq (.inl ⟨cd_zero w (rc_succ hp pq) am_refl,b,⟨p,pq,val⟩,ab⟩)

theorem byz_before (w : rw_marked Q e o f M D P) (hi : rc_count Q e o i)
    (ni : ¬ SameRow Q i o) (xi : IntrinsicSum Q x e i) : rc_count Q e o x := by
  obtain ⟨_,hx,ai⟩ := (rc_cases hi).resolve_left ni
  exact count_move w hx (rc_injective w ai xi am_refl)

theorem byz_step (w : rw_marked Q e o f M D P) (data : BYzData Q e o F) :
    BOData Q e o (fun i a => ∃ x, IntrinsicSum Q x e i ∧ F x a) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi ni
    obtain ⟨x,hx,xi⟩ := (rc_cases hi).resolve_left ni
    obtain ⟨a,xa⟩ := data.1 x hx
    exact ⟨a,x,xi,xa⟩
  · rintro i a hi ni ⟨x,xi,xa⟩
    exact data.2.1 x a (byz_before w hi ni xi) xa
  rintro i j a b hi ni ij ⟨x,xi,xa⟩ ⟨y,yj,yb⟩
  exact data.2.2 x y a b (byz_before w hi ni xi) (rc_injective w xi yj ij) xa yb

theorem byz_exist (w : rw_marked Q e o f M D P) (data : BYzData Q e o F)
    (hp : rc_count Q e o p) : ∃ s, BYzSum Q e o p F s :=
  bo_exists w (byz_step w data) (rc_null am_refl) hp

theorem byz_unique (w : rw_marked Q e o f M D P) (data : BYzData Q e o F)
    (l : BYzSum Q e o p F a) (r : BYzSum Q e o p F b) : SameRow Q a b :=
  bo_prefix w am_refl (fun _ _ _ _ hi ni _ => (byz_step w data).2.2 _ _ _ _ hi ni)
    l r am_refl

theorem byz_product (w : rw_marked Q e o f M D P) (left : BYzData Q e o F) (right : BYzData Q e o G) :
    BYzData Q e o (BYzProd Q e o F G) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,xa⟩ := left.1 x hx
    obtain ⟨b,xb⟩ := right.1 x hx
    obtain ⟨c,ab,_⟩ := am_total w (am_star_axis w (whole_real w (left.2.1 x a hx xa))) b
    exact ⟨c,a,b,xa,xb,ab⟩
  · rintro x c hx ⟨a,b,xa,xb,ab⟩
    exact whole_mul w (left.2.1 x a hx xa) (right.2.1 x b hx xb) ab
  rintro x y _ _ hx xy ⟨_,_,xa,xb,ab⟩ ⟨_,_,yc,yd,cd⟩
  exact am_congr w ab cd (left.2.2 _ _ _ _ hx xy xa yc) (right.2.2 _ _ _ _ hx xy xb yd)

#print axioms byz_cubic
#print axioms byz_whole
#print axioms byz_cubic_same
#print axioms byz_start
#print axioms byz_next
#print axioms byz_before
#print axioms byz_step
#print axioms byz_exist
#print axioms byz_unique
#print axioms byz_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
