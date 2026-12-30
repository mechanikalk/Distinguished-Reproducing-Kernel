import BYzSum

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

theorem byz_match (w : rw_marked Q e o f M D P) (data : BYzData Q e o G)
    (agree : ∀ x a b, rc_count Q e o x → F x a → G x b → SameRow Q a b)
    (l : BYzSum Q e o p F a) (r : BYzSum Q e o p G b) : SameRow Q a b := by
  refine bo_forward w (byz_step w data) ?_ l r
  rintro i u v hi ni ⟨x,xi,xu⟩ ⟨y,yi,yv⟩
  have hx := byz_before w hi ni xi
  obtain ⟨t,xt⟩ := data.1 x hx
  exact am_trans (agree x u t hx xu xt) (data.2.2 x y t v hx (rc_injective w xi yi am_refl) xt yv)

theorem byz_add (w : rw_marked Q e o f M D P)
    (g : BYzData Q e o G) (h : BYzData Q e o H)
    (law : ∀ x a b c, rc_count Q e o x → F x a → G x b → H x c → IntrinsicSum Q a b c)
    (l : BYzSum Q e o p F a) (r : BYzSum Q e o p G b) (t : BYzSum Q e o p H c) :
    IntrinsicSum Q a b c := by
  refine bk_sum w (byz_step w g) (byz_step w h) ?_ l r t
  rintro i u v s hi ni ⟨x,xi,xu⟩ ⟨y,yi,yv⟩ ⟨z,zi,zs⟩
  have hx := byz_before w hi ni xi
  obtain ⟨b',xb⟩ := g.1 x hx
  obtain ⟨c',xc⟩ := h.1 x hx
  exact (ag_rows w am_refl (g.2.2 x y b' v hx (rc_injective w xi yi am_refl) xb yv)
    (h.2.2 x z c' s hx (rc_injective w xi zi am_refl) xc zs)).mp (law x u b' c' hx xu xb xc)

theorem byz_scale (w : rw_marked Q e o f M D P) (ha : Whole Q e o a) (g : BYzData Q e o G)
    (law : ∀ x b c, rc_count Q e o x → F x b → G x c → am_mul Q e o a b c)
    (l : BYzSum Q e o p F u) (r : BYzSum Q e o p G v) : am_mul Q e o a u v := by
  refine bl_fold_scale w (byz_step w g) (am_star_axis w (whole_real w ha)) ?_ l r
  rintro i b c hi ni ⟨x,xi,xb⟩ ⟨y,yi,yc⟩
  have hx := byz_before w hi ni xi
  obtain ⟨t,xt⟩ := g.1 x hx
  exact am_move w (law x b t hx xb xt) am_refl am_refl
    (g.2.2 x y t c hx (rc_injective w xi yi am_refl) xt yc)

theorem byz_const (w : rw_marked Q e o f M D P) (ha : Whole Q e o a) :
    BYzData Q e o (fun _ b => SameRow Q b a) :=
  ⟨fun _ _ => ⟨a,am_refl⟩,fun _ _ _ ba => bo_whole w ha (am_rev ba),
    fun _ _ _ _ _ _ ba ca => am_trans ba (am_rev ca)⟩

theorem byz_constant (w : rw_marked Q e o f M D P) (ha : Whole Q e o a) (hp : rc_count Q e o p)
    (read : BYzSum Q e o p (fun _ b => SameRow Q b a) u) : am_mul Q e o a p u := by
  have ones : BYzSum Q e o p (fun _ b => SameRow Q b e) p := by
    refine rc_induct hp (fun n => BYzSum Q e o n (fun _ b => SameRow Q b e) n)
      (fun _ no => byz_start no no) ?_
    exact fun _ _ hn prev step => byz_next w hn step prev am_refl step
  have ae := am_one_right w (am_star_axis w (whole_real w ha))
  exact byz_scale w ha (byz_const w ha)
    (fun _ _ _ _ be ca => am_move w ae am_refl (am_rev be) (am_rev ca)) ones read

#print axioms byz_match
#print axioms byz_add
#print axioms byz_scale
#print axioms byz_const
#print axioms byz_constant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
