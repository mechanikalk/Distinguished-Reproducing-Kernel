import BGeWalk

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

/-- A common multiplier scales the same residual at every input. -/
theorem bge_scale (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b)
    (ht : rc_count Q e o t) (ta : am_mul Q e o t a v) (tb : am_mul Q e o t b u)
    (rate : BGeRate Q e o a b F) : BGeRate Q e o v u F := by
  obtain ⟨R,src,thin,residual⟩ := rate
  have wt : Whole Q e o t := .inl ht
  obtain ⟨H,out,scale⟩ := bge_mul w src wt
  refine ⟨H,out,brv_scale w src out wt scale thin,?_⟩
  intro n x y z hn nn nx ny ux
  obtain ⟨r,nr⟩ := src.1 n hn nn
  obtain ⟨s,bx,_⟩ := am_total w (cd_axis w hb) x
  exact ag_distrib w (residual n x r s hn nn nx nr bx) (scale n r y hn nn nr ny)
    ta (bhc_assoc w tb bx ux)

/-- Pair the two scale factors and the two original factors without
    changing the output representative. -/
theorem bge_pair (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (ht : rc_count Q e o t)
    (hp : rc_count Q e o p) (hx : rc_count Q e o x)
    (ta : am_mul Q e o t a v) (pt : am_mul Q e o p t q)
    (px : am_mul Q e o p x y) (ax : am_mul Q e o a x r)
    (vg : am_mul Q e o v y s) : am_mul Q e o q r s := by
  obtain ⟨z,_,ay⟩ := cd_mul w ha (count_mul w hp hx px)
  exact am_compose w (aq_comm w pt (cd_axis w ht))
    (packet_commute w ax px ay) (bhc_assoc w ta ay vg)

#print axioms bge_scale
#print axioms bge_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
