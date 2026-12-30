import BIvHarmonic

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

/-- Changing the clearing or any representatives in its scan cannot
    change the relative size of the bound. The two cross products
    agree at the original endpoint. -/
theorem biv_clear (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (left : BIvHarmonic Q e o n l h) (right : BIvHarmonic Q e o n k g)
    (hk : am_mul Q e o h k x) (gl : am_mul Q e o g l y) : SameRow Q x y := by
  obtain ⟨hl,_,_,F,data,first,s⟩ := left
  obtain ⟨hk',_,_,G,out,second,t'⟩ := right
  have z := am_zero_right w (cd_axis w hn)
  have a := biv_scan w data hk' (rc_null am_refl) s hk z
    ((rc_add_zero w am_refl).mpr (show SameRow Q x x from am_refl))
  have b := biv_scan w out hl (rc_null am_refl) t' gl z
    ((rc_add_zero w am_refl).mpr (show SameRow Q y y from am_refl))
  refine bo_prefix w am_refl ?_ a b am_refl
  rintro i j u v hi ni lim ij ⟨r,p,ir,rk,po⟩ ⟨q,d,jq,ql,do'⟩
  obtain ⟨m,im⟩ := out.1 i hi ni
  have iq := am_move w (second i m hi ni lim im).2 am_refl
    (out.2.2 i j m q hi ni ij im jq) am_refl
  have ir' := (first i r hi ni lim ir).2
  obtain ⟨c,_,lk⟩ := cd_mul w hl hk'
  have ip := bhc_assoc w ir' rk lk
  have id' := bhc_assoc w iq ql (aq_comm w lk (cd_axis w hk'))
  exact am_trans (am_rev ((rc_add_zero w am_refl).mp po))
    (am_trans ((am_cancel w ni ip id').mpr am_refl) ((rc_add_zero w am_refl).mp do'))

#print axioms biv_clear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
