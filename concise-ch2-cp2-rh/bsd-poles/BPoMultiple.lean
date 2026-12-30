import BPoClear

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

theorem bpo_multiple_add (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hr : rc_count Q e o r)
    (mx : BPoMultiple Q e o n r x) (my : BPoMultiple Q e o n r y)
    (xy : IntrinsicSum Q x y z) : BPoMultiple Q e o n r z := by
  obtain ⟨u,cu,ru⟩ := mx
  obtain ⟨v,cv,rv⟩ := my
  obtain ⟨a,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  obtain ⟨_,ra,_⟩ := am_total w (cd_axis w hr) a
  exact ⟨a,bpo_add w prime cu cv uv,
    am_move w ra am_refl am_refl ((an_group w).single (ag_distrib w uv ru rv ra) xy)⟩

theorem bpo_multiple_sub (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hr : rc_count Q e o r)
    (mz : BPoMultiple Q e o n r z) (my : BPoMultiple Q e o n r y)
    (xy : IntrinsicSum Q x y z) : BPoMultiple Q e o n r x := by
  obtain ⟨u,cu,ru⟩ := mz
  obtain ⟨v,cv,rv⟩ := my
  obtain ⟨a,va⟩ := (an_group w).reversible.onto v u
  obtain ⟨_,ra,_⟩ := am_total w (cd_axis w hr) a
  exact ⟨a,bpo_sub w prime cu cv (an_swap w va),am_move w ra am_refl am_refl
    ((an_group w).cancel (ag_distrib w va rv ra ru) (an_swap w xy) am_refl)⟩

theorem bpo_multiple_mul (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (mx : BPoMultiple Q e o n r x)
    (cy : BPoClear Q e o n y) (xy : am_mul Q e o x y z) : BPoMultiple Q e o n r z := by
  obtain ⟨u,cu,ru⟩ := mx
  obtain ⟨d,a,_,nd,du,ha⟩ := id cu
  have live : ¬ SameRow Q d o := fun dd => nd (bhc_signed (cd_zero w prime.1 dd))
  obtain ⟨t,td⟩ := ap_divide w (ad_axis w du) (am_star_axis w (whole_real w ha)) live
  have axis := am_along (ad_axis w td) ((am_cancel w live (aq_comm w td (ad_axis w du)) du).mpr am_refl)
  obtain ⟨v,uv,_⟩ := am_total w axis y
  exact ⟨v,bpo_mul w prime cu cy uv,bhc_assoc w ru uv xy⟩

#print axioms bpo_multiple_add
#print axioms bpo_multiple_sub
#print axioms bpo_multiple_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
