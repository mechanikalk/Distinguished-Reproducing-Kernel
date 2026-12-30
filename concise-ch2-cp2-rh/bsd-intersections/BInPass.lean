import BPoReturn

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

/-- Stop the existing divisor scan immediately before its last entry. -/
def BInPass (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (x v : X) : Prop :=
  ∃ a, rc_count Q e o a ∧ IntrinsicSum Q a e x ∧ BOScan Q e o F x a v

theorem bin_data (w : rw_marked Q e o f M D P) (data : BOData Q e o F) :
    BOData Q e o (BInPass Q e o F) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx nx
    obtain ⟨a,ha,ax⟩ := (rc_cases hx).resolve_left nx
    obtain ⟨v,hit⟩ := bo_exists w data hx ha
    exact ⟨v,a,ha,ax,hit⟩
  · rintro _ _ _ _ ⟨_,_,_,hit⟩
    exact bo_signed w data hit
  rintro x y _ _ _ _ xy ⟨a,_,ax,left⟩ ⟨b,_,by',right⟩
  exact bo_prefix w xy (fun i j u v hi ni _ => data.2.2 i j u v hi ni) left right
    (rc_injective w ax by' xy)

/-- Restoring just the current term recovers all divisors. -/
theorem bin_add (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (first : F x a) (rest : BInPass Q e o F x b) (full : BODiv Q e o F x c) :
    IntrinsicSum Q a b c := by
  obtain ⟨d,hd,dx,left⟩ := rest
  obtain ⟨s,ba⟩ := (an_group w).reversible.toProbeSum.total b a
  have done : BODiv Q e o F x s := bo_next hd left dx (.inl ⟨cd_self w hx,a,first,ba⟩)
  exact (ag_rows w am_refl am_refl
    ((bo_repeat_data w data).2.2 x x s c hx nx am_refl done full)).mp (an_swap w ba)

/-- This is the same difference of the two actual signed double totals. -/
theorem bin_add_total (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (first : BOTotal Q e o F x a) (rest : BOTotal Q e o (BInPass Q e o F) x b)
    (full : BOTotal Q e o (BODiv Q e o F) x c) :
    IntrinsicSum Q a b c := by
  have next := bin_data w data
  have all := bo_repeat_data w data
  exact bk_sum (F:=BOScan Q e o F o) w (bo_sum_data w next) (bo_sum_data w all)
    (fun _ _ _ _ _ _ => bk_sum (F:=F) w next all
      (fun _ _ _ _ => bin_add w data)) first rest full

#print axioms BInPass
#print axioms bin_data
#print axioms bin_add
#print axioms bin_add_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
