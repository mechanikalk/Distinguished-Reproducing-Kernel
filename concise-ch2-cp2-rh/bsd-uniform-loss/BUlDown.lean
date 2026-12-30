import BQtReturn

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

/-- A whole reading is a count or is strictly below the blank row. -/
theorem bul_sign (w : rw_marked Q e o f M D P) (hy : Whole Q e o y) :
    rc_count Q e o y ∨ Smaller Q e o y o := by
  rcases hy with pos|⟨v,hv,vy⟩
  · exact .inl pos
  rcases hs_row_cases w v o with vo|nv
  · exact .inl (rc_null ((rc_add_zero w vo).mp (an_swap w vy)))
  exact .inr ⟨v,hv,nv,an_swap w vy⟩

/-- Every divisor scan either stays nonnegative or retains an actual
    negative summand from a divisor of the original input. -/
theorem bul_down (w : rw_marked Q e o f M D P) (hF : BOData Q e o F)
    (path : BORepeat Q e o F i G) (earlier : BORepeat Q e o F j H)
    (ji : Within Q e o j i)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dx : G d x) (neg : Smaller Q e o x o) :
    ∃ a y, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ CountDvd Q e o a d ∧
      H a y ∧ Smaller Q e o y o := by
  obtain ⟨k,hk,jk⟩ := ji
  obtain ⟨T,tail⟩ := bo_supply (F := H) hk
  have hH := (bo_layer w hF earlier).2
  have eq := (bo_layers w hF hF path (bsp_join w earlier tail jk) am_refl).mpr
    (fun n _ _ hn nn => hF.2.2 n n _ _ hn nn am_refl)
  obtain ⟨u,du⟩ := (bo_layer w hH tail).2.1 d hd nd
  have bad : ¬ rc_count Q e o u := by
    intro hu
    have hx := count_move w hu (am_rev (eq d x u hd nd dx du))
    exact read_no_back w neg ⟨x,hx,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1⟩
  let found := ∃ a y, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ CountDvd Q e o a d ∧
    H a y ∧ Smaller Q e o y o
  refine Or.resolve_left (tail (fun _ R => ∀ b v, rc_count Q e o b → ¬ SameRow Q b o →
      CountDvd Q e o b d → R b v → rc_count Q e o v ∨ found)
    ?_ ?_ d u hd nd (cd_self w hd) du) bad
  · intro _ _ b v hb nb bd bv
    rcases bul_sign w (hH.2.1 b v hb nb bv) with hv|nv
    · exact .inl hv
    exact .inr ⟨b,v,hb,nb,bd,bv,nv⟩
  intro _ _ R prev _ b v _ _ bd scan
  refine scan (fun _ z => rc_count Q e o z ∨ found)
    (fun _ _ _ zo => .inl (rc_null zo)) ?_
  rintro a c p q ha (hp|hit) ac step
  · rcases step with ⟨cb,t,ct,pt⟩|⟨_,pq⟩
    · rcases prev c t (rc_succ ha ac) (roc_live w ha ac) (cd_trans w cb bd) ct with ht|hit
      · exact .inl (count_add w hp ht pt)
      exact .inr hit
    exact .inl (count_move w hp pq)
  exact .inr hit

#print axioms bul_sign
#print axioms bul_down
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
