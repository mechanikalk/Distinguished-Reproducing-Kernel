import BRvCompare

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

/-- Constructively find a reversed strict comparison in a finite prefix,
    or obtain the weak comparison throughout that same prefix. -/
theorem brv_search (w : rw_marked Q e o f M D P)
    (lo : BOData Q e o F) (hi : BOData Q e o G) (hn : rc_count Q e o n) :
    (∃ d a b, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d n ∧
      BOTotal Q e o F d a ∧ BOTotal Q e o G d b ∧ Smaller Q e o b a) ∨
    ∀ d a b, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d n →
      BOTotal Q e o F d a → BOTotal Q e o G d b → Within Q e o a b := by
  have left := bo_sum_data w (bo_sum_data w lo)
  have right := bo_sum_data w (bo_sum_data w hi)
  refine rc_induct hn (fun i =>
    (∃ d a b, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d i ∧
      BOTotal Q e o F d a ∧ BOTotal Q e o G d b ∧ Smaller Q e o b a) ∨
    ∀ d a b, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d i →
      BOTotal Q e o F d a → BOTotal Q e o G d b → Within Q e o a b) ?_ ?_
  · intro i io
    right
    rintro d a b hd nd ⟨g,hg,dg⟩
    exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl io).mp dg)).1).elim
  intro r i hr ih ri
  rcases ih with ⟨d,a,b,hd,nd,dr,da,db,ba⟩|old
  · exact .inl ⟨d,a,b,hd,nd,within_trans w dr ⟨e,count_one w,ri⟩,da,db,ba⟩
  have hI := rc_succ hr ri
  have ni := roc_live w hr ri
  obtain ⟨x,ix⟩ := left.1 i hI ni
  obtain ⟨y,iy⟩ := right.1 i hI ni
  obtain ⟨z,xz⟩ := (an_group w).reversible.onto x y
  have split : Smaller Q e o y x ∨ Within Q e o x y := by
    rcases bpo_diff w (right.2.1 i y hI ni iy) (left.2.1 i x hI ni ix) (an_swap w xz)
        with hz|⟨p,hp,pz⟩
    · exact .inr ⟨z,hz,xz⟩
    have yp := ro_back w xz (an_swap w pz)
    rcases hs_row_cases w p o with po|np
    · exact .inr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
        (am_rev ((rc_add_zero w po).mp yp))⟩
    exact .inl ⟨p,hp,np,yp⟩
  rcases split with hit|⟨u,hu,xu⟩
  · exact .inl ⟨i,x,y,hI,ni,bo_inside w,ix,iy,hit⟩
  right
  intro d a b hd nd di da db
  rcases hs_row_cases w d i with eq|miss
  · exact ⟨u,hu,(ag_rows w (am_rev (left.2.2 d i a x hd nd eq da ix)) am_refl
      (am_rev (right.2.2 d i b y hd nd eq db iy))).mp xu⟩
  exact old d a b hd nd (bqh_back w ri di miss) da db

#print axioms brv_search
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
