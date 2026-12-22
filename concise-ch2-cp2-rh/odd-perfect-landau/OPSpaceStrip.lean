import OPSpaceStripCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {S T : X → Prop} {A : X → X → Prop} {J U : X}

/-- Strip one shared divisor for each distinct neighbor of p.
    The removed product dominates J to the number of neighbors.
    Every pair away from p retains its divisors in the remainder. -/
theorem op_space_strip (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o J) (pow : rpow_at Q e o J k x) (sp : S p)
    (rows : OPRowProduct Q e o T k z)
    (sub : ∀ r, T r → S r ∧ ¬ SameRow Q r p)
    (hit : ∀ r, T r → ∃ c, A p c ∧ A r c)
    (big : ∀ p c, S p → A p c → rc_count Q e o c ∧ Smaller Q e o J c)
    (thin : ∀ p r s c d, S p → S r → S s → (¬ SameRow Q p r) →
      (¬ SameRow Q p s) → (¬ SameRow Q r s) → A p c → A r c → A s d →
      CountCoprime Q e o c d)
    (hu : rc_count Q e o U) (nu : ¬ SameRow Q U o)
    (all : ∀ r s c, S r → S s → (¬ SameRow Q r s) → A r c → A s c → CountDvd Q e o c U) :
    ∃ V G, rc_count Q e o V ∧ (¬ SameRow Q V o) ∧ rc_count Q e o G ∧
      am_mul Q e o G V U ∧ Within Q e o x G ∧
      ∀ r s c, S r → S s → (¬ SameRow Q r p) → (¬ SameRow Q s p) →
        (¬ SameRow Q r s) → A r c → A s c → CountDvd Q e o c V := by
  let away : X → Prop := fun u => ∀ r s c, S r → S s → (¬ SameRow Q r p) →
    (¬ SameRow Q s p) → (¬ SameRow Q r s) → A r c → A s c → CountDvd Q e o c u
  refine op_row_induct rows (fun R i _ => ∀ x u, rpow_at Q e o J i x →
    (∀ r, R r → S r ∧ ¬ SameRow Q r p) → (∀ r, R r → ∃ c, A p c ∧ A r c) →
    rc_count Q e o u → (¬ SameRow Q u o) →
    (∀ r c, R r → A p c → A r c → CountDvd Q e o c u) → away u →
    ∃ V G, rc_count Q e o V ∧ (¬ SameRow Q V o) ∧ rc_count Q e o G ∧
      am_mul Q e o G V u ∧ Within Q e o x G ∧ away V)
    ?_ ?_ x U pow sub hit hu nu
    (fun r c tr pc rc => all r p c (sub r tr).1 sp (sub r tr).2 rc pc)
    (fun r s c sr ss _ _ => all r s c sr ss)
  · intro R i _ _ io _ x u pow _ _ hu nu _ rest
    have xe := (rpow_zero_iff w (cd_axis w hj) io).mp pow
    exact ⟨u,e,hu,nu,count_one w,am_one_left,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xe⟩,rest⟩
  intro R B r i j y z tr _ drop prev ih ij _ x u pow sub hit _ nu near rest
  obtain ⟨sr,rp⟩ := sub r tr
  obtain ⟨c,pc,rc⟩ := hit r tr
  obtain ⟨hc,g,hg,_,jg⟩ := big p c sp pc
  obtain ⟨v,hv,cv⟩ := near r c tr pc rc
  have nv : ¬ SameRow Q v o := fun vo => nu ((am_zero w cv).mpr (.inr vo))
  have keep := op_space_strip_cut w big thin sp sr rp pc rc nu hv cv
  have next : away v := by
    intro s t d ss st diff other ds sd td
    have du := rest s t d ss st diff other ds sd td
    rcases hs_row_cases w s r with eq|ne
    · exact keep t d st other (fun eq' => ds (am_trans eq (am_rev eq'))) td du
    exact keep s d ss diff ne sd du
  obtain ⟨a,_,power,_⟩ := rpow_total w (cd_axis w hj) (op_row_counts w prev).1
  obtain ⟨V,G,hV,nV,hG,gv,bound,safe⟩ :=
    ih a v power (fun s bs => sub s ((drop s).mp bs).1)
      (fun s bs => hit s ((drop s).mp bs).1) hv nv (by
        intro s d bs pd sd
        obtain ⟨rs,ne⟩ := (drop s).mp bs
        exact keep s d (sub s rs).1 (sub s rs).2 ne sd (near s d rs pd sd)) next
  obtain ⟨b,hb,cg⟩ := cd_mul w hc hG
  exact ⟨V,b,hV,nV,hb,am_compose w cg gv cv,op_mul_limits w hc
    (op_period_power_count w hj power) ⟨g,hg,jg⟩ bound ((rpow_step w power ij).mp pow) cg,safe⟩

#print axioms op_space_strip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
