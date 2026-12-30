import BBSection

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

/-- Use the original, unmarked grid at each prefix of the returned square. -/
theorem bye_scan (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (ht : rc_count Q e o t) :
    ∃ c s, CountRead Q e o (BBHit Q e o f K L A B p) t c s ∧
    ∀ u b r, SameRow Q t u → CountRead Q e o (BBHit Q e o f K L A B p) u b r →
      SameRow Q c b ∧ SameRow Q s r := by
  obtain ⟨c,s,scan⟩ := count_read_exists w (T:=BUHit Q e o A B p)
    (fun _ => bu_decide w hA hB hp) ht
  refine ⟨c,s,bv_scan scan (fun _ => (bb_hit w kc lc).symm),?_⟩
  intro u b r tu other
  exact count_read_unique w (fun _ _ _ _ xy =>
    ⟨fun yes => bu_hit_move w yes am_refl xy,fun yes => bu_hit_move w yes am_refl (am_rev xy)⟩)
    scan (bv_scan other (fun _ => bb_hit w kc lc)) tu

/-- Both actual prefix readings must be used. Even changing the names of
    their endpoints cannot change the increment. -/
theorem bye_step (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hn : rc_count Q e o n) (nt : IntrinsicSum Q n e t)
    (left : CountRead Q e o (BBHit Q e o f K L A B p) n a u)
    (right : CountRead Q e o (BBHit Q e o f K L A B p) t b v) :
    ReadStep Q e (BBHit Q e o f K L A B p) t a u b v := by
  rcases count_read_cases right with ⟨bad,_⟩|⟨j,c,s,_,prev,jt,last⟩
  · exact (roc_live w hn nt bad).elim
  have nj := rc_injective w nt jt am_refl
  obtain ⟨ac,us⟩ := count_read_unique w (fun _ _ _ _ xy =>
    ⟨fun yes => bu_hit_move w yes am_refl xy,fun yes => bu_hit_move w yes am_refl (am_rev xy)⟩)
    (bv_scan left (fun _ => bb_hit w kc lc)) (bv_scan prev (fun _ => bb_hit w kc lc)) nj
  rcases last with ⟨hit,cb,sv⟩|⟨miss,cb,sv⟩
  · exact .inl ⟨hit,(ag_rows w ac am_refl am_refl).mpr cb,(ag_rows w us am_refl am_refl).mpr sv⟩
  exact .inr ⟨miss,am_trans ac cb,am_trans us sv⟩

#print axioms bye_scan
#print axioms bye_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
