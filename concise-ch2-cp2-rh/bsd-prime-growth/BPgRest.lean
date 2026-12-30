import BPgBalance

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

/-- Undo both running sums and the divisor pass. Equality of the
    complementary totals is exactly equality on the retained indices. -/
theorem bpg_rest (w : rw_marked Q e o f M D P) (src : BOData Q e o G) (dst : BOData Q e o H)
    (ht : rc_count Q e o t) :
    BOAgree Q e o (BPgRest Q e o t G) (BPgRest Q e o t H) ↔
    ∀ p x y, rc_count Q e o p → ¬ SameRow Q p o → ¬ BPgPrime Q e o t p →
      G p x → H p y → SameRow Q x y := by
  have ok := bfs_neg (bpg_test w ht)
  have l := bfs_keep w src ok
  have r := bfs_keep w dst ok
  have inv := (bo_total_iff w (bo_repeat_data w l) (bo_repeat_data w r)).trans (bo_div_iff w l r)
  refine inv.trans ⟨?_,?_⟩
  · intro eq p x y hp np keep px py
    exact eq p x y hp np (.inl ⟨keep,px⟩) (.inl ⟨keep,py⟩)
  rintro eq p x y hp np (⟨keep,px⟩|⟨skip,xo⟩) (⟨also,py⟩|⟨drop,yo⟩)
  · exact eq p x y hp np keep px py
  · exact (drop keep).elim
  · exact (skip also).elim
  exact am_trans xo (am_rev yo)

/-- The complement contains every composite. -/
theorem bpg_composite (w : rw_marked Q e o f M D P)
    (src : BOData Q e o G) (dst : BOData Q e o H) (ht : rc_count Q e o t)
    (same : BOAgree Q e o (BPgRest Q e o t G) (BPgRest Q e o t H))
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pe : ¬ SameRow Q p e)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (qe : ¬ SameRow Q q e)
    (pq : am_mul Q e o p q k) :
    ∃ x y, G k x ∧ H k y ∧ SameRow Q x y := by
  have hk := count_mul w hp hq pq
  have nk := fun ko => ((am_zero w pq).mp ko).elim np nq
  have keep : ¬ BPgPrime Q e o t k :=
    fun hit => (hit.1.2.2.2 p q hp hq pq).elim pe qe
  obtain ⟨x,kx⟩ := src.1 k hk nk
  obtain ⟨y,ky⟩ := dst.1 k hk nk
  exact ⟨x,y,kx,ky,(bpg_rest w src dst ht).mp same k x y hk nk keep kx ky⟩

#print axioms bpg_rest
#print axioms bpg_composite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
