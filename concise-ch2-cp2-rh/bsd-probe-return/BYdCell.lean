import BYdLoss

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

/-- Inserting a cell already absent preserves the entire signed
    reading, including when the pair misses the cubic. -/
theorem byd_skip (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (read : BARead Q e o A B p F c r)
    (cell : BVCell Q e o p x y t) (no : ¬ BVLeft Q e o A B p F t) :
    BMvRead Q e o A B p i F G n v ↔ BMvRead Q e o A B p i (BVInsert Q F x y) G n v := by
  have other : BARead Q e o A B p (BVInsert Q F x y) c r := by
    obtain ⟨m,pp,scan⟩ := read
    refine ⟨m,pp,bv_scan scan ?_⟩
    intro s
    have cut := bv_cut (A:=A) (B:=B) (F:=F) w hp pp cell s
    exact ⟨fun good => cut.mp ⟨good,fun st => no (bv_left_move w good st)⟩,
      fun hit => (cut.mpr hit).1⟩
  exact bmv_exchange w read other am_refl

/-- With the prime and the endpoint held fixed, insert just this
    surviving pair. The same stride difference holds for all outputs. -/
theorem byd_take (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hi : rc_count Q e o i) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (atp : BKAt Q e o G n p z)
    (pp : am_mul Q e o p p m) (scan : CountRead Q e o (BVLeft Q e o A B p F) m c r)
    (cell : BVCell Q e o p x y t) (seen : BQSeen Q e o (BVLeft Q e o A B p F) m t)
    (orig : BMvRead Q e o A B p i F G n u) :
    (∃ v, BMvRead Q e o A B p i (BVInsert Q F x y) G n v) ∧
      ∀ v, BMvRead Q e o A B p i (BVInsert Q F x y) G n v → IntrinsicSum Q v z u := by
  obtain ⟨b,s,rest,bc,_⟩ := ba_take w scan (fun _ _ => bv_left_move w) seen
  have last : BARead Q e o A B p (BVInsert Q F x y) b s :=
    ⟨m,pp,bv_scan rest (bv_cut w hp pp cell)⟩
  exact ⟨(byd_supply w data hp hi last hn nn).1,fun _ alt =>
    byd_loss w data hp hn nn ⟨m,pp,scan⟩ last bc atp orig alt⟩

#print axioms byd_skip
#print axioms byd_take
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
