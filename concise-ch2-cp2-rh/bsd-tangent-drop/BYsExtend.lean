import BYsStep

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

/-- Two alternating families. Only the old translates of x can still
    need an output. A predecessor y of x is already in the other family. -/
def BYsPair (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (r : X)
    (H I : X → Prop) : Prop :=
  BYsArm Q e o A B C H ∧ BYsArm Q e o A B C I ∧
  (∀ c, C c → H c ∨ I c) ∧ (H r ∨ I r) ∧
  BYsSmall Q e o A B C (fun z => H z ∨ I z) ∧ BYsCross Q e o A B r I H ∧
  ∃ x y, H x ∧ I y ∧ ¬ C x ∧ ¬ BYsNear Q e o A B C r x ∧
    BULine Q e o A B r x y ∧
    ∀ u z, H u → BYsStep Q e o A B r u z → I z ∨ BYsNear Q e o A B C x u

/-- If the other output were already covered then lines through r
    would preserve the union, contradicting smallness. Thus the pair
    extends and a family missing r still misses it after extension. -/
theorem bys_extend (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (free : BUFree Q e o A B C r)
    (pair : BYsPair Q e o A B C r H' I') :
    ∃ J : X → Prop, BYsPair Q e o A B C r J H' ∧
      (∀ z, I' z → J z) ∧ (¬ I' r → ¬ J r) := by
  obtain ⟨left,right,old,hit,small,cross,x,y,hx,iy,nx,away,line,rest⟩ := pair
  obtain ⟨t,edge,choices⟩ := bys_other w hA hB line (fun eq => away (.inl eq))
  have both := bys_union left right
  have next : ∀ L : X → Prop, BYsArm Q e o A B C L →
      (∀ z, I' z → L z) → L t → BYsCross Q e o A B r H' L := by
    intro L arm incl lt
    have ly := incl y iy
    have all : ∀ z, BULine Q e o A B r x z → L z := by
      intro z l
      exact (choices z l).elim (arm.2.1 y z ly) (arm.2.1 t z lt)
    intro u z hu step
    exact (rest u z hu step).elim (incl z)
      (fun near => bys_next w hA hB closed nx away arm all u z near step)
  have miss : ¬ (H' t ∨ I' t) := by
    intro got
    have yes := next _ both (fun _ h => .inr h) got
    apply bys_full w hA hB free both old hit small
    rintro u z (hu|iu) step
    · exact yes u z hu step
    exact .inl (cross u z iu step)
  have nt := fun (ct : C t) => miss (old t ct)
  have far := fun (near : BYsNear Q e o A B C r t) => miss (bys_include w (H' := fun z => H' z ∨ I' z) both hit near)
  have pt := (bu_live_closed w (A := A) (B := B)).2.2 r x t (both.1 r hit) (left.1 x hx) edge
  let J := fun z => I' z ∨ BYsNear Q e o A B C t z
  have arm : BYsArm Q e o A B C J := bys_union right (bys_slice w hA hB closed pt nt)
  have incl : ∀ z, I' z → J z := fun _ h => .inl h
  have jt : J t := .inr (.inl am_refl)
  have flip : ∀ z, H' z ∨ I' z → J z ∨ H' z :=
    fun _ h => h.elim (fun l => .inr l) (fun i => .inl (.inl i))
  refine ⟨J,⟨arm,left,fun z cz => flip z (old z cz),flip r hit,?_,next J arm incl jt,
    t,x,jt,hx,nt,far,byr_rotate w edge,?_⟩,incl,?_⟩
  · intro u live fresh cover
    apply bys_small w closed small nt u live fresh
    intro z uz
    rcases cover z uz with (iz|tz)|hz
    · exact .inl (.inr iz)
    · exact .inr tz
    exact .inl (.inl hz)
  · rintro u z (iu|tu) step
    · exact .inl (cross u z iu step)
    exact .inr tu
  rintro nr (ir|tr)
  · exact nr ir
  exact far (bys_near_rev w tr)

#print axioms BYsPair
#print axioms bys_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
