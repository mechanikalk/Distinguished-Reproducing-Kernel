import BDrLines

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- All three inputs and all four outputs lie between the given families. -/
def BDrBetween (Q : X → X → Prop) (e o A B : X) (C H : X → Prop) : Prop :=
  ∃ x u v a b c d, BDrLines Q e o A B x u v a b c d ∧
    (H x ∧ ¬ C x) ∧ (H u ∧ ¬ C u) ∧ (H v ∧ ¬ C v) ∧
    (H a ∧ ¬ C a) ∧ (H b ∧ ¬ C b) ∧ (H c ∧ ¬ C c) ∧ (H d ∧ ¬ C d)

/-- A smaller free span remains after all the displayed positions
    have been left outside. The preceding family stays fixed. -/
theorem bdr_free (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (pt : BULive Q e o A B y)
    (free : BUFree Q e o A B C y) :
    ∃ k, BUSpan Q e o A B C y k ∧ BUFree Q e o A B C k ∧
      ¬ BUSpan Q e o A B C k y ∧
      BDrBetween Q e o A B (BUSpan Q e o A B C k) (BUSpan Q e o A B C y) := by
  obtain ⟨x,i,xi,ni,yx,nx,_⟩ := bdr_drop w closed pt free
  have atX := bu_replace free yx nx
  obtain ⟨u,j,uj,nj,xu,nu,ux⟩ := bdr_drop w closed ⟨i,xi⟩ atX
  have atU := bu_replace atX xu nu
  obtain ⟨v,l,vl,nl,uv,nv,vu⟩ := bdr_drop w closed ⟨j,uj⟩ atU
  obtain ⟨k,vk,nk,kv⟩ := (bu_replace atU uv nv).2 v bu_seed nv
  have yu := bu_nested yx xu
  have yv := bu_nested yu uv
  have yk := bu_nested yv vk
  have uk := bu_nested uv vk
  have n1 := bdr_distinct w closed ⟨j,uj⟩ ux
  have n2 := bdr_distinct w closed ⟨l,vl⟩ (fun back => ux (bu_nested uv back))
  have n3 := bdr_distinct w closed ⟨l,vl⟩ vu
  obtain ⟨a,b,ab,la,lb⟩ := bdr_secants w hA hB xi uj n1 ni nj
  obtain ⟨c,d,cd,lc,ld⟩ := bdr_secants w hA hB xi vl n2 ni nl
  have small := bu_span w closed ⟨j,uj⟩
  have large := bu_span w closed pt
  have outside : ∀ z, (BUSpan Q e o A B C y z ∧ ¬ BUSpan Q e o A B C u z) →
      BUSpan Q e o A B C y z ∧ ¬ BUSpan Q e o A B C k z :=
    fun _ hz => ⟨hz.1,fun kz => hz.2 (bu_nested uk kz)⟩
  exact ⟨k,yk,bu_replace free yk nk,fun ky => kv (bu_nested ky yv),
    x,u,v,a,b,c,d,⟨n1,n2,n3,ab,cd,la,lb,lc,ld⟩,
    outside x ⟨yx,ux⟩,⟨yu,fun ku => kv (bu_nested ku uv)⟩,⟨yv,kv⟩,
    outside a (bdr_out w small large yx yu ux bu_seed la),
    outside b (bdr_out w small large yx yu ux bu_seed lb),
    outside c (bdr_out w small large yx yv ux uv lc),
    outside d (bdr_out w small large yx yv ux uv ld)⟩

#print axioms BDrBetween
#print axioms bdr_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
