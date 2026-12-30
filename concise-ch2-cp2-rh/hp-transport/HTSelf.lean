import HTAction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

variable {A B C E G J N P' S : X × (α → X)}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- Each direction tests the other's transport. -/
theorem ht_symmetric (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (uv : HTAction Q e o F R U V) : HTTest Q e o F R U V := by
  obtain ⟨left,right⟩ := uv
  refine ⟨⟨left.1,right.1⟩,⟨right.2.1,left.2.1⟩,?_⟩
  rintro W Y ⟨out,back⟩ _ _ ⟨a,b,vw,vw',ab⟩ ⟨c,d,uy,uy',cd⟩
  have ad := ht_flip w idx out.2.1 right.1 out.1 right.2.1 (out.2.2 _ _ right)
  have bc := left.2.2 _ _ back
  exact (an_group w).single
    ((ag_rows w (ad a d vw uy') (bc b c vw' uy) am_refl).mp ab) (an_swap w cd)

/-- Test a single slot by putting a blank in the other one. -/
theorem ht_pad (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ru : HTValid Q e U) (nz : SameRow Q A.1 o) (ra : Aligned Q e A.1) :
    (∀ B a, HTRead Q e o F U.1 B a → HTPair Q e o F U (B,A) a) ∧
    (∀ B a, HTRead Q e o F U.2 B a → HTPair Q e o F U (A,B) a) := by
  obtain ⟨x,ux⟩ := ht_read_total (A:=U.1) (B:=A) w idx ru.1 ra
  obtain ⟨y,uy⟩ := ht_read_total (A:=U.2) (B:=A) w idx ru.2 ra
  exact ⟨fun _ a ab => ⟨a,y,ab,uy,(rc_add_zero w (ht_read_zero w uy (.inr nz))).mpr am_refl⟩,
    fun _ a ab => ⟨x,a,ux,ab,an_swap w ((rc_add_zero w (ht_read_zero w ux (.inr nz))).mpr am_refl)⟩⟩

/-- Equality with the full adjoint relation, including its domain.
    The relation R is arbitrary. No single-valuedness is assumed. -/
theorem ht_self (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) :
    HTAction Q e o F R U V ↔ HTTest Q e o F R U V := by
  refine ⟨ht_symmetric w idx,?_⟩
  rintro ⟨ru,rv,all⟩
  let N : X × (α → X) := (o,fun _ => o)
  have pad := ht_pad (A:=N) w idx ru am_refl (am_null w)
  have put := ht_pad (A:=N) w idx rv am_refl (am_null w)
  have forth : HTForth Q e o F R N N :=
    ⟨am_null w,am_null w,fun _ _ _ => ht_null_column w am_refl am_refl⟩
  have back : HTBack Q e o F R N N :=
    ⟨am_null w,am_null w,fun _ _ _ => ht_null_column w am_refl am_refl⟩
  refine ⟨⟨ru.1,rv.2,?_⟩,⟨ru.2,rv.1,?_⟩⟩
  · intro B C rev a b vb uc
    exact all (N,B) (C,N) ⟨forth,rev⟩ a b (put.2 B a vb) (pad.1 C b uc)
  intro φ ρ mem a b vφ uρ
  exact all ((e,φ),N) (N,(e,ρ)) ⟨ht_original w idx mem,back⟩ a b
    (put.1 _ a vφ) (pad.2 _ b uρ)

#print axioms ht_symmetric
#print axioms ht_pad
#print axioms ht_self
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
