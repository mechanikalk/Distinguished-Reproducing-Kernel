import HTLift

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

/-- A live column invisible to every response gives a zero state.
    If another live column misses every input, that same state admits
    two outputs separated by a valid test. -/
theorem ht_miss (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (lx : ∃ j, I j ∧ ¬ SameRow Q (φ j) o)
    (ly : ∃ j, I j ∧ ¬ SameRow Q (ψ j) o)
    (miss : ∀ x r, R x r → F (fun j => ap_value Q e o (φ j) (x j)) o ∧
      F (fun j => ap_value Q e o (ψ j) (r j)) o) :
    ∃ U V W a b,
      HTEigen Q e o F R o U V ∧ HTAction Q e o F R U W ∧
      HTPair Q e o F W W a ∧ ¬ SameRow Q a o ∧ HTPair Q e o F V W b ∧ SameRow Q b o := by
  let N : X × (α → X) := (o,φ)
  let U := (N,(e,ψ))
  let V := (N,N)
  let W := ((e,φ),N)
  have out : HTForth Q e o F R N N :=
    ⟨am_null w,am_null w,fun _ _ _ => ht_null_column w am_refl am_refl⟩
  have empty : ∀ T t, HTPair Q e o F V T t → SameRow Q t o := by
    rintro T t ⟨a,b,at',bt,ab⟩
    exact am_trans (am_rev ((rc_add_zero w (ht_read_zero w bt (.inl am_refl))).mp ab))
      (ht_read_zero w at' (.inl am_refl))
  have resp : ∀ x r, R x r → ∀ t, HTRead Q e o F (e,ψ) (e,r) t → SameRow Q t o :=
    fun x r mem _ t => ht_read_single w idx t
      (ht_unit_read (φ:=ψ) (ψ:=r) (miss x r mem).2 w am_one_left)
  have back : HTBack Q e o F R (e,ψ) N := by
    refine ⟨am_unit,am_null w,?_⟩
    intro x r mem a b l t
    exact am_trans (ht_read_zero w l (.inl am_refl)) (am_rev (resp x r mem b t))
  have alt : HTBack Q e o F R (e,ψ) (e,φ) := by
    refine ⟨am_unit,am_unit,?_⟩
    intro x r mem a b l t
    exact am_trans (ht_read_single w idx l
      (ht_unit_read (φ:=φ) (ψ:=x) (miss x r mem).1 w am_one_left)) (am_rev (resp x r mem b t))
  obtain ⟨a,ww,live⟩ := ht_live (B:=N) w idx lx (am_null w)
  obtain ⟨b,vw⟩ := ht_pair_total (U:=V) (V:=W) w idx
    ⟨am_null w,am_null w⟩ ⟨am_unit,am_null w⟩
  obtain ⟨m,⟨i,j,ii,jj,ij⟩,nm⟩ := ht_live (B:=N) w idx ly (am_null w)
  refine ⟨U,V,W,a,b,⟨⟨out,back⟩,⟨m,⟨j,i,jj,ii,an_swap w ij⟩,nm⟩,?_⟩,
    ⟨out,alt⟩,ww,live,vw,empty W b vw⟩
  intro T _ c d _ reading
  exact am_move w am_zero_left am_refl am_refl (am_rev (empty T d reading))

#print axioms ht_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
