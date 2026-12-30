import BSrGrow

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

/-- Retain any requested initial number of centers with the same signs. -/
theorem bsr_trim (w : rw_marked Q e o f M D P)
    (reps : BVList Q e o A B k I) (hl : rc_count Q e o l) (le : Within Q e o l k) :
    ∃ J, BVList Q e o A B l J ∧ ∀ x y, J x y → I x y := by
  refine (reps (fun i F => BVList Q e o A B i F ∧
    (Within Q e o l i → ∃ J, BVList Q e o A B l J ∧ ∀ x y, J x y → F x y)) ?_ ?_).2 le
  · intro i io
    refine ⟨bv_empty io,?_⟩
    rintro ⟨u,hu,lu⟩
    have lo := (ro_proper w (roc_nonnegative w hl) (roc_nonnegative w hu)
      ((ag_rows w am_refl am_refl io).mp lu)).1
    exact ⟨_,bv_empty lo,fun _ _ hit => hit⟩
  rintro i j F x y ⟨old,ih⟩ ij pt fresh
  refine ⟨bv_insert old ij pt fresh,?_⟩
  intro lj
  rcases hs_row_cases w l j with eq|ne
  · exact ⟨_,bv_insert old ((ag_rows w am_refl am_refl (am_rev eq)).mp ij) pt fresh,
      fun _ _ hit => hit⟩
  obtain ⟨J,path,sub⟩ := ih (bqh_back w ij lj ne)
  exact ⟨J,path,fun a b hit => .inl (sub a b hit)⟩

/-- A center still to be used cannot belong to any class already copied.
    Separation is measured over all of C even for a smaller base list. -/
theorem bsr_exclude
    (old : BUClosed Q e o A B C) (inside : ∀ u v, U u v → C u)
    (blocks : BSrBlocks Q e o A B d C U F V)
    (order : BPoOrder Q e o A B C I) (sub : ∀ u v, F u v → I u v)
    (hit : I x y) (cx : ¬ C x) (fresh : BVFresh Q F x) :
    ∀ u v, V u v → ¬ BSrClass Q e o A B C x u := by
  intro u v uv xu
  rcases blocks.2 u v uv with prior|⟨a,b,ab,au⟩
  · exact cx (xu.2 C old (fun _ yes => yes) (inside u v prior))
  exact order x y a b hit (sub a b ab) (fresh a b ab)
    ⟨bu_nested xu.1 au.2,bu_nested au.1 xu.2⟩

#print axioms bsr_trim
#print axioms bsr_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
