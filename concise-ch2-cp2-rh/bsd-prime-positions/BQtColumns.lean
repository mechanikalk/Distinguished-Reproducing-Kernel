import BJtReturn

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

theorem bqt_fresh (w : rw_marked Q e o f M D P)
    (list : BVList Q e o A B i F) (x : X) :
    BVFresh Q F x ∨ ¬ BVFresh Q F x := by
  refine list (fun _ R => BVFresh Q R x ∨ ¬ BVFresh Q R x) ?_ ?_
  · exact fun _ _ => .inl (fun _ _ no => no.elim)
  intro _ _ R a b prev _ _ _
  rcases prev with old|no
  · rcases hs_row_cases w x a with xa|miss
    · exact .inr (fun h => h a b (.inr ⟨am_refl,am_refl⟩) xa)
    refine .inl ?_
    rintro u v (uv|⟨ua,_⟩) xu
    · exact old u v uv xu
    exact miss (am_trans xu ua)
  exact .inr (fun h => no (fun u v uv => h u v (.inl uv)))

/-- The same exceptional set works for every possible new mark of the cube.
    Its location and sign can vary without changing the row under test. -/
theorem bqt_columns (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (list : BVList Q e o A B i F) (ij : IntrinsicSum Q i e j)
    (marks : BCuList Q e o A B k S) :
    BVOutside Q e o (fun p => ∀ a b, S a b → BVFresh Q F a →
      BSpColumn Q e o A B h j (BVInsert Q F a b) H p) := by
  refine marks (fun _ R => BVOutside Q e o (fun p => ∀ a b, R a b → BVFresh Q F a →
    BSpColumn Q e o A B h j (BVInsert Q F a b) H p)) ?_ ?_
  · exact fun _ _ => bv_all w (fun _ _ _ _ no => no.elim)
  intro _ _ R x y prev _ pt _
  have one : BVOutside Q e o (fun p => BVFresh Q F x →
      BSpColumn Q e o A B h j (BVInsert Q F x y) H p) := by
    rcases bqt_fresh w list x with fresh|no
    · exact bv_map (bsp_marked w hA hB mask nh path (bv_insert list ij pt fresh))
        (fun _ _ col _ => col)
    exact bv_all w (fun _ _ fresh => (no fresh).elim)
  refine bv_map (bv_join w prev one) ?_
  rintro p _ ⟨old,now⟩ a b (before|⟨ax,by'⟩) fresh
  · exact old a b before fresh
  obtain ⟨keep,m,c,s,v,t,g,I,pp,read,more⟩ :=
    now (fun u v hit xu => fresh u v hit (am_trans ax xu))
  refine ⟨keep,m,c,s,v,t,g,I,pp,?_,more⟩
  exact (blf_read w (fun _ => ⟨fun cell => bv_cell_move w cell (am_rev ax) (am_rev by') am_refl,
    fun cell => bv_cell_move w cell ax by' am_refl⟩)).mp read

#print axioms bqt_fresh
#print axioms bqt_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
