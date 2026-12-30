import BLfChord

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

/-- Permute the two finite ends of the same chord. The pole,
    slope and intercept are unchanged. -/
theorem blf_swap (w : rw_marked Q e o f M D P)
    (chord : BCuChord Q e o A B u v x y z t m d) :
    BCuChord Q e o A B u v z t x y m d := by
  obtain ⟨pt,old,last,rm,rd,lu,lx,lz,l,r,ux,lz',mm⟩ := chord
  obtain ⟨s,uz⟩ := (an_group w).reversible.toProbeSum.total u z
  exact ⟨pt,last,old,rm,rd,lu,lz,lx,s,r,uz,an_swap w (az_rotate w (an_swap w ux) uz lz'),mm⟩

/-- The opposite of the third point occupies the identical cell.
    Both the reduced coordinates and the original index are retained. -/
theorem blf_cell (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (chord : BCuChord Q e o A B u v x y z t m d) (ne : ¬ SameRow Q x z)
    (pole : BPoAt Q e o p p u) (yb : IntrinsicSum Q y b o) (tg : IntrinsicSum Q t g o)
    (cell : BVCell Q e o p x y i ∨ BVCell Q e o p x b i) :
    (BVCell Q e o p x y i → BVCell Q e o p z g i) ∧
    (BVCell Q e o p x b i → BVCell Q e o p z t i) := by
  have cx : BPoClear Q e o p x := by
    rcases cell with ⟨a,_,⟨_,_,div⟩,_,_,xa,_⟩|⟨a,_,⟨_,_,div⟩,_,_,xa,_⟩
    · exact blf_clear w hp div.2.1 xa
    exact blf_clear w hp div.2.1 xa
  obtain ⟨zx,tb⟩ := blf_chord w hp hA hB chord ne pole cx yb
  have gy := bv_diff w hp tb (bv_equal w hp am_refl) tg (an_swap w yb)
  constructor
  · rintro ⟨a,c,pos,ap,cp,xa,yc⟩
    exact ⟨a,c,pos,ap,cp,blf_trans w hp zx xa,blf_trans w hp gy yc⟩
  rintro ⟨a,c,pos,ap,cp,xa,bc⟩
  exact ⟨a,c,pos,ap,cp,blf_trans w hp zx xa,blf_trans w hp tb bc⟩

/-- Equality of the full two-sign cell readings, including when a
    point has no finite reading at this prime. -/
theorem blf_cells (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (chord : BCuChord Q e o A B u v x y z t m d) (ne : ¬ SameRow Q x z)
    (pole : BPoAt Q e o p p u) (yb : IntrinsicSum Q y b o) (tg : IntrinsicSum Q t g o) :
    (BVCell Q e o p x y i ↔ BVCell Q e o p z g i) ∧
    (BVCell Q e o p x b i ↔ BVCell Q e o p z t i) := by
  have go := blf_cell (i := i) w hp hA hB chord ne pole yb tg
  have back := blf_cell (i := i) w hp hA hB (blf_swap w chord)
    (fun zx => ne (am_rev zx)) pole tg yb
  exact ⟨⟨fun h => (go (.inl h)).1 h,fun h => (back (.inr h)).2 h⟩,
    ⟨fun h => (go (.inr h)).2 h,fun h => (back (.inl h)).1 h⟩⟩

#print axioms blf_swap
#print axioms blf_cell
#print axioms blf_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
