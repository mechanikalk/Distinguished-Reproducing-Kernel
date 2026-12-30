import BFrBase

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

/-- Both signs in the original filter use the same three summands.
    Passing to magnitudes costs the two absolute multipliers once. -/
theorem bfr_filter_scan (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : BOData Q e o H) (two : BOData Q e o I)
    (dst : BOData Q e o G) (hd : rc_count Q e o d) (hl : rc_count Q e o l)
    (ad : Box Q e o a d) (pl : Box Q e o p l)
    (rel : ∀ i x y z t, rc_count Q e o i → ¬ SameRow Q i o →
      F i x → H i y → I i z → G i t → BEEq Q e o p a x y z t)
    (hn : rc_count Q e o n) (first : BOScan Q e o (BSmSize Q e o F) o n x)
    (second : BOScan Q e o (BSmSize Q e o H) o n y)
    (third : BOScan Q e o (BSmSize Q e o I) o n z)
    (last : BOScan Q e o (BSmSize Q e o G) o n t) :
    ∃ b c r s, am_mul Q e o d y b ∧ am_mul Q e o l z c ∧
      IntrinsicSum Q b c r ∧ IntrinsicSum Q r t s ∧ Within Q e o x s := by
  refine bng_pack_scan w (bmag_size_data w src) (bmag_size_data w one)
    (bmag_size_data w two) (bmag_size_data w dst) hd hl ?_ hn first second third last
  rintro i x y z t hi ni ⟨_,X',ix,sx⟩ ⟨hy,Y',iy,sy⟩ ⟨hz,Z',iz,sz⟩ ⟨ht,T',it,st⟩
  obtain ⟨u,v,r,pz,ay,xu,tv⟩ := rel i X' Y' Z' T' hi ni ix iy iz it
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,_,dy⟩ := cd_mul w hd hy
  obtain ⟨c,_,lz⟩ := cd_mul w hl hz
  obtain ⟨g,bc⟩ := plus b c
  obtain ⟨s,gt⟩ := plus g t
  obtain ⟨j,bt⟩ := plus b t
  have mid := be_plus w (bq_box_mul w ad ⟨y,hy,bo_inside w,sy⟩ ay dy)
    ⟨t,ht,bo_inside w,st⟩ (an_swap w tv) bt
  have total := bq_box_diff w mid (bq_box_mul w pl ⟨z,hz,bo_inside w,sz⟩ pz lz)
    xu (bp_swap w bc gt bt)
  refine ⟨b,c,g,s,dy,lz,bc,gt,bk_upper w ?_⟩
  rcases sx with eq|neg
  · exact bo_box w eq total
  exact be_neg w (an_swap w neg) total

#print axioms bfr_filter_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
