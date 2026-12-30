import BLfSlope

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

/-- The third point agrees with the opposite of the old point.
    The slope kills both the horizontal gap and the sum of the
    ordinates in the same prime reading. -/
theorem blf_chord (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (chord : BCuChord Q e o A B u v x y z t m d) (ne : ¬ SameRow Q x z)
    (pole : BPoAt Q e o p p u) (cx : BPoClear Q e o p x) (neg : IntrinsicSum Q y b o) :
    BVAt Q e o p z x ∧ BVAt Q e o p t b := by
  obtain ⟨cz,pm⟩ := blf_slope w hp hA hB chord pole cx
  obtain ⟨_,pt,last,rm,_,_,lx,lz,_⟩ := chord
  have grp := an_group w
  have cy := bpo_pair_ordinate w hp hA hB pt cx
  have ct := bpo_pair_ordinate w hp hA hB last cz
  obtain ⟨g,xg⟩ := grp.reversible.onto x z
  obtain ⟨r,yr⟩ := grp.reversible.onto y t
  obtain ⟨s,ys⟩ := grp.reversible.toProbeSum.total y t
  have cr := bpo_sub w hp ct cy (an_swap w yr)
  have mg := bp_line_gap w lx lz xg yr
  obtain ⟨k,form⟩ := bcu_quot w (zr_axis w pt.1) (zr_axis w last.1) A
  have ms := (bcu_quot_test w hA hB pt last.1 last.2.1 lx lz form ys).1 ne last
  obtain ⟨a,l,i,j,xx,xz,zl,ia,jA⟩ := form
  have ci := bpo_mul w hp cz (bpo_add w hp cx cz xz) zl
  have cj := bpo_add w hp ci (bpo_mul w hp cx cx xx) ia
  have ck := bpo_add w hp cj (bpo_whole w hp hA) jA
  exact ⟨⟨g,xg,blf_divide w hp rm pm mg cr⟩,
    ⟨s,an_swap w (ro_back w (an_swap w ys) neg),blf_divide w hp rm pm ms ck⟩⟩

/-- Compose a lifted coordinate with a fixed grid reading. -/
theorem blf_trans (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (zx : BVAt Q e o p z x) (xa : BVAt Q e o p x a) :
    BVAt Q e o p z a := by
  obtain ⟨d,xd,zero⟩ := zx
  exact bv_add w hp xa ⟨d,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1,zero⟩
    xd ((an_group w).reversible.toProbeSum.zero (ra_origin w) a).2

#print axioms blf_chord
#print axioms blf_trans
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
