import BWnChord
import BWnNext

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

/-- Subtract the two actual endpoint totals and the controlled error.
    The change over r steps determines r times the first sum at n. -/
theorem bwn_tangent (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (root : BWnRoot Q e o n r)
    (nr : IntrinsicSum Q n r t) (hp : rc_count Q e o p)
    (ph : am_mul Q e o p h x)
    (tt : am_mul Q e o t t s) (ss : IntrinsicSum Q s s b) (bb : IntrinsicSum Q b b c)
    (cs : IntrinsicSum Q c s d)
    (test : ∀ v g a y z, BOTotal Q e o G n v → BOTotal Q e o G t g →
      IntrinsicSum Q v a g → am_mul Q e o p a y → am_mul Q e o n n z → Box Q e o y z)
    (err : ∀ v g u l y z q, BOTotal Q e o G n v → BOTotal Q e o G t g →
      IntrinsicSum Q v h u → IntrinsicSum Q u l g → am_mul Q e o p l y →
      am_mul Q e o r t z → am_mul Q e o z r q → Box Q e o y q) : Box Q e o x d := by
  have grp := an_group w
  have ht := count_add w hn root.1 nr
  have fit : Within Q e o n t := ⟨r,root.1,nr⟩
  have axis := cd_axis w hp
  obtain ⟨v,left⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨g,right⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) ht
  obtain ⟨u,vh⟩ := grp.reversible.toProbeSum.total v h
  obtain ⟨l,ul⟩ := grp.reversible.onto u g
  obtain ⟨a,hl⟩ := grp.reversible.toProbeSum.total h l
  obtain ⟨b₁,pa,_⟩ := am_total w axis a
  obtain ⟨d₁,pl,_⟩ := am_total w axis l
  obtain ⟨k,_,nk⟩ := cd_mul w hn hn
  obtain ⟨z,hz,rz⟩ := cd_mul w root.1 ht
  obtain ⟨q,_,zq⟩ := cd_mul w hz root.1
  obtain ⟨i,rr,fit'⟩ := root.2.1
  have qs := be_mono w ht (within_trans w fit' fit) (bhc_assoc w
    (aq_comm w rz (cd_axis w ht)) rr zq) tt
  have box := be_extent w qs (err v g u l d₁ z q left right vh ul pl rz zq)
  have change := test v g a b₁ k left right (az_rotate w vh hl ul) pa nk
  have ub := bq_box_diff w (be_extent w (be_both w hn ht fit nk tt) change)
    box (ag_distrib w hl ph pl pa) ss
  have hs := count_mul w ht ht tt
  exact be_extent w (within_trans w ⟨b,count_add w hs hs ss,bb⟩ ⟨s,hs,cs⟩) ub

#print axioms bwn_tangent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
