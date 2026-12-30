import AbcMirrorPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c h i j n r u z C : X}

/-- Multiplying the sum by the gap leaves twice the smaller
    square to reach z. The larger square lies within z and
    doubling its root reaches at least the original sum. -/
theorem abc_mirror_even_size (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (aa : am_mul Q e o a a i)
    (bb : am_mul Q e o b b j) (ij : IntrinsicSum Q i j z)
    (cc : am_mul Q e o c c C) (hh : rc_count Q e o h)
    (gap : IntrinsicSum Q a h b ∨ IntrinsicSum Q b h a) (ch : am_mul Q e o c h u) :
    Smaller Q e o u z ∧ Within Q e o z C ∧
      ∃ y, rc_count Q e o y ∧ (∃ Y, am_mul Q e o y y Y ∧ Within Q e o Y z) ∧
        ∃ D, IntrinsicSum Q y y D ∧ Within Q e o c D := by
  have ha := point.1
  have hb := point.2.1
  have hc := (abc_positive w point).1
  have sum := point.2.2.2.2.2.1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,ht,ab⟩ := cd_mul w ha hb
  obtain ⟨p,_,ac⟩ := cd_mul w ha hc
  obtain ⟨q,_,bc⟩ := cd_mul w hb hc
  obtain ⟨v,tt⟩ := plus t t
  have it := ag_distrib w sum aa ab ac
  have tj := ag_distrib w sum (aq_comm w ab (cd_axis w hb)) bb bc
  have pq := ad_right w (an_group w) sum ac bc cc
  have zC : Within Q e o z C :=
    ⟨v,count_add w ht ht tt,raq_medial w it (an_swap w tj) ij tt pq⟩
  have ordered {x y A B : X} (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
      (hy : rc_count Q e o y) (xh : IntrinsicSum Q x h y) (xy : IntrinsicSum Q x y c)
      (xx : am_mul Q e o x x A) (yy : am_mul Q e o y y B) (AB : IntrinsicSum Q A B z) :
      Smaller Q e o u z ∧ Within Q e o z C ∧
        ∃ y, rc_count Q e o y ∧ (∃ Y, am_mul Q e o y y Y ∧ Within Q e o Y z) ∧
          ∃ D, IntrinsicSum Q y y D ∧ Within Q e o c D := by
    have Au := abc_square_difference w hx hy xh xy xx yy (aq_comm w ch (cd_axis w hh))
    have hA := count_mul w hx hx xx
    obtain ⟨W,AA⟩ := plus A A
    have uW := az_rotate w (an_swap w Au) AA (an_swap w AB)
    obtain ⟨L,dbl⟩ := plus y y
    have hsum := az_rotate w (an_swap w xh) xy dbl
    exact ⟨⟨W,count_add w hA hA AA,abc_add_live w hA hA (aq_live w xx nx nx) AA,uW⟩,
      zC,y,hy,⟨B,yy,A,hA,an_swap w AB⟩,L,dbl,h,hh,an_swap w hsum⟩
  rcases gap with ah|bh
  · exact ordered ha point.2.2.1 hb ah sum aa bb ij
  exact ordered hb point.2.2.2.1 ha bh (an_swap w sum) bb aa (an_swap w ij)

#print axioms abc_mirror_even_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
