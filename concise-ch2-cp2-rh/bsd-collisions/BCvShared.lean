import BCvJoint
import BCvMirrorSigns
import BCvReverse
import BCvOther
import BCvMultipleCases
import BCvRectangle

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

/-- Every value of the original cubic occurs at most three times. -/
theorem bcv_at_most_three (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A)
    (xs : BCvRow Q e o p C (fun x => BCvValue Q e o A B p x t))
    (left : CountRead Q e o C p a i) (two : IntrinsicSum Q e e u)
    (three : IntrinsicSum Q u e v) : Within Q e o a v := by
  rcases bcv_multiple_cases w hp hA xs left two three with low|
    ⟨_,_,_,_,_,_,_,_,_,au|⟨_,_,_,_,_,_,av⟩⟩
  · exact within_trans w low ⟨u,rc_succ (count_one w) two,an_swap w three⟩
  · exact ⟨e,count_one w,(ag_rows w (am_rev au) am_refl am_refl).mp three⟩
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr av⟩

/-- The second partition of the same affine scan reads the label
    at the opposite abscissa. The third grid uses the first ordinate. -/
theorem bcv_shared (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (BB : IntrinsicSum Q B B E) (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (sq : am_mul Q e o p p m)
    (affine : CountRead Q e o (BUHit Q e o A B p) m c k)
    (circle : CountRead Q e o (BCvRing Q e o E p) m d l) :
    BCvMirror Q e o u v p p p c c d p := by
  have hu := rc_succ (count_one w) two
  have hv := rc_succ hu three
  have values := bcv_value w hp hA hB
  have hE := whole_add w hB hB BB
  have back := bcv_reverse w hp hA hB
  have other := bcv_other w hp hE
  have roots := bcv_root w hp
  obtain ⟨_,full⟩ := bcv_full w hp.1
  refine bcv_joint (Test:=BCvMirror Q e o u v) w hp.1
    (bcv_steps w values) (bcv_steps w back) (bcv_steps w roots) (bcv_steps w other)
    (bcv_labels w hp sq values) (bcv_labels w hp sq back) (bcv_labels w hp sq roots)
    (bcv_mirror_zero w hu hv) (bcv_mirror_add w hu hv) ?_
    full full full full affine affine circle
  intro t ht tp V W Y Z I J K fv fw fy fz fi fj fk a b c d g h i _ _ _ _ _ _ _ ra rb rc rd rg rh ri
  obtain ⟨r,tr⟩ := (an_group w).reversible.onto t E
  have hr := bpo_diff w hE (.inl ht) (an_swap w tr)
  have xs := bcv_row w values ht tp fv
  have vs := bcv_row w back ht tp fw
  have ys := bcv_row w roots ht tp fy
  have zs := bcv_other_row w hp tr (bcv_row w other ht tp fz)
  have ab := bcv_permute w hp xs vs ra rb
  have ac := bcv_rectangle w hp sq xs ys (bcv_affine w hA hB hp sq ht tp fi) ra rc rg
  have bd := bcv_rectangle w hp sq vs zs (bcv_reversed w hA hB hp sq BB ht tp tr fj) rb rd rh
  have cd := bcv_rectangle w hp sq ys zs (bcv_ring w hp ht tp tr fk) rc rd ri
  exact bcv_mirror w (count_read_counts w ra).2.1 (count_read_counts w rc).2.1
    (count_read_counts w rd).2.1 (count_read_counts w rg).2.1
    (count_read_counts w rh).2.1 (count_read_counts w ri).2.1 hu hv
    ac (am_move w bd (am_rev ab) am_refl am_refl) cd
    (bcv_at_most_three w hp hA xs ra two three)
    (bcv_two w hp (.inl ht) ys rc two) (bcv_two w hp hr zs rd two)

#print axioms bcv_at_most_three
#print axioms bcv_shared
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
