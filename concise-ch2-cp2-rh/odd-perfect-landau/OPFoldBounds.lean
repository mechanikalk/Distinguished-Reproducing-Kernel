import OPFoldSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Both return gaps fit below y = 2t, since y = v+c = h+2u.
    Doubling the gap from t to its square gives the gap from y to x.
    Its successor is the complementary count at x+1. -/
theorem op_fold_bounds (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (uu : am_mul Q e o u u a) (aa : IntrinsicSum Q a a c) (cu : IntrinsicSum Q c u t)
    (tu : IntrinsicSum Q t u v) (ve : IntrinsicSum Q v e r)
    (cc : IntrinsicSum Q c c h) (he : IntrinsicSum Q h e s)
    (tt : am_mul Q e o t t l) (ll : IntrinsicSum Q l l x)
    (xe : IntrinsicSum Q x e j) (tv : IntrinsicSum Q t t y) :
    Within Q e o u x ∧ Within Q e o r x ∧ Within Q e o s x ∧
      ∃ z, rc_count Q e o z ∧ Within Q e o z x ∧ IntrinsicSum Q z y j := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,hb,be⟩ := (rc_cases hu).resolve_left nu
  have eu : Within Q e o e u := ⟨b,hb,an_swap w be⟩
  have ha := count_mul w hu hu uu
  have hc := count_add w ha ha aa
  have ht := count_add w hc hu cu
  have uy : Within Q e o u y := within_trans w ⟨c,hc,an_swap w cu⟩ ⟨t,ht,tv⟩
  have ec : Within Q e o e c :=
    within_trans w (within_trans w eu (count_square_bound w hu uu)) ⟨a,ha,aa⟩
  have ry := (op_shift w ve (bezout_translate w (an_swap w cu) tu tv)).mpr ec
  obtain ⟨d,ud⟩ := plus u u
  have hd := raq_medial w cu cu cc ud tv
  have sy := (op_shift w he hd).mpr (within_trans w eu ⟨u,hu,ud⟩)
  obtain ⟨k,hk,tk⟩ := count_square_bound w ht tt
  obtain ⟨m,kk⟩ := plus k k
  have hm := count_add w hk hk kk
  have ym := raq_medial w tk tk tv kk ll
  have yx : Within Q e o y x := ⟨m,hm,ym⟩
  obtain ⟨z,me⟩ := plus m e
  exact ⟨within_trans w uy yx,within_trans w ry yx,within_trans w sy yx,
    z,rc_succ hm me,(op_shift w me (an_swap w ym)).mpr (within_trans w eu uy),
    an_swap w (az_rotate w ym me xe)⟩

#print axioms op_fold_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
