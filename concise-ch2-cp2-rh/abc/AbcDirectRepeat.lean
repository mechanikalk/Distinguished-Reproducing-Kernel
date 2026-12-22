import AbcFoldLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d m n q r s x y z A B : X}

/-- The radical of y divides the radical of b times q. The resulting
    quotient W multiplies the repeat of b to that of y. Since positive
    powers preserve the two endpoint radicals, the same W multiplies
    the new joint radical to rq. -/
theorem abc_direct_repeat (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (out : AbcPoint Q e o x y z m s)
    (nd : ¬ SameRow Q d o) (ax : rpow_at Q e o a d x) (cz : rpow_at Q e o c d z)
    (hq : rc_count Q e o q) (bq : am_mul Q e o b q y)
    (ab : AbcRepeatLeg Q e o b A) (cy : AbcRepeatLeg Q e o y B) :
    ∃ W R, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ am_mul Q e o A W B ∧
      am_mul Q e o r q R ∧ am_mul Q e o s W R := by
  have raised {i j k : X} (hi : rc_count Q e o i) (ij : rpow_at Q e o i d j)
      (rad : AbcRadical Q e o i k) : AbcRadical Q e o j k := by
    have div := abc_fold_divides w hi nd ij
    refine ⟨rad.1,?_⟩
    intro l hl
    constructor
    · intro kl p hp np cover pj
      exact (rad.2 l hl).mp kl p hp np cover
        (abc_prime_of_power w ((count_image_prime w hp np).mpr cover) hi ij pj)
    intro all
    exact (rad.2 l hl).mpr fun p hp np cover pi' => all p hp np cover (cd_trans w pi' div)
  obtain ⟨hA,E,rb,EA⟩ := ab
  obtain ⟨_,F,ry,FB⟩ := cy
  obtain ⟨J,hJ,Eq'⟩ := cd_mul w rb.1 hq
  have FJ : CountDvd Q e o F J := by
    refine (ry.2 J hJ).mpr ?_
    intro p hp np cover py
    rcases count_euclid w ((count_image_prime w hp np).mpr cover) base.2.1 hq bq py with pb|pq
    · exact (rb.2 J hJ).mp ⟨q,hq,Eq'⟩ p hp np cover pb
    exact cd_trans w pq ⟨E,rb.1,aq_comm w Eq' (cd_axis w hq)⟩
  obtain ⟨W,hW,FW⟩ := FJ
  have ny := out.2.2.2.1
  have nF := fun Fo => ny ((am_zero w FB).mpr (.inl Fo))
  have AJ := raq_cross w (aq_comm w Eq' (cd_axis w hq))
    (aq_comm w EA (cd_axis w hA)) (aq_comm w bq (cd_axis w hq))
  obtain ⟨K,_,AW⟩ := cd_mul w hA hW
  have KB := (am_cancel w nF (raq_cross w AW FW AJ) FB).mpr am_refl
  have AB := am_move w AW am_refl am_refl KB
  have nW : ¬ SameRow Q W o := fun Wo =>
    ny ((am_zero w FB).mpr (.inr ((am_zero w AB).mpr (.inr Wo))))
  obtain ⟨hc,nc,_⟩ := abc_positive w base
  obtain ⟨I,ra⟩ := abc_radical_exists w base.1 base.2.2.1
  obtain ⟨C,rc⟩ := abc_radical_exists w hc nc
  obtain ⟨T,IE,TC⟩ := abc_split_radical w base ra rb rc
  obtain ⟨U,IF,UC⟩ := abc_split_radical w out (raised base.1 ax ra) ry (raised hc cz rc)
  obtain ⟨Z,hZ,IJ⟩ := cd_mul w ra.1 hJ
  obtain ⟨R,_,CZ⟩ := cd_mul w rc.1 hZ
  have axis := cd_axis w rc.1
  exact ⟨W,R,hW,nW,AB,
    am_compose w (aq_comm w TC axis) (am_compose w IE Eq' IJ) CZ,
    am_compose w (aq_comm w UC axis) (am_compose w IF FW IJ) CZ⟩

#print axioms abc_direct_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
