import AbcLateGood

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- A chosen class modulo V ≥ 2 excludes two itself. -/
theorem abc_late_exclude (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hV : rc_count Q e o V) (dV : Within Q e o d V)
    (good : AbcLateClass Q e o V a) : ¬ CountDvd Q e o d a := by
  intro da
  have pd := abc_leg_two_prime w two
  exact read_no_back w (abc_ray_above w hV pd (good d pd da)) dV

theorem abc_late_good_decide (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h)
    (hV : rc_count Q e o V) (nV : ¬ SameRow Q V o) (dV : Within Q e o d V)
    (hY : rc_count Q e o Y) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (aY : Within Q e o a Y) :
    AbcLateGood Q e o d h V Y a ∨ ¬ AbcLateGood Q e o d h V Y a := by
  rcases (abc_late_class w hV nV ha na).1 with good|no
  · obtain ⟨U,hU,aa⟩ := cd_mul w ha ha
    have test := abc_late_finite w two hh hY aa ha na (abc_late_exclude w two hV dV good) aY
    rcases abc_late_decide w two hh hY hU ha na with yes|no
    · exact .inl ⟨good,test.mpr yes⟩
    exact .inr (fun both => no (test.mp both.2))
  exact .inr (fun both => no both.1)

/-- Scan through Y. When a count passes, join it with the
    previous result. Each prime power of the join comes from
    one of the two tested counts. -/
theorem abc_late_scan (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h)
    (hV : rc_count Q e o V) (nV : ¬ SameRow Q V o) (dV : Within Q e o d V)
    (hY : rc_count Q e o Y) :
    ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧ AbcLateGood Q e o d h V Y z ∧
      ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a Y →
        AbcLateGood Q e o d h V Y a → CountDvd Q e o a z := by
  refine rc_induct hY (fun i => Within Q e o i Y →
    ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧ AbcLateGood Q e o d h V Y z ∧
      ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a i →
        AbcLateGood Q e o d h V Y a → CountDvd Q e o a z) ?_ ?_ (abc_within_self w Y)
  · intro i io _
    refine ⟨e,count_one w,am_one_live w,abc_late_unit w d h V Y,?_⟩
    rintro a ha na ⟨b,hb,ab⟩ _
    exact (na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
      ((ag_rows w am_refl am_refl io).mp ab)).1).elim
  intro i j hi prev ij jY
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨b,hb,nb,old,cover⟩ := prev (within_trans w ⟨e,count_one w,ij⟩ jY)
  rcases abc_late_good_decide w two hh hV nV dV hY hj nj jY with yes|no
  · obtain ⟨z,hz,nz,bz,jz,each⟩ := abc_late_join w hb nb hj nj
    refine ⟨z,hz,nz,abc_late_combine w hY hz nz ?_,?_⟩
    · intro p s a hp pa az
      exact (each p s a hp pa az).elim (fun ab => abc_late_down w hb ab old)
        (fun aj => abc_late_down w hj aj yes)
    intro a ha na aj pass
    rcases odd_upper w ij aj with ai|eq
    · exact cd_trans w (cover a ha na ai pass) bz
    exact cd_move w jz (am_rev eq) am_refl
  refine ⟨b,hb,nb,old,?_⟩
  intro a ha na aj pass
  rcases odd_upper w ij aj with ai|eq
  · exact cover a ha na ai pass
  exact (no (abc_late_down w ha (cd_move w (cd_self w ha) eq am_refl) pass)).elim

#print axioms abc_late_exclude
#print axioms abc_late_good_decide
#print axioms abc_late_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
