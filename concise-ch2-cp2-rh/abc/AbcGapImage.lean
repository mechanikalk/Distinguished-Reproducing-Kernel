import AbcGapProbe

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

variable {A B C U : X → Prop}

/-- Retain every name of every output row of a paired motion
    sending the recovered unit to a. -/
def AbcImage (Q : X → X → Prop) (e o a : X) (I : X → Prop) : Prop :=
  ∃ F G, pmv_pair Q F G ∧ F e a ∧ ∀ x, I x ↔ RowMoved Q (rc_count Q e o) F x

theorem abc_image_exists (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) : ∃ I, AbcImage Q e o a I := by
  obtain ⟨F,G,pair,ea⟩ := (ra_axis w (cd_axis w ha)).resolve_left na
  exact ⟨RowMoved Q (rc_count Q e o) F,F,G,pmv_of pair,ea,fun _ => Iff.rfl⟩

theorem abc_image_read (w : rw_marked Q e o f M D P)
    (image : AbcImage Q e o a A) (x : X) : A x ↔ CountDvd Q e o a x := by
  obtain ⟨F,G,pair,ea,read⟩ := image
  exact (read x).trans (count_image_action w pair ea x)

/-- A candidate image reads the gap exactly when the three
    original images read their corresponding outputs together. -/
def AbcGapImage (Q : X → X → Prop) (e o a b r : X) (A B C U : X → Prop) : Prop :=
  ∀ d i j k, rc_count Q e o d → AbcGapProbe Q e o a b r d i j k →
    (U d ↔ A i ∧ B j ∧ C k)

/-- Testing all the probes determines the row of the generator.
    This includes probes at both candidate generators themselves. -/
theorem abc_gap_select (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hu : rc_count Q e o u) (ru : am_mul Q e o r u n)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hv : rc_count Q e o v) (iv : AbcImage Q e o v U) :
    AbcGapImage Q e o a b r A B C U ↔ SameRow Q v u := by
  have test : ∀ d i j k, rc_count Q e o d → AbcGapProbe Q e o a b r d i j k →
      (CountDvd Q e o u d ↔ A i ∧ B j ∧ C k) := by
    intro d i j k hd probe
    refine (abc_gap_iff w point hu ru hd probe).trans ?_
    have left := abc_image_read w ia i
    have right := abc_image_read w ib j
    have both := abc_image_read w ic k
    exact ⟨fun h => ⟨left.mpr h.1,right.mpr h.2.1,both.mpr h.2.2⟩,
      fun h => ⟨left.mp h.1,right.mp h.2.1,both.mp h.2.2⟩⟩
  constructor
  · intro check
    have eq : ∀ d, rc_count Q e o d → (CountDvd Q e o v d ↔ CountDvd Q e o u d) := by
      intro d hd
      obtain ⟨i,j,k,probe⟩ := abc_gap_probe w point hd
      exact (abc_image_read w iv d).symm.trans
        ((check d i j k hd probe).trans (test d i j k hd probe).symm)
    exact cd_antisymm w ((eq u hu).mpr (cd_self w hu)) ((eq v hv).mp (cd_self w hv))
  intro vu d i j k hd probe
  exact (abc_image_read w iv d).trans
    (((count_image_equal w hv hu).mp vu d).trans (test d i j k hd probe))

/-- A positive gap with all three readings and size g^k ≤ r(ab)^k
    exists exactly on the nonexceptional side of the height test.
    The reverse implication tests the actual gap, whatever the witness. -/
theorem abc_gap_height (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (ia : AbcImage Q e o a A)
    (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (kl : IntrinsicSum Q k e l) (ck : rpow_at Q e o c k x) (rl : rpow_at Q e o r l y)
    (ab : am_mul Q e o a b t) (tc : am_mul Q e o t c n) (tk : rpow_at Q e o t k v)
    (rv : am_mul Q e o r v z) :
    Within Q e o x y ↔ ∃ g i j h m, rc_count Q e o g ∧ (¬ SameRow Q g o) ∧
      AbcGapProbe Q e o a b r g i j h ∧ A i ∧ B j ∧ C h ∧
      rpow_at Q e o g k m ∧ Within Q e o m z := by
  obtain ⟨hc,_,hn,nn,hr,_,_⟩ := abc_positive w point
  obtain ⟨u,hu,nu,ru,_⟩ := abc_repeat w hn nn point.2.2.2.2.2.2.2
  obtain ⟨s,uk,hs,_⟩ := abc_power w hu nu (rpow_count ck)
  have order := abc_repeat_test w point ab tc hu ru kl ck rl tk uk rv
  have hz := count_mul w hr (abc_power_count w (count_mul w point.1 point.2.1 ab) tk) rv
  constructor
  · intro xy
    obtain ⟨i,j,h,probe⟩ := abc_gap_probe w point hu
    obtain ⟨ai,bj,ch⟩ := (abc_gap_iff w point hu ru hu probe).mp (cd_self w hu)
    exact ⟨u,i,j,h,s,hu,nu,probe,(abc_image_read w ia i).mpr ai,
      (abc_image_read w ib j).mpr bj,(abc_image_read w ic h).mpr ch,uk,
      (abc_order w hs hz).resolve_right (fun zs => read_no_back w (order.mpr zs) xy)⟩
  rintro ⟨g,i,j,h,m,hg,ng,probe,ai,bj,ch,gk,mz⟩
  have ug := (abc_gap_iff w point hu ru hg probe).mpr
    ⟨(abc_image_read w ia i).mp ai,(abc_image_read w ib j).mp bj,(abc_image_read w ic h).mp ch⟩
  have sz := within_trans w (abc_power_mono w hu hg (divisor_within w hu ng ug) uk gk) mz
  exact (abc_order w (abc_power_count w hc ck) (abc_power_count w hr rl)).resolve_right
    (fun yx => read_no_back w (order.mp yx) sz)

def AbcGapLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ a, rc_count Q e o a → (¬ SameRow Q a o) → ∃ I, AbcImage Q e o a I) ∧
  ∀ a b c n r, AbcPoint Q e o a b c n r →
    (∀ d, rc_count Q e o d → ∃ i j k, AbcGapProbe Q e o a b r d i j k) ∧
    (∀ A B C k l x y t v z, AbcImage Q e o a A → AbcImage Q e o b B → AbcImage Q e o c C →
      IntrinsicSum Q k e l → rpow_at Q e o c k x → rpow_at Q e o r l y →
      am_mul Q e o a b t → am_mul Q e o t c n → rpow_at Q e o t k v → am_mul Q e o r v z →
      (Within Q e o x y ↔ ∃ g i j h m, rc_count Q e o g ∧ (¬ SameRow Q g o) ∧
        AbcGapProbe Q e o a b r g i j h ∧ A i ∧ B j ∧ C h ∧
        rpow_at Q e o g k m ∧ Within Q e o m z)) ∧
    ∃ u, rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ am_mul Q e o r u n ∧
      (∃ A B C U, AbcImage Q e o a A ∧ AbcImage Q e o b B ∧ AbcImage Q e o c C ∧
        AbcImage Q e o u U ∧ AbcGapImage Q e o a b r A B C U) ∧
      ∀ A B C v V, AbcImage Q e o a A → AbcImage Q e o b B → AbcImage Q e o c C →
        rc_count Q e o v → AbcImage Q e o v V → (AbcGapImage Q e o a b r A B C V ↔ SameRow Q v u)

theorem abc_gap_laws (w : rw_marked Q e o f M D P) : AbcGapLaws Q e o := by
  refine ⟨fun _ => abc_image_exists w,?_⟩
  intro a b c n r point
  obtain ⟨hc,nc,hn,nn,_⟩ := abc_positive w point
  obtain ⟨u,hu,nu,ru,_⟩ := abc_repeat w hn nn point.2.2.2.2.2.2.2
  obtain ⟨A,ia⟩ := abc_image_exists w point.1 point.2.2.1
  obtain ⟨B,ib⟩ := abc_image_exists w point.2.1 point.2.2.2.1
  obtain ⟨C,ic⟩ := abc_image_exists w hc nc
  obtain ⟨U,iu⟩ := abc_image_exists w hu nu
  exact ⟨fun _ => abc_gap_probe w point,fun _ _ _ _ _ _ _ _ _ _ => abc_gap_height w point,
    u,hu,nu,ru,
    ⟨A,B,C,U,ia,ib,ic,iu,(abc_gap_select w point hu ru ia ib ic hu iu).mpr am_refl⟩,
    fun _ _ _ _ _ => abc_gap_select w point hu ru⟩

#print axioms AbcImage
#print axioms abc_image_exists
#print axioms abc_image_read
#print axioms AbcGapImage
#print axioms abc_gap_select
#print axioms abc_gap_height
#print axioms AbcGapLaws
#print axioms abc_gap_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
