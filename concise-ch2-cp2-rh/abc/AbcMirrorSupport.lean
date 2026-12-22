import AbcTriLaws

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

variable {K H W : X}

/-- A product is detected by either factor at every prime image. -/
theorem abc_mirror_factors (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (ab : am_mul Q e o a b t) (hp : CountPrime Q e o p) :
    CountDvd Q e o p t ↔ CountDvd Q e o p a ∨ CountDvd Q e o p b := by
  refine ⟨count_euclid w hp ha hb ab,?_⟩
  rintro (pa|pb)
  · exact cd_trans w pa ⟨b,hb,ab⟩
  exact cd_trans w pb ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩

/-- At the square, one leg is c h and the other has the support
    of a b. The exact new radical is therefore rad(r h z). -/
theorem abc_mirror_radical (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (out : AbcPoint Q e o i j K m s)
    (legs : AbcLegs Q e o i j K u v z)
    (hh : rc_count Q e o h) (ch : am_mul Q e o c h u)
    (pass : ∀ p, CountPrime Q e o p →
      (CountDvd Q e o p v ↔ CountDvd Q e o p a ∨ CountDvd Q e o p b))
    (rh : am_mul Q e o r h H) (Hz : am_mul Q e o H z W) :
    AbcRadical Q e o W s := by
  obtain ⟨hc,_,hn,_⟩ := abc_positive w point
  obtain ⟨ha,hb,_,_,_,_,⟨_,ab,tc⟩,rad⟩ := point
  obtain ⟨_,g,uv,tz,gs⟩ := abc_leg_radical w out legs
  have rn := (rad.2 n hn).mpr (fun _ _ _ _ pn => pn)
  have same : ∀ p, CountPrime Q e o p → (CountDvd Q e o p g ↔ CountDvd Q e o p W) := by
    intro p hp
    have left := abc_support_product w legs.1 legs.2.1 legs.2.2.1 uv tz hp
    have right := abc_support_product w rad.1 hh legs.2.2.1 rh Hz hp
    have base := abc_support_product w ha hb hc ab tc hp
    have lift := abc_mirror_factors w hc hh ch hp
    have pr := (rad.2 r rad.1).mp (cd_self w rad.1) p hp.1 hp.2.1
      ((count_image_prime w hp.1 hp.2.1).mp hp)
    constructor
    · intro pg
      apply right.mpr
      rcases left.mp pg with pu|pv|pz
      · rcases lift.mp pu with pc|ph
        · exact .inl (pr (base.mpr (.inr (.inr pc))))
        exact .inr (.inl ph)
      · rcases (pass p hp).mp pv with pa|pb
        · exact .inl (pr (base.mpr (.inl pa)))
        exact .inl (pr (base.mpr (.inr (.inl pb))))
      exact .inr (.inr pz)
    intro pW
    apply left.mpr
    rcases right.mp pW with hit|ph|pz
    · rcases base.mp (cd_trans w hit rn) with pa|pb|pc
      · exact .inr (.inl ((pass p hp).mpr (.inl pa)))
      · exact .inr (.inl ((pass p hp).mpr (.inr pb)))
      exact .inl (lift.mpr (.inl pc))
    · exact .inl (lift.mpr (.inr ph))
    exact .inr (.inr pz)
  refine ⟨gs.1,?_⟩
  intro d hd
  constructor
  · intro sd p hp np cover pW
    exact (gs.2 d hd).mp sd p hp np cover
      ((same p ((count_image_prime w hp np).mpr cover)).mpr pW)
  intro all
  exact (gs.2 d hd).mpr (fun p hp np cover pg =>
    all p hp np cover ((same p ((count_image_prime w hp np).mpr cover)).mp pg))

#print axioms abc_mirror_factors
#print axioms abc_mirror_radical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
