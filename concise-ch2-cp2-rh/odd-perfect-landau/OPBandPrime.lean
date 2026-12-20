import OPBandSmall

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

/-- One product suffices for every nonunit through the successor
    of the square. Its coprime rows in that range are exactly the
    immediate rows beyond the endpoint. -/
theorem op_band_prime (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : am_mul Q e o m m b) (be : IntrinsicSum Q b e n)
    (prod : OPRowProduct Q e o (OPResidueBand Q e o m) m a)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pe : ¬ SameRow Q p e)
    (pn : Within Q e o p n) :
    CountCoprime Q e o a p ↔ Smaller Q e o m p ∧ CountCover Q e o p := by
  obtain ⟨_,all,avoid⟩ := op_band_all w prod
  constructor
  · intro cop
    have unit : ∀ r, rc_count Q e o r → Within Q e o r m → CountDvd Q e o r p → SameRow Q r e := by
      intro r hr rm rp
      have nr : ¬ SameRow Q r o := by
        obtain ⟨_,_,mul⟩ := rp
        exact fun ro => np ((am_zero w mul).mpr (.inl ro))
      exact cop r hr (all r hr nr rm) rp
    refine ⟨(op_bound w hp hm).resolve_left (fun pm => pe (unit p hp pm (cd_self w hp))),
      (count_image_prime w hp np).mp ⟨hp,np,pe,?_⟩⟩
    intro r s hr hs rs
    rcases op_band_small w hm nm mm be pn hr hs rs with rm|sm
    · exact .inl (unit r hr rm ⟨s,hs,rs⟩)
    exact .inr (unit s hs sm ⟨r,hr,aq_comm w rs (cd_axis w hs)⟩)
  rintro ⟨mp,cover⟩
  exact op_image_coprime w hp cover (avoid p ((count_image_prime w hp np).mpr cover) mp)

#print axioms op_band_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
