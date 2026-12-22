import OPSharedImage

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

/-- Every even input admits a center beyond it whose own
    image contains all three returns. Take the original return. -/
theorem op_return_center (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (even : CountEven Q e o x) :
    ∃ n, rc_count Q e o n ∧ Smaller Q e o x n ∧
      ∀ i, Turn Q e o i → OPColumnReturn Q e i x n ∧ OPSharedImage Q e o i x n n := by
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have hn := rc_succ ha ae
  have xn := pairing_below w ae (count_square_bound w hx xx)
  exact ⟨n,hn,xn,fun _ hi => ⟨(op_column_return w hi hx xx ae n).mpr am_refl,
    (op_shared_image w hi hx even xx ae hn xn hn).mpr ⟨cd_self w hn,cd_self w hn⟩⟩⟩

/-- For a positive even input the returned image is immediate
    exactly when every center that works with its own mark
    beyond x is the returned row. -/
theorem op_center_only (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (even : CountEven Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) :
    CountCover Q e o n ↔
      ∀ p, rc_count Q e o p → Smaller Q e o x p → OPSharedImage Q e o i x p p → SameRow Q n p := by
  have ha := count_mul w hx hx xx
  have hn := rc_succ ha ae
  have nn := roc_live w ha ae
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ne : ¬ SameRow Q n e := fun ne =>
    aq_live w xx nx nx (rc_injective w ae (zero e).1 ne)
  constructor
  · intro cover p hp xp both
    have pn := ((op_shared_image w hi hx even xx ae hp xp hp).mp both).1
    rcases cover.2.2 p hp ((count_image_order w hn).mp pn) with back|full
    · exact cd_antisymm w ((count_image_order w hp).mpr back) pn
    obtain ⟨h,hh,he⟩ := (rc_cases hx).resolve_left nx
    exact (read_no_back w xp ⟨h,hh,(ag_rows w
      (am_rev ((count_image_top w hp).mp full)) am_refl am_refl).mp (an_swap w he)⟩).elim
  intro only
  refine ⟨count_image_inside w hn,fun full => ne ((count_image_top w hn).mp full),?_⟩
  intro r hr sub
  obtain ⟨s,hs,rs⟩ := (count_image_order w hn).mpr sub
  rcases op_bound w hr hx with rx|xr
  · have xs := (op_bound w hs hx).resolve_left fun sx => by
      obtain ⟨b,_,xs⟩ := cd_mul w hx hs
      have bs := op_within_mul w hs rx (aq_comm w rs (cd_axis w hs)) (aq_comm w xs (cd_axis w hs))
      exact read_no_back w ⟨e,count_one w,am_one_live w,ae⟩
        (within_trans w bs (op_within_mul w hx sx xs xx))
    have sr := aq_comm w rs (cd_axis w hs)
    have ns := only s hs xs ((op_shared_image w hi hx even xx ae hs xs hs).mpr ⟨⟨r,hr,sr⟩,cd_self w hs⟩)
    exact .inr ((count_image_top w hr).mpr ((am_cancel w nn (am_move w sr (am_rev ns) am_refl am_refl)
      (am_one_right w (cd_axis w hn))).mpr am_refl))
  have nr := only r hr xr ((op_shared_image w hi hx even xx ae hr xr hr).mpr ⟨⟨s,hs,rs⟩,cd_self w hr⟩)
  exact .inl (fun {_} h => cd_move w h (am_rev nr) am_refl)

#print axioms op_return_center
#print axioms op_center_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
