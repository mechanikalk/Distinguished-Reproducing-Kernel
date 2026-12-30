import BMagReturn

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

/-- Scale the signed identity and its error by twice the requested
    magnification. The two signed contributions each fit in l times
    the square, and the error fits in twice this bound. Halving and
    cancelling the common positive factor gives the square test. -/
theorem blong_fit (w : rw_marked Q e o f M D P) {i' i'' e' f' : X}
    (hr : rc_count Q e o r) (hl : rc_count Q e o l) (nlive : ¬ SameRow Q l o)
    (hk : rc_count Q e o k) (hz : Whole Q e o z)
    (rr : am_mul Q e o r r n) (nn : am_mul Q e o n n s)
    (ll : IntrinsicSum Q l l c) (nl : am_mul Q e o n l p)
    (nr : am_mul Q e o n r t) (nc : am_mul Q e o n c g)
    (cz : am_mul Q e o c z x) (py : am_mul Q e o p y u)
    (ta : am_mul Q e o t a v) (gh : am_mul Q e o g h b)
    (xu : IntrinsicSum Q x u j) (gap : BCnGap Q e o j v b)
    (kk : IntrinsicSum Q k k m) (my : am_mul Q e o m y i)
    (ma : am_mul Q e o m a i') (mh : am_mul Q e o m h i'')
    (lr : am_mul Q e o l r e') (boundY : Box Q e o i n)
    (boundA : Box Q e o i' e') (boundH : Box Q e o i'' n)
    (kz : am_mul Q e o k z f') : Box Q e o f' s := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hn := count_mul w hr hr rr
  have hs := count_mul w hn hn nn
  have hc := count_add w hl hl ll
  have live : ¬ SameRow Q c o := fun co => nlive (ro_proper w (roc_nonnegative w hl)
    (roc_nonnegative w hl) ((ag_rows w am_refl am_refl co).mp ll)).1
  have hm := count_add w hk hk kk
  have hp := count_mul w hn hl nl
  have ht := count_mul w hn hr nr
  have hg := count_mul w hn hc nc
  obtain ⟨L',_,ls⟩ := cd_mul w hl hs
  obtain ⟨C',hC,cs⟩ := cd_mul w hc hs
  have LL := ad_right w grp ll ls ls cs
  have pn := am_compose w (aq_comm w nl (cd_axis w hl)) nn ls
  have te := aq_quad w nl rr nr lr pn
  have gn := am_compose w (aq_comm w nc (cd_axis w hc)) nn cs
  obtain ⟨U',mu,_⟩ := am_total w (cd_axis w hm) u
  obtain ⟨V',mv,_⟩ := am_total w (cd_axis w hm) v
  obtain ⟨B',mb,_⟩ := am_total w (cd_axis w hm) b
  obtain ⟨J',mj,_⟩ := am_total w (cd_axis w hm) j
  obtain ⟨X',mx,_⟩ := am_total w (cd_axis w hm) x
  have smallU := bq_box_mul w (be_self w hp) boundY (packet_commute w my py mu) pn
  have smallV := bq_box_mul w (be_self w ht) boundA (packet_commute w ma ta mv) te
  have BC := be_mono w hg (bk_upper w boundH) (packet_commute w mh gh mb) gn
  obtain ⟨d,Vd,err⟩ := bcn_gap_scale w gap (be_self w hm) mj mv mb
  obtain ⟨q,LC⟩ := plus L' C'
  have smallJ := be_plus w smallV (be_extent w BC err) Vd LC
  obtain ⟨u',cf,_⟩ := am_total w (cd_axis w hc) f'
  refine be_drop w hc live hs (whole_mul w (.inl hk) hz kz) cf cs ?_
  obtain ⟨p',two⟩ := plus e e
  refine bb_middle_half w two hk ((ri_double w two).mpr kk) (whole_mul w (.inl hc) hz cz)
    hC (packet_commute w cz kz cf) mx ?_
  intro d' CC
  exact bq_box_diff w smallJ smallU (ag_distrib w xu mx mu mj)
    (defect_assoc w (an_swap w LC) LL CC)

#print axioms blong_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
