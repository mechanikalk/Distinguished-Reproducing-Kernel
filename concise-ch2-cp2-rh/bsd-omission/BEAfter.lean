import BEStretch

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Beyond one count the same ratio bounds all double totals. -/
def BEAfter (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (k r : X) : Prop :=
  ∃ b, rc_count Q e o b ∧ ∀ n u, rc_count Q e o n → ¬ SameRow Q n o →
    Within Q e o b n → BOTotal Q e o F n u → BEBox Q e o k r n u

theorem be_after (w : rw_marked Q e o f M D P) :
    BOThin Q e o F ↔ ∀ k, rc_count Q e o k → ¬ SameRow Q k o → BEAfter Q e o F k e := by
  constructor
  · intro thin k hk nk
    obtain ⟨b,hb,all⟩ := thin k hk nk
    refine ⟨b,hb,?_⟩
    intro n u hn nn bn obs
    obtain ⟨x,ku,_⟩ := am_total w (cd_axis w hk) u
    obtain ⟨d,_,sq⟩ := cd_mul w hn hn
    exact ⟨x,d,d,ku,sq,am_one_left,all n u x d hn nn bn obs ku sq⟩
  intro small k hk nk
  obtain ⟨b,hb,all⟩ := small k hk nk
  exact ⟨b,hb,fun n u _ _ hn nn bn obs ku sq =>
    be_read w (all n u hn nn bn obs) ku sq am_one_left⟩

theorem be_shrink (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (hn : rc_count Q e o n) (hu : Whole Q e o u)
    (pk : am_mul Q e o p k j) (box : BEBox Q e o j r n u) : BEBox Q e o k r n u := by
  obtain ⟨s,_,pr⟩ := cd_mul w hp hr
  have rs := be_mono w hr (be_pos w hp np) (am_one_right w (cd_axis w hr))
    (aq_comm w pr (cd_axis w hr))
  exact be_reduce w hp np hk hr hn hu pk pr (be_more w hn rs box)

theorem be_skip (w : rw_marked Q e o f M D P)
    (ax : IntrinsicSum Q a x u) (bx : IntrinsicSum Q b x v)
    (uv : Within Q e o u v) : Within Q e o a b := by
  obtain ⟨d,hd,ud⟩ := uv
  exact ⟨d,hd,an_swap w (az_difference w ud (an_swap w bx) (an_swap w ax))⟩

/-- A fixed threshold works on both earlier endpoints once the
    new endpoint reaches the old threshold plus two, scaled by p. -/
theorem be_later (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (hk : rc_count Q e o k)
    (hr : rc_count Q e o r) (pk : am_mul Q e o p k j) (tail : BEAfter Q e o F k r) :
    BEAfter Q e o (BKStride Q e o F p) j r := by
  obtain ⟨b,hb,all⟩ := tail
  obtain ⟨c,hc,pb⟩ := cd_mul w hp hb
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,cp⟩ := plus c p
  obtain ⟨t,dp⟩ := plus d p
  refine ⟨t,count_add w (count_add w hc hp cp) hp dp,?_⟩
  intro n v hn nn tn obs
  refine be_stride w data hp np hk hr pk hn nn ?_ obs
  rintro i u hi ⟨x,y,z,pi',_,xp,yp,nz⟩ read
  have bi := be_order w hp np hb hi pb pi' (be_skip w cp xp
    (be_skip w dp yp (within_trans w tn nz)))
  rcases hs_row_cases w i o with io|ni
  · have uo := bk_empty w io read
    exact ⟨o,o,o,am_move w (am_zero_right w (cd_axis w hk)) am_refl (am_rev uo) am_refl,
      am_move w am_zero_left (am_rev io) am_refl am_refl,
      am_zero_right w (cd_axis w hr),be_self w (rc_null am_refl)⟩
  exact all i u hi ni bi read

#print axioms BEAfter
#print axioms be_after
#print axioms be_shrink
#print axioms be_skip
#print axioms be_later
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
