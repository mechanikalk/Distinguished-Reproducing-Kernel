import BAReturn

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

/-- The square of the reading is bounded by k times the cube of its index. -/
def BBCube (Q : X → X → Prop) (e o k n x : X) : Prop :=
  ∀ a b c t, am_mul Q e o x x a → am_mul Q e o n n b →
    am_mul Q e o n b c → am_mul Q e o k c t → Within Q e o a t

/-- Multiplying two readings multiplies their bounds and their indices. -/
theorem bb_combine (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hk : rc_count Q e o k)
    (hd : rc_count Q e o d) (hm : rc_count Q e o m)
    (dm : am_mul Q e o d m n) (xy : am_mul Q e o x y z)
    (jk : am_mul Q e o j k l) (first : BBCube Q e o j d x)
    (second : BBCube Q e o k m y) (hx : Whole Q e o x)
    (hy : Whole Q e o y) : BBCube Q e o l n z := by
  intro a b c t zz nn nb lc
  obtain ⟨A,xx,_⟩ := am_total w (am_star_axis w (whole_real w hx)) x
  obtain ⟨B,yy,_⟩ := am_total w (am_star_axis w (whole_real w hy)) y
  obtain ⟨D',hD,dd⟩ := cd_mul w hd hd
  obtain ⟨M',hM,mm⟩ := cd_mul w hm hm
  obtain ⟨R,hR,dD⟩ := cd_mul w hd hD
  obtain ⟨S,hS,mM⟩ := cd_mul w hm hM
  obtain ⟨J,_,jR⟩ := cd_mul w hj hR
  obtain ⟨K,hK,kS⟩ := cd_mul w hk hS
  have AJ := first A D' R J xx dd dD jR
  have BK := second B M' S K yy mm mM kS
  have DM := aq_quad w dm dm dd mm nn
  have RS := aq_quad w dm DM dD mM nb
  have JK := aq_quad w jk RS jR kS lc
  have AB := aq_quad w xy xy xx yy zz
  have hA := whole_square w hx xx
  obtain ⟨V,_,AK⟩ := cd_mul w hA hK
  exact within_trans w (be_mono w hA BK AB AK)
    (be_mono w hK AJ (aq_comm w AK (cd_axis w hK)) (aq_comm w JK (cd_axis w hK)))

/-- A linear bound with factor c gives a cubic bound when c² ≤ jd. -/
theorem bb_square (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d) (_hj : rc_count Q e o j)
    (cd : am_mul Q e o c d r) (box : Box Q e o x r)
    (cc : am_mul Q e o c c b) (jd : am_mul Q e o j d v)
    (bv : Within Q e o b v) : BBCube Q e o j d x := by
  intro a i q t xx dd di jq
  have hi := count_mul w hd hd dd
  have hr := count_mul w hc hd cd
  obtain ⟨u,_,rr⟩ := cd_mul w hr hr
  have bi := aq_quad w cd cd cc dd rr
  have iv := packet_commute w jd (aq_comm w di (cd_axis w hi)) jq
  exact within_trans w (bk_upper w (bq_box_mul w box box xx rr))
    (be_mono w hi bv (aq_comm w bi (cd_axis w hi)) iv)

/-- For a positive count, comparison of squares bounds both signs. -/
theorem bb_square_root (w : rw_marked Q e o f M D P)
    (hr : Whole Q e o r) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (rr : am_mul Q e o r r a) (ss : am_mul Q e o s s b)
    (ab : Within Q e o a b) : Box Q e o r s := by
  obtain ⟨i,hi,sign,ii⟩ : ∃ i, rc_count Q e o i ∧
      (SameRow Q r i ∨ IntrinsicSum Q i r o) ∧ am_mul Q e o i i a := by
    rcases hr with h|⟨i,hi,ir⟩
    · exact ⟨r,h,.inl am_refl,rr⟩
    exact ⟨i,hi,.inr ir,bs_neg_sq w rr (an_swap w ir)⟩
  refine ⟨i,hi,?_,sign⟩
  obtain ⟨d,hd,id'|sd⟩ := rc_distance w hi hs
  · exact ⟨d,hd,id'⟩
  obtain ⟨v,_,si⟩ := cd_mul w hs hi
  have va := be_mono w hi ⟨d,hd,sd⟩ (aq_comm w si (cd_axis w hi)) ii
  exact be_order w hs ns hi hs si ss (within_trans w va ab)

/-- Once n reaches t²k the magnified reading lies in the box of radius n². -/
theorem bb_small (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (ht : rc_count Q e o t)
    (tt : am_mul Q e o t t u) (uk : am_mul Q e o u k v)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (vn : Within Q e o v n) (hx : Whole Q e o x)
    (bound : BBCube Q e o k n x) (tx : am_mul Q e o t x r)
    (nn : am_mul Q e o n n s) : Box Q e o r s := by
  have hs := count_mul w hn hn nn
  have hu := count_mul w ht ht tt
  have hr := whole_mul w (.inl ht) hx tx
  obtain ⟨A,xx,_⟩ := am_total w (am_star_axis w (whole_real w hx)) x
  obtain ⟨B,rr,_⟩ := am_total w (am_star_axis w (whole_real w hr)) r
  obtain ⟨C,hC,ns⟩ := cd_mul w hn hs
  obtain ⟨L,hL,kC⟩ := cd_mul w hk hC
  obtain ⟨J,_,uL⟩ := cd_mul w hu hL
  obtain ⟨S,_,ss⟩ := cd_mul w hs hs
  have uA := aq_quad w tx tx tt xx rr
  have vC := am_compose w uk kC uL
  have nC := bhc_assoc w nn ns ss
  have BJ := be_mono w hu (bound A s C L xx nn ns kC) uA uL
  have JS := be_mono w hC vn (aq_comm w vC (cd_axis w hC)) (aq_comm w nC (cd_axis w hC))
  exact bb_square_root w hr hs (aq_live w nn nz nz) rr ss (within_trans w BJ JS)

#print axioms BBCube
#print axioms bb_combine
#print axioms bb_square
#print axioms bb_square_root
#print axioms bb_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
