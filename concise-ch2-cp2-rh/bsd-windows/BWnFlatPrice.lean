import BWnChord
import BWnNext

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

/-- The length factor cancels against the stronger scale of the
    initial first-sum bound, using only r squared at most n. -/
theorem bwn_flat_slope (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (hk : rc_count Q e o k)
    (ck : am_mul Q e o c k p) (hn : rc_count Q e o n)
    (root : BWnRoot Q e o n r) (cr : am_mul Q e o c r l)
    (hj : rc_count Q e o j) (jl : Within Q e o j l)
    (ha : Whole Q e o a) (ja : am_mul Q e o j a h)
    (pa : am_mul Q e o p a x) (nr : am_mul Q e o n r b) (small : Box Q e o x b)
    (kh : am_mul Q e o k h y) (sq : am_mul Q e o n n z) : Box Q e o y z := by
  have hz := count_mul w hn hn sq
  have hb := count_mul w hn root.1 nr
  obtain ⟨u,rr,un⟩ := root.2.1
  obtain ⟨s,hs,cn⟩ := cd_mul w hc hn
  obtain ⟨v,_,cz⟩ := cd_mul w hc hz
  obtain ⟨t,_,lb⟩ := cd_mul w (count_mul w hc root.1 cr) hb
  obtain ⟨d,_,jb⟩ := cd_mul w hj hb
  obtain ⟨g,ph,_⟩ := am_total w (cd_axis w (count_mul w hc hk ck)) h
  have dt := be_mono w hb jl (aq_comm w jb (cd_axis w hb)) (aq_comm w lb (cd_axis w hb))
  have tv := be_mono w hs un (aq_quad w cr nr cn rr lb) (am_compose w cn sq cz)
  exact be_drop w hc nc hz (whole_mul w (.inl hk) (whole_mul w (.inl hj) ha ja) kh)
    (bhc_assoc w ck kh ph) cz (be_extent w (within_trans w dt tv)
      (bq_box_mul w (be_self w hj) small (packet_commute w pa ja ph) jb))

/-- For l = c r and N = n + l the chord allowance l N j is
    bounded by 2 c squared times the square of n. -/
theorem bwn_flat_price (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (cc : am_mul Q e o c c d)
    (two : IntrinsicSum Q e e p) (dp : am_mul Q e o d p k)
    (hn : rc_count Q e o n) (root : BWnRoot Q e o n r)
    (bound : Within Q e o c r) (cr : am_mul Q e o c r l)
    (nl : IntrinsicSum Q n l N) (jl : Within Q e o j l)
    (ly : am_mul Q e o l N y) (yj : am_mul Q e o y j u)
    (sq : am_mul Q e o n n z) (kz : am_mul Q e o k z v) : Within Q e o u v := by
  obtain ⟨q,rr,qn⟩ := root.2.1
  have hr := root.1
  have hl := count_mul w hc hr cr
  have hd := count_mul w hc hc cc
  have hN := count_add w hn hl nl
  have hy := count_mul w hl hN ly
  have ln := within_trans w (be_mono w hr bound (aq_comm w cr (cd_axis w hr)) rr) qn
  obtain ⟨a,ha,dn⟩ := cd_mul w hd hn
  obtain ⟨b,_,pn⟩ := cd_mul w (rc_succ (count_one w) two) hn
  obtain ⟨s,_,ll⟩ := cd_mul w hl hl
  obtain ⟨t,_,yl⟩ := cd_mul w hy hl
  obtain ⟨g,_,aN⟩ := cd_mul w ha hN
  have sa := be_mono w hd qn (aq_quad w cr cr cc rr ll) dn
  have sN := am_compose w ll ly (aq_comm w yl (cd_axis w hl))
  have tg := be_mono w hN sa (aq_comm w sN (cd_axis w hN)) (aq_comm w aN (cd_axis w hN))
  have gv := be_mono w ha (bds_harmonic_add w (bo_inside w) ln nl ((ri_double w two).mp pn))
    aN (aq_quad w dp sq dn pn kz)
  exact within_trans w (be_mono w hy jl yj yl) (within_trans w tg gv)

#print axioms bwn_flat_slope
#print axioms bwn_flat_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
