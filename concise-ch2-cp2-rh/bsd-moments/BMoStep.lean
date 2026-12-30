import BMoStepRise

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k l d a r R s x t b h c u v y z i j m : X}

/-- Add one hit at index a to a sum s of r previous hits. If the
    new charge is at most b, the next power is at most (r+1) k^k b. -/
theorem bmo_step (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k)
    (hd : rc_count Q e o d) (da : IntrinsicSum Q d e a)
    (hr : rc_count Q e o r) (rd : Within Q e o r d) (rr : IntrinsicSum Q r e R)
    (hs : rc_count Q e o s) (hx : rc_count Q e o x) (sx : IntrinsicSum Q s x t)
    (hb : rc_count Q e o b) (kh : rpow_at Q e o k k h) (hb' : am_mul Q e o h b c)
    (su : rpow_at Q e o s k u) (rc : am_mul Q e o r c v) (old : Within Q e o u v)
    (ay : rpow_at Q e o a l y) (xz : rpow_at Q e o x k z)
    (yz : am_mul Q e o y z i) (cost : Within Q e o i b)
    (tj : rpow_at Q e o t k j) (Rc : am_mul Q e o R c m) : Within Q e o j m := by
  have grp := an_group w
  have hk := rc_succ hl lk
  have ha := rc_succ hd da
  have ht := count_add w hs hx sx
  have hh := bmo_count w hk kh
  have hc := count_mul w hh hb hb'
  obtain ⟨p,hp,kx⟩ := cd_mul w hk hx
  obtain ⟨q,hq,ap⟩ := cd_mul w ha hp
  obtain ⟨n,tn,hn⟩ := bmo_pow w ht hl
  obtain ⟨f',hf',xn⟩ := cd_mul w hx hn
  obtain ⟨l',hl',kf⟩ := cd_mul w hk hf'
  obtain ⟨g,ug,gl⟩ := bmo_step_rise w hl lk hs hx sx su tj tn xn kf
  have pn := am_compose w kx xn kf
  have vm := ad_right w grp rr rc am_one_left Rc
  rcases bmo_step_cut w hk (roc_live w hl lk) ha (roc_live w hd da) hr rd
    hs hx sx su rc old kx ap with tq|⟨nd,qt⟩
  · -- The increase is bounded by (k x) (a k x)^l = k^k a^l x^k.
    obtain ⟨L,pL,_⟩ := bmo_pow w hp hl
    obtain ⟨K,pK,hK⟩ := bmo_pow w hp hk
    obtain ⟨A,qA,_⟩ := bmo_pow w hq hl
    obtain ⟨Y,_,yK⟩ := cd_mul w (bmo_count w ha ay) hK
    have yL := (rpow_product w ap ay pL).mp qA
    have hz := (rpow_product w kx kh xz).mp pK
    have pA := packet_commute w yL ((rpow_step w pL lk).mp pK) yK
    have hi := packet_commute w yz hz yK
    have lY := be_mono w hp (bmo_mono w ht hq tq tn qA) pn pA
    have gc := within_trans w gl (within_trans w lY (be_mono w hh cost hi hb'))
    exact bds_harmonic_add w old gc ug vm
  -- Now a times the increase is at most t^k. Cancelling that increase
  -- from the comparison of the two sums gives d t^k ≤ a s^k.
  have hj := bmo_count w ht tj
  obtain ⟨G,ag,_⟩ := am_total w (cd_axis w ha) g
  obtain ⟨E,_,al⟩ := cd_mul w ha hl'
  have qn := am_compose w ap pn al
  have Gj := within_trans w (be_mono w ha gl ag al) (be_mono w hn qt
    (aq_comm w qn (cd_axis w hn)) (aq_comm w ((rpow_step w tn lk).mp tj) (cd_axis w hn)))
  obtain ⟨U,_,au⟩ := cd_mul w ha (bmo_count w hs su)
  obtain ⟨J,_,aj⟩ := cd_mul w ha hj
  obtain ⟨L,_,dj⟩ := cd_mul w hd hj
  obtain ⟨Z,LG⟩ := grp.reversible.toProbeSum.total L G
  have LU := be_skip w LG (ag_distrib w ug au ag aj)
    (bds_harmonic_add w (bo_inside w) Gj LG (ad_right w grp da dj am_one_left aj))
  -- The old hit count satisfies r ≤ d, hence a r c ≤ d (r + 1) c.
  have hv := count_mul w hr hc rc
  have hm := count_mul w (rc_succ hr rr) hc Rc
  obtain ⟨V,_,av⟩ := cd_mul w ha hv
  obtain ⟨W,_,dv⟩ := cd_mul w hd hv
  obtain ⟨C,_,dc⟩ := cd_mul w hd hc
  obtain ⟨N,_,dm⟩ := cd_mul w hd hm
  have vC := be_mono w hc rd (aq_comm w rc (cd_axis w hc)) (aq_comm w dc (cd_axis w hc))
  have VN := bds_harmonic_add w (bo_inside w) vC (ad_right w grp da dv am_one_left av)
    (ag_distrib w vm dv dc dm)
  exact be_order w hd nd hj hm dj dm
    (within_trans w LU (within_trans w (be_mono w ha old au av) VN))

#print axioms bmo_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
