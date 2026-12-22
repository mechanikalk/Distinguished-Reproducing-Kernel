import RRTurnCycle
import RHChartArea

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

variable {sign : Bool}

/-- One signed chart has three different actions. The two invariant
    directions carry the square and the first power respectively.
    The determinant acts by the cube on the area of *any* two columns.
    None of these assertions requires division. -/
def RRResponse (Q : X → X → Prop) (e o f : X) (sign : Bool) (d a : X) : Prop :=
  hs_pair Q e o sign e d e e a ∧
  (∀ x y, Aligned Q e x → (ChartBack Q e o sign d e x y ↔
    ∃ i, am_mul Q e o a x i ∧ am_mul Q e o a i y)) ∧
  (∀ x y, ap_value Q e o x e o → (ChartBack Q e o sign d e x y ↔ am_mul Q e o a x y)) ∧
  (∀ c, PlaneDet Q e o f (ChartBack Q e o sign d e) c ↔ hs_cube Q e o a c) ∧
  ∀ x y z p q c b, wa Q e f o x y z → ChartBack Q e o sign d e x p →
    ChartBack Q e o sign d e y q → hs_cube Q e o a c → am_mul Q e o c z b →
    wa Q e f o p q b

theorem rr_back (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e d e e a) (tilt : Tilt Q e o sign d e x i) :
    ChartBack Q e o sign d e x y ↔ am_mul Q e o a i y := by
  constructor
  · rintro ⟨_,_,p,h,r⟩
    exact am_move w r (hs_unique w p base) (tilt_unique w h tilt) am_refl
  exact fun r => ⟨_,_,base,tilt,r⟩

theorem rr_signed_response (w : rw_marked Q e o f M D P)
    (rd : Aligned Q e d) (base : hs_pair Q e o sign e d e e a) :
    RRResponse Q e o f sign d a := by
  refine ⟨base,?_,?_,fun _ => back_det w base,fun _ _ _ _ _ _ _ => back_area w base⟩
  · obtain ⟨v,sv⟩ := signed_total w sign e e
    obtain ⟨t,vt,_⟩ := am_total w (signed_axis w sv) d
    have ee : Tilt Q e o sign d e e a :=
      ⟨v,t,sv,vt,signed_base w base
        (signed_scale w sv (am_one_right w rd) (aq_comm w vt rd))⟩
    intro x y rx
    have hx (i : X) (ax : am_mul Q e o a x i) : Tilt Q e o sign d e x i :=
      tilt_scale w ee (am_one_right w rx) (aq_comm w ax rx)
    constructor
    · intro xy
      obtain ⟨i,ax,_⟩ := am_total w (hs_axis w base) x
      exact ⟨i,ax,(rr_back w base (hx i ax)).mp xy⟩
    rintro ⟨i,ax,ai⟩
    exact (rr_back w base (hx i ax)).mpr ai
  intro x y quiet
  obtain ⟨b,i,xi,sg⟩ := signed_total w sign e x
  have bo := (hs_sign_zero w sg).mpr (ap_unique w xi quiet)
  have bd : am_mul Q e o b d o := am_move w am_zero_left (am_rev bo) am_refl am_refl
  have xt : Tilt Q e o sign d e x x :=
    ⟨b,o,⟨i,xi,sg⟩,bd,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).2⟩
  exact rr_back w base xt

/-- One displacement, with its additive opposite, gives the bases
    1+d and 1-d simultaneously. -/
theorem rr_two_signs (w : rw_marked Q e o f M D P) (rd : Aligned Q e d) :
    ∃ u a b, IntrinsicSum Q d u o ∧ IntrinsicSum Q e d a ∧ IntrinsicSum Q e u b ∧
      RRResponse Q e o f true d a ∧ RRResponse Q e o f false d b := by
  obtain ⟨u,du,_⟩ := (an_group w).inverse d
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ea⟩ := add e d
  obtain ⟨b,eb⟩ := add e u
  exact ⟨u,a,b,du,ea,eb,
    rr_signed_response w rd ((hs_affine w).mpr ⟨d,d,ap_scalar w rd,am_refl,ea⟩),
    rr_signed_response w rd ((hs_affine w).mpr ⟨d,u,ap_scalar w rd,du,eb⟩)⟩

/-- From the defining silence of the perpendicular motion, its first
    column has null axial reading and nonzero second coordinate. -/
theorem rr_perp_columns (w : rw_marked Q e o f M D P) (ee : Q e e)
    (rot : hs_perp_motion Q R) (ej : R e j) :
    ap_value Q e o j e o ∧ ∃ a, wa Q e f o e j a ∧ ¬ SameRow Q a o := by
  have quiet : Same Q e j o := by
    intro t et
    have te := total_aligned_flip (rw_align et)
    exact ⟨fun jt => False.elim (rot.2 e j ej t te (w.1 _ _ jt)),
      fun ot => False.elim (ra_origin w t ot)⟩
  obtain ⟨a,h⟩ := wa_total w e j
  refine ⟨ap_change w (ap_zero w e) quiet,a,h,?_⟩
  intro ao
  have qf := ap_equal w (rsl_nf w) (wa_other w (wa_compat w h am_refl am_refl ao)) (ap_zero w f)
  have z := (am_is_zero w).mpr (av_separate w quiet qf)
  exact z j ((rot.1.edge ej ej).mp ee)

theorem rr_quarter_area (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (xy : wa Q e f o x y a)
    (xz : IntrinsicSum Q x z o) (ab : IntrinsicSum Q a b o) :
    wa Q e f o y z a ∧ wa Q e f o x z o := by
  have nx := (an_left w en).mpr xz
  exact ⟨area_scale_right w (wa_flip w xy ab) nx ((an_left w en).mpr (an_swap w ab)),
    area_scale_right w (wa_self w x) nx (am_zero_right w (ad_axis w nx))⟩

/-- The four columns in order are e,j,-e,-j. The four forward areas
    have the same nonzero value a, the four backward areas have its
    opposite b, and the two opposite pairs have zero area. The sum
    e+j supplies another column with nonzero areas against both e,j. -/
def RRAreaCycle (Q : X → X → Prop) (e o f j n k : X) : Prop :=
  IntrinsicSum Q e n o ∧ IntrinsicSum Q j k o ∧
  Aligned Q e e ∧ ap_value Q e o j e o ∧ Aligned Q e n ∧ ap_value Q e o k e o ∧
  ∃ a b, IntrinsicSum Q a b o ∧ ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧
    wa Q e f o e j a ∧ wa Q e f o j n a ∧ wa Q e f o n k a ∧ wa Q e f o k e a ∧
    wa Q e f o j e b ∧ wa Q e f o n j b ∧ wa Q e f o k n b ∧ wa Q e f o e k b ∧
    wa Q e f o e n o ∧ wa Q e f o n e o ∧ wa Q e f o j k o ∧ wa Q e f o k j o ∧
    (∀ x, wa Q e f o x x o) ∧
    ∃ x, IntrinsicSum Q e j x ∧ wa Q e f o e x a ∧ wa Q e f o x j a ∧
      ¬ SameRow Q x e ∧ ¬ SameRow Q x j ∧ ¬ SameRow Q x n ∧ ¬ SameRow Q x k

theorem rr_area_cycle (w : rw_marked Q e o f M D P) (ee : Q e e)
    (rot : hs_perp_motion Q R) (ej : R e j) (en : IntrinsicSum Q e n o)
    (jk : IntrinsicSum Q j k o) : RRAreaCycle Q e o f j n k := by
  obtain ⟨je,a,h,ao⟩ := rr_perp_columns w ee rot ej
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have bo : ¬ SameRow Q b o := fun z =>
    ao (an_unique w (an_swap w ((ag_rows w am_refl z am_refl).mp ab)) (zero o).1)
  have nk := (an_left w en).mpr jk
  have rn := ad_axis w nk
  obtain ⟨jn,wo⟩ := rr_quarter_area w en h en ab
  obtain ⟨wk,jo⟩ := rr_quarter_area w en jn jk ab
  obtain ⟨ke,no⟩ := rr_quarter_area w en wk (an_swap w en) ab
  have ko := (rr_quarter_area w en ke (an_swap w jk) ab).2
  obtain ⟨x,ex⟩ := (an_group w).reversible.toProbeSum.total e j
  have ax := area_right w (wa_self w e) h ex (zero a).1
  have xj := wa_add w h (wa_self w j) ex (zero a).2
  exact ⟨en,jk,am_unit,je,rn,ap_linear w je nk (am_zero_right w rn),a,b,ab,ao,bo,h,jn,wk,ke,
    wa_flip w h ab,wa_flip w jn ab,wa_flip w wk ab,wa_flip w ke ab,wo,no,jo,ko,wa_self w,
    x,ex,ax,xj,
    fun z => ao (wa_unique w (wa_compat w ax am_refl z am_refl) (wa_self w e)),
    fun z => ao (wa_unique w (wa_compat w xj z am_refl am_refl) (wa_self w j)),
    fun z => ao (wa_unique w (wa_compat w ax am_refl z am_refl) wo),
    fun z => ao (wa_unique w (wa_compat w xj z am_refl am_refl) ko)⟩

/-- Every perpendicular motion satisfies the same cycle law. Its
    inverse is also a perpendicular motion, with different first
    column. Thus the laws determine alternation without fixing an
    orientation by the perpendicularity test alone. -/
def RRCycleLaw (Q : X → X → Prop) (e o f : X) (R : X → X → Prop) : Prop :=
  hs_perp_motion Q (Reverse R) ∧
  (∀ x y z, R x y → R y z → IntrinsicSum Q x z o) ∧
  (∀ x y u v, R x u → R y v → Contact.Match Q u v y x) ∧
  (∀ j k, R e j → Reverse R e k → ¬ SameRow Q k j) ∧
  (∃ j n k l, R e j ∧ R j n ∧ R n k ∧ R k l ∧ SameRow Q l e) ∧
  ∀ j n k l, R e j → R j n → R n k → R k l →
    SameRow Q l e ∧ ¬ SameRow Q e n ∧ ¬ SameRow Q j k ∧ RRAreaCycle Q e o f j n k

theorem rr_cycle_law (s : rax_solution Q e K L) (ee : Q e e)
    (w : rw_marked Q e o f M D P) (rot : hs_perp_motion Q R) :
    RRCycleLaw Q e o f R := by
  have h := contact_directions s ee
  have whole := raw_complete h
  obtain ⟨a,ae⟩ := rot.1.right e
  obtain ⟨j,ej⟩ := rot.1.left e
  have probe := (an_group w).reversible.toProbeSum
  have zero := ra_origin w
  have na : ¬ Origin Q a := fun z => (rot.1.origin ae).mp z e ee
  have eo : Same Q a e o := fun t ax =>
    ⟨fun q => (rot.2 a e ae t (total_aligned_flip (rw_align ax)) (w.1 _ _ q)).elim,
      fun q => (zero t q).elim⟩
  have move : ContactForward Q a (IntrinsicSum Q e) :=
    ⟨probe.total e,fun nk a b sm => probe.compatible nk (fun _ _ => Iff.rfl) sm a b,
      fun {_ _} b => probe.compatible na (fun t at' => (eo t at').symm)
        (fun _ _ => Iff.rfl) (probe.zero zero _).1 b⟩
  obtain ⟨c,ec⟩ := probe.total e a
  have ce := ((contact_corner w.1 ee zero rot ae probe ec).1 e (.inl rfl)).mpr ee
  have both := contact_joint w ee rot ae
  obtain ⟨_,z,T,origin,slide,ze,cover⟩ :=
    early_prepare w.1 ee whole (contact_transport rot.1) ae ej ((rot.1.edge ej ej).mp ee)
      (fun _ _ xu _ yx => rot.2 _ _ xu _ (frame_direction.mp yx)) both move ec ce
  have half (x y t : X) (xy : R x y) (yt : R y t) : IntrinsicSum Q x t o :=
    (ag_rows w am_refl am_refl ((am_is_zero w).mp origin)).mp
      (early_perp_square w.1 ee origin rot ae whole cover both slide ze xy yt)
  obtain ⟨H,i,r,b,p,ei,step,nb,be,ne⟩ :=
    (early_cycle w.1 ee origin rot ae whole cover both slide ze).mp
      (fun _ _ xe q t => (raw_diagonal h q).mp t e xe)
  have er := (ag_rows w am_refl am_refl ((am_is_zero w).mp origin)).mp
    (early_half w.1 ee origin rot ae whole cover both slide ze p ei step nb be ne ei step)
  have distinct (u v : X) (eu : R e u) (uv : R u v) : ¬ SameRow Q e v :=
    fun ev => ne (am_trans ev (an_unique w (half e u v eu uv) er))
  have close (j n k l : X) (ej : R e j) (jn : R j n) (nk : R n k) (kl : R k l) :
      SameRow Q l e :=
    an_unique w (half n k l nk kl) (an_swap w (half e j n ej jn))
  refine ⟨⟨rot.1.flip,?_⟩,half,fun _ _ _ _ => early_pair_turn w.1 ee origin rot ae
    slide ze h.2.2.1,?_,?_,?_⟩
  · intro x u xu y yx yu
    exact hs_perp_line rot (show R u x from xu) (total_aligned_flip yx) (w.1 _ _ yu)
  · intro u v eu ve vu
    obtain ⟨t,ut⟩ := rot.1.left u
    exact distinct u t eu ut ((ir_push_row rot.1 (show R v e from ve) ut).mp vu)
  · obtain ⟨n,jn⟩ := rot.1.left j
    obtain ⟨k,nk⟩ := rot.1.left n
    obtain ⟨l,kl⟩ := rot.1.left k
    exact ⟨j,n,k,l,ej,jn,nk,kl,close j n k l ej jn nk kl⟩
  intro j n k l ej jn nk kl
  exact ⟨close j n k l ej jn nk kl,distinct j n ej jn,
    fun jk => distinct j n ej jn ((ir_push_row rot.1 ej nk).mpr jk),
    rr_area_cycle w ee rot ej (half e j n ej jn) (half j n k jn nk)⟩

/-- The signed responses apply in every recovered frame. A
    perpendicular motion exists and every such motion satisfies the
    cycle law. -/
def RRTurnChart (Q : X → X → Prop) (e : X) : Prop :=
  (∃ o f M D P, rw_marked Q e o f M D P) ∧ (∃ R, hs_perp_motion Q R) ∧
  ∀ o f M D P, rw_marked Q e o f M D P →
    (∀ d, Aligned Q e d → ∃ u a b, IntrinsicSum Q d u o ∧
      IntrinsicSum Q e d a ∧ IntrinsicSum Q e u b ∧
      RRResponse Q e o f true d a ∧ RRResponse Q e o f false d b) ∧
    ∀ R, hs_perp_motion Q R → RRCycleLaw Q e o f R

theorem rr_turn_chart (s : rax_solution Q e K L) (ee : Q e e) : RRTurnChart Q e := by
  obtain ⟨o,f,M,D,P,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨_,_,R,_,_,_,_,_,_,_,rot,_⟩ := rr_turns s ee
  exact ⟨⟨o,f,M,D,P,w⟩,⟨R,rot⟩,fun _ _ _ _ _ w =>
    ⟨fun _ => rr_two_signs w,fun _ => rr_cycle_law s ee w⟩⟩

#print axioms RRResponse
#print axioms rr_back
#print axioms rr_signed_response
#print axioms rr_two_signs
#print axioms rr_perp_columns
#print axioms rr_quarter_area
#print axioms RRAreaCycle
#print axioms rr_area_cycle
#print axioms RRCycleLaw
#print axioms rr_cycle_law
#print axioms RRTurnChart
#print axioms rr_turn_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
