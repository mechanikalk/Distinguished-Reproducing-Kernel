import ReturnArithmeticGroup
import ReturnArithmeticPeriod
import ReturnArithmeticSlides
import ReturnArithmeticFour
import ReturnArithmeticDist
import ReturnArithmeticStar
import ReturnArithmeticCentral


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {n : X}

theorem an_group (w : rw_marked Q e o f M D P) : ag_laws Q o :=
  ag_group w (ra_slides w) (ra_four w)

theorem an_swap (w : rw_marked Q e o f M D P) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q y x z := by
  have g := an_group w
  obtain ⟨u,h⟩ := g.reversible.total y x
  exact (ag_rows w am_refl am_refl (g.comm s h)).mpr h

theorem an_unique (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q x y o) (t : IntrinsicSum Q x z o) : SameRow Q y z :=
  (an_group w).cancel s t am_refl

theorem an_axis (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    Aligned Q e n ∧ ¬ SameRow Q n o := by
  have g := an_group w
  have nf := af_live w
  have same : Same Q f e o := fun t rt =>
    ⟨fun h => (rs_back w g.origin t rt h).elim,fun h => (g.origin t h).elim⟩
  have on := g.reversible.back nf (g.reversible.zero g.origin e).2 en same
  exact ⟨(rs_line w g.origin _).mp (fun t rt h => g.origin t ((on t rt).mpr h)),
    fun r => am_one_live w (g.single (g.reversible.zero ((am_is_zero w).mpr r) e).2 en)⟩

/-- Multiplying by the additive inverse of the unit is intrinsic negation
    on the entire plane, including the empty row. -/
theorem an_left (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    am_mul Q e o n x y ↔ IntrinsicSum Q x y o := by
  have fwd {b : X} (m : am_mul Q e o n x b) :=
    ad_right w (an_group w) en am_one_left m am_zero_left
  refine ⟨fwd,?_⟩
  intro xy
  obtain ⟨u,p,_⟩ := am_total w (an_axis w en).1 x
  exact am_move w p am_refl am_refl (an_unique w (fwd p) xy)

theorem an_right (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ax : Aligned Q e x) : am_mul Q e o x n y ↔ IntrinsicSum Q x y o := by
  have fwd {b : X} (m : am_mul Q e o x n b) :=
    ag_distrib w en (am_one_right w ax) m (am_zero_right w ax)
  refine ⟨fwd,?_⟩
  intro xy
  obtain ⟨u,p,_⟩ := am_total w ax n
  exact am_move w p am_refl am_refl (an_unique w (fwd p) xy)

/-- A motion interchanging the mark with a different row fixes the sum
    of those two rows. Freeness forces that sum to be zero. -/
theorem an_order_two (w : rw_marked Q e o f M D P) (m : am_mul Q e o a a e) :
    SameRow Q e a ∨ IntrinsicSum Q e a o := by
  have g := an_group w
  obtain ⟨_,_,p,ea,ae⟩ := m.resolve_left (fun h => am_one_live w h.2)
  have h := am_exact w p
  obtain ⟨s,sum⟩ := g.reversible.total e a
  rcases ag_classify w s with zero|⟨k,sk⟩
  · exact .inr ((ag_rows w am_refl am_refl ((am_is_zero w).mp zero)).mp sum)
  obtain ⟨v,sv⟩ := h.1.1 s
  exact .inl (rt_free w h ea sv (fun r => g.origin k ((r k).mp sk))
    (g.comm sum (ag_linear w h ea ae sv sum)))

theorem an_contact (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    Q e e ∨ Q n e := by
  obtain ⟨k,ko⟩ := w.2.1.2.1 o
  obtain ⟨_,ke,_⟩ := rt_incoming w (ra_origin w) ko
  obtain ⟨H,J,i,j,h,ei,ik,kj,je,both,_⟩ := rt_cycle w ko
  rcases an_order_two w (am_of both ⟨i,ei,ik⟩ ⟨j,kj,je⟩) with r|t
  · exact .inl ((r e).mpr ke)
  exact .inr ((an_unique w en t e).mpr ke)

theorem an_nonisotropic (w : rw_marked Q e o f M D P) (xt : Q x t)
    (quiet : sx_quiet Q x x) : False := by
  have zero := ra_origin w
  obtain ⟨a,V,d,xa,ea⟩ := rs_turns w zero x
  have aa := rr_quiet d xa xa quiet
  have na : ¬ Origin Q a := fun h => (d.origin xa).mpr h t xt
  obtain ⟨H,J,p,m⟩ := rs_active w zero ea na
  have ae := oc_quiet w.1 (rb_shift_back p) m aa
  have ee := af_back w (pmx_live w.1 (ra_step w)) (oc_quiet w.1 (rb_shift_back p) m (af_back w (pmx_live w.1 (ra_step w)) ae))
  exact zero e (((pmx_contact w.1 (ra_step w) w.2.2.2.1).2 _ _ w.2.2.1).mpr ee)

theorem an_forbidden (w : rw_marked Q e o f M D P)
    (sum : IntrinsicSum Q a b x) (neg : IntrinsicSum Q a c o)
    (xc : Q x c) (xb : Q x b) : False := by
  have g := an_group w
  have same := rb_shift_meet w.1 (w.1 _ _ xb) (w.1 _ _ xc)
  have xo := g.reversible.compatible (fun h => h c xc) ident same sum neg
  exact an_nonisotropic w xc (fun t rt xt => g.origin t ((xo t rt).mp xt))

theorem an_pythagoras (w : rw_marked Q e o f M D P) (ax : Aligned Q e a)
    (s : IntrinsicSum Q a f x) : Same Q e x a ∧ Same Q f x f := by
  have g := an_group w
  have r := g.reversible
  have z := g.origin
  have l : Same Q e f o := fun t rt =>
    ⟨fun h => (w.2.2.2.1 t rt h).elim,fun h => (z t h).elim⟩
  have u : Same Q f a o := fun t rt =>
    ⟨fun h => ((rs_line w z _).mpr ax t rt h).elim,fun h => (z t h).elim⟩
  exact ⟨r.compatible (pmx_live w.1 (ra_step w)) ident l s (r.zero z a).2,
    r.compatible (af_live w) u ident s (r.zero z f).1⟩

theorem an_not_two (w : rw_marked Q e o f M D P) : ¬ IntrinsicSum Q e e o := by
  intro ee
  have loop := (an_contact w ee).elim id id
  have ff := (w.2.2.2.2.1.edge w.2.2.2.2.2.1 w.2.2.2.2.2.1).mpr loop
  obtain ⟨x,s⟩ := (an_group w).reversible.total e f
  have h := an_pythagoras w am_unit s
  exact an_forbidden w s ee ((h.1 e (.inl rfl)).mpr loop) ((h.2 f (.inl rfl)).mpr ff)

theorem an_distinct (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    ¬ SameRow Q e n :=
  fun r => an_not_two w ((ag_rows w am_refl r am_refl).mpr en)

theorem an_self (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    am_star Q e o n n := by
  have nn := (an_left w en).mpr (an_swap w en)
  obtain ⟨a,ra,s,_⟩ := am_star_total w (an_axis w en).1
  obtain ⟨t,aa,_⟩ := am_total w ra a
  have te := am_star_congr w (am_anti w s s nn aa) am_star_one am_refl
  have ea := an_order_two w (am_move w aa am_refl am_refl te)
  have no : ¬ SameRow Q e a := fun r =>
    an_distinct w en (am_star_congr w am_star_one (am_star_rev w s) r)
  exact am_star_move w s am_refl (an_unique w (ea.resolve_left no) en)

theorem an_map (w : rw_marked Q e o f M D P) : po_map Q o := by
  have g := an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  have line : LineMotion Q (po_neg Q o) := by
    refine ⟨fun x => (g.inverse x).imp fun _ h => h.1,
      fun x => (g.inverse x).imp fun _ h => h.2,?_⟩
    intro x y xy
    obtain ⟨_,_,p,_,h⟩ := ((an_left w en).mpr xy).resolve_left
      (fun c => (an_axis w en).2 c.1)
    exact p.1.2.2 h
  refine ⟨⟨line,line,?_⟩,fun xy => an_swap w xy⟩
  intro x y a b xa yb
  exact (am_adjoint w (an_self w en) ((an_left w en).mpr xa)
    ((an_left w en).mpr (an_swap w yb))).symm

theorem an_fixed (w : rw_marked Q e o f M D P) (xy : IntrinsicSum Q x y o) :
    SameRow Q x y ↔ SameRow Q x o := by
  have p := (an_map w).1
  obtain ⟨n,en⟩ := p.1.1 e
  constructor
  · intro row
    rcases ag_classify w x with h|⟨k,h⟩
    · exact (am_is_zero w).mp h
    exact (an_distinct w en (rt_free w p en xy
      (fun s => ra_origin w k ((s k).mp h)) row)).elim
  exact fun r => am_trans r (am_rev ((am_fixed_zero w p xy).mp r))

/-- The negative is intrinsic under all bridges, even if the chosen
    representative of zero moves to another name. -/
theorem an_center (w : rw_marked Q e o f M D P) : mg_center Q (po_neg Q o) := by
  have p := (an_map w).1
  refine ⟨p.1.1,fun xu yv => (p.2.2 xu yv).mp,?_⟩
  intro T d x u v a b xu xv ua vb
  obtain ⟨c,oc⟩ := d.left o
  have co := (am_is_zero w).mp ((d.origin oc).mp (ra_origin w))
  exact an_unique w ((ag_rows w am_refl am_refl co).mp
    ((ir_carry_sum d xv ua oc).mp xu)) vb

theorem an_opposite (w : rw_marked Q e o f M D P)
    (xy : IntrinsicSum Q x y o) : mg_opposite Q x y := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  exact ⟨_,an_center w,⟨e,n,en,an_distinct w en⟩,xy⟩

theorem an_bridge (w : rw_marked Q e o f M D P) (d : Bridge Q Q G)
    (xy : IntrinsicSum Q x y o) (xa : G x a) (yb : G y b) : IntrinsicSum Q a b o := by
  obtain ⟨c,oc⟩ := d.left o
  have co := (am_is_zero w).mp ((d.origin oc).mp (ra_origin w))
  exact (ag_rows w am_refl am_refl co).mp ((ir_carry_sum d xa yb oc).mp xy)

theorem an_square_inverse (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (ij : IntrinsicSum Q i j o) : am_mul Q e o i j e := by
  have ax := ad_axis w ii
  have m := (an_right w en ax).mpr ij
  obtain ⟨t,it,_⟩ := am_total w ax j
  have row := am_congr w (am_compose w ii m it)
    ((an_left w en).mpr (an_swap w en)) am_refl am_refl
  exact am_move w it am_refl am_refl row

/-- A self-adjoint square root of negative one would give a nonzero
    vector with empty self-projection. Each sign of incidence gives
    this contradiction using the same perpendicular frame. -/
theorem an_no_real_root (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ii : am_mul Q e o i i n) : ¬ am_star Q e o i i := by
  intro self
  have g := an_group w
  have ax := ad_axis w ii
  have ie := am_one_right w ax
  obtain ⟨x,s⟩ := g.reversible.total i f
  have read := an_pythagoras w ax s
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  rcases an_contact w en with loop|hit
  · obtain ⟨j,ij,_⟩ := g.inverse i
    have je := an_square_inverse w en ii ij
    have qij := (am_adjoint w self ie je).mpr loop
    have ej := am_closed w ((an_left w en).mpr ij) ax
    have xj := ((af_change w (pmx_live w.1 (ra_step w)) (fun h => h i (w.1 _ _ qij))
      ej x i).mpr read.1 j (.inl rfl)).mpr qij
    exact an_forbidden w s ij xj ((read.2 f (.inl rfl)).mpr ((d.edge fe fe).mpr loop))
  have qii := (am_adjoint w self ii ie).mp hit
  obtain ⟨b,bn⟩ := d.right n
  have fb := an_bridge w d.flip en fe bn
  have qfb := (d.edge fe bn).mpr (w.1 _ _ hit)
  have al := (an_map w).1.1.aligned fb
  have xb := ((af_change w (af_live w) (fun h => h f (w.1 _ _ qfb)) al x f).mpr read.2 b
    (.inl rfl)).mpr qfb
  have xi := ((af_change w (pmx_live w.1 (ra_step w)) (fun h => h i qii) ax x i).mpr
    read.1 i (.inl rfl)).mpr qii
  exact an_forbidden w (an_swap w s) fb xb xi

theorem an_sum_axis (w : rw_marked Q e o f M D P) (ai : Aligned Q e i) (aj : Aligned Q e j)
    (s : IntrinsicSum Q i j a) : Aligned Q e a := by
  have g := an_group w
  have low {b} (ab : Aligned Q e b) : Same Q f b o := fun t rt =>
    ⟨fun h => ((rs_line w g.origin _).mpr ab t rt h).elim,fun h => (g.origin t h).elim⟩
  have ao := g.reversible.compatible (af_live w) (low ai) (low aj) s (g.reversible.zero g.origin o).1
  exact (rs_line w g.origin _).mp (fun t rt h => g.origin t ((ao t rt).mp h))

theorem an_skew (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ii : am_mul Q e o i i n) (s : am_star Q e o i j) : IntrinsicSum Q i j o := by
  have ai := ad_axis w ii
  have aj := am_star_axis w (am_star_rev w s)
  obtain ⟨t,jt,_⟩ := am_total w aj j
  have row := am_star_congr w (am_anti w s s ii jt) (an_self w en) am_refl
  have jj := am_move w jt am_refl am_refl row
  obtain ⟨u,ij,_⟩ := am_total w ai j
  obtain ⟨v,ji,_⟩ := am_total w aj i
  have ni := fun (f : SameRow Q i o) => (an_axis w en).2 ((am_zero w ii).mpr (.inl f))
  obtain ⟨H,J,p,ei,je⟩ := s.resolve_left (fun h => ni h.1)
  have uv := az_normal_mul w (am_exact w p) ei je ij ji
  have g := an_group w
  obtain ⟨a,add⟩ := g.reversible.total i j
  have ax := an_sum_axis w ai aj add
  rcases ag_classify w a with za|⟨k,ak⟩
  · exact (ag_rows w am_refl am_refl ((am_is_zero w).mp za)).mp add
  obtain ⟨b,ab,_⟩ := am_total w ax i
  obtain ⟨c,ac,_⟩ := am_total w ax j
  have bsum := ad_right w g add ii ji ab
  have csum := ad_right w g add ij jj ac
  have bc := g.comm bsum ((ag_rows w uv am_refl am_refl).mp csum)
  have same := (am_cancel w (fun r => g.origin k ((r k).mp ak)) ab ac).mpr bc
  exact (an_no_real_root w en ii (am_star_move w s am_refl (am_rev same))).elim

/-- The adjoint and inverse of every square root of negative one agree.
    Its action on all rows therefore preserves contacts simultaneously. -/
theorem an_simultaneous (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (s : am_star Q e o i j) :
    sc_pair Q (am_mul Q e o i) (am_mul Q e o i) := by
  have ai := ad_axis w ii
  have aj := am_star_axis w (am_star_rev w s)
  have nz : ¬ SameRow Q i o :=
    fun r => (an_axis w en).2 ((am_zero w ii).mpr (.inl r))
  have ji := am_reverse w (an_square_inverse w en ii (an_skew w en ii s))
  have line : LineMotion Q (am_mul Q e o i) := by
    refine ⟨?_,?_,?_⟩
    · intro x
      obtain ⟨y,xy,_⟩ := am_total w ai x
      exact ⟨y,xy⟩
    · intro y
      obtain ⟨_,_,p,ei⟩ := (ra_axis w ai).resolve_left nz
      obtain ⟨x,xy⟩ := p.1.2.1 y
      exact ⟨x,am_of p ei xy⟩
    intro x y xy
    obtain ⟨_,_,p,_,u⟩ := xy.resolve_left (fun z => nz z.1)
    exact p.1.2.2 u
  refine ⟨line,line,?_⟩
  intro x y u v xu yv
  obtain ⟨t,vt,_⟩ := am_total w aj v
  have ty := am_congr w (am_compose w ji yv vt) am_one_left am_refl am_refl
  exact (am_adjoint w s xu (am_move w vt am_refl am_refl ty)).symm

theorem an_twice (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (xy : am_mul Q e o i x y) (yz : am_mul Q e o i y z) : IntrinsicSum Q x z o :=
  (an_left w en).mp (am_compose w ii xy yz)

theorem an_exact (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (xy : am_mul Q e o i x y) (yu : am_mul Q e o i y u)
    (uv : am_mul Q e o i u v) (vz : am_mul Q e o i v z) :
    SameRow Q x z ∧ (¬ SameRow Q x o →
      ¬ SameRow Q x y ∧ ¬ SameRow Q x u ∧ ¬ SameRow Q x v) := by
  have xu := an_twice w en ii xy yu
  have uz := an_twice w en ii uv vz
  have xz := an_unique w (an_swap w xu) uz
  refine ⟨xz,?_⟩
  intro nx
  have no : ¬ SameRow Q x u := fun r => nx ((an_fixed w xu).mp r)
  have first : ¬ SameRow Q x y :=
    fun r => no (am_trans r (am_congr w xy yu am_refl r))
  exact ⟨first,no,fun r => first (am_trans xz (am_rev (am_congr w xy vz am_refl r)))⟩

/-- The quarter turn obtained from the repeated path acts simultaneously
    on the whole table and has exact order four on every live row. -/
theorem an_quarter (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    ∃ i j,
      let H := am_mul Q e o i
      sc_pair Q H H ∧ H e i ∧ H i n ∧ H n j ∧ H j e ∧
      ¬ SameRow Q e n ∧ ¬ SameRow Q i j ∧
      am_star Q e o i j ∧ IntrinsicSum Q i j o ∧ mg_opposite Q i j ∧
      ls_inverse Q e i j ∧ am_mul Q e o j i e ∧
      (∀ x y u, H x y → H y u → IntrinsicSum Q x u o) ∧
      ∀ x y u v z, H x y → H y u → H u v → H v z →
        SameRow Q x z ∧ (¬ SameRow Q x o →
          ¬ SameRow Q x y ∧ ¬ SameRow Q x u ∧ ¬ SameRow Q x v) := by
  obtain ⟨ax,nz⟩ := an_axis w en
  obtain ⟨H,J,i,_,_,m,ei,hin,_⟩ := (w.2.2.2.2.2.2.2.2 n ax).resolve_left nz
  have p := am_exact w m
  have ii := am_of (o := o) p ei hin
  obtain ⟨j,je⟩ := p.2.1.2.1 e
  have s : am_star Q e o i j := .inr ⟨H,J,m,ei,je⟩
  have ij := an_skew w en ii s
  have mje := an_square_inverse w en ii ij
  exact ⟨i,j,an_simultaneous w en ii s,am_of p ei ei,ii,
    (an_right w en (p.1.aligned ei)).mpr ij,mje,an_distinct w en,
    fun r => rw_excluded w p ei ((an_fixed w ij).mp r),s,ij,an_opposite w ij,
    (am_inverse_iff w).mpr mje,am_reverse w mje,
    fun _ _ _ => an_twice w en ii,fun _ _ _ _ _ => an_exact w en ii⟩

/-- The column reversal and the original incidence have opposite
    readings at the mark, the same sum and exactly the same symmetries. -/
theorem an_flip (w : rw_marked Q e o f M D P) :
    (po_flip Q o e e ↔ ¬ Q e e) ∧
    Equivalent (po_flip (po_flip Q o) o) Q ∧
    (∀ x y z, IntrinsicSum (po_flip Q o) x y z ↔ IntrinsicSum Q x y z) ∧
    ∀ G, Bridge (po_flip Q o) (po_flip Q o) G ↔ Bridge Q Q G := by
  have p := an_map w
  have read {x y z : X} (yz : po_neg Q o y z) : po_flip Q o x y ↔ Q x z :=
    rb_hit w.1 p.1 yz x
  have sum (x y z : X) : IntrinsicSum (po_flip Q o) x y z ↔ IntrinsicSum Q x y z :=
    mi_sum w.1 p.1
  refine ⟨?_,?_,sum,?_⟩
  · obtain ⟨n,en⟩ := p.1.1.1 e
    apply (read en).trans
    exact ⟨fun hit loop => an_distinct w en (rw_touch w.2.2.2.2.2.2.2 am_unit
      (an_axis w en).1 loop (w.1 _ _ hit)),fun off => w.1 _ _ ((an_contact w en).resolve_left off)⟩
  · intro x y
    constructor
    · rintro ⟨z,yz,xz⟩
      exact (read (p.2 ((sum y z o).mp yz))).mp xz
    intro xy
    obtain ⟨z,yz⟩ := p.1.1.1 y
    exact ⟨z,(sum y z o).mpr yz,(read (p.2 yz)).mpr xy⟩
  intro G
  constructor
  · intro d
    obtain ⟨a,oa⟩ := d.left o
    have za : Origin Q a := (mi_origin p.1).mp ((d.origin oa).mp ((mi_origin p.1).mpr (ra_origin w)))
    refine ⟨d.left,d.right,?_⟩
    intro x y u v xu yv
    obtain ⟨z,yz⟩ := p.1.1.1 y
    obtain ⟨t,zt⟩ := d.left z
    have vt := (sum v t a).mp ((ir_carry_sum d yv zt oa).mp ((sum _ _ _).mpr yz))
    have neg := (ag_rows w am_refl am_refl ((am_is_zero w).mp za)).mp vt
    exact (read (p.2 yz)).symm.trans ((d.edge xu zt).trans (read (p.2 neg)))
  intro d
  refine ⟨d.left,d.right,?_⟩
  intro x y u v xu yv
  obtain ⟨z,yz⟩ := p.1.1.1 y
  obtain ⟨t,zt⟩ := d.left z
  exact (read yz).trans ((d.edge xu zt).trans (read (an_bridge w d yz yv zt)).symm)

/-- An actual simultaneous quarter turn and a central reversal are
    forced by the row condition in both polarities. -/
theorem an_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o n i j H, Origin Q o ∧ ¬ IntrinsicSum Q e e o ∧
      IntrinsicSum Q e n o ∧ ¬ SameRow Q e n ∧ am_star Q e o e e ∧ am_star Q e o n n ∧
      mg_center Q (po_neg Q o) ∧
      (∀ x y, am_mul Q e o n x y ↔ IntrinsicSum Q x y o) ∧
      (∀ a b, Aligned Q e a → (am_mul Q e o a n b ↔ IntrinsicSum Q a b o)) ∧
      (po_flip Q o e e ↔ ¬ Q e e) ∧ Equivalent (po_flip (po_flip Q o) o) Q ∧
      (∀ G, Bridge (po_flip Q o) (po_flip Q o) G ↔ Bridge Q Q G) ∧
      sc_pair Q H H ∧ H e i ∧ H i n ∧ H n j ∧ H j e ∧
      ¬ SameRow Q i j ∧ am_star Q e o i j ∧ IntrinsicSum Q i j o ∧
      am_mul Q e o i i n ∧ am_mul Q e o i j e ∧ am_mul Q e o j i e ∧
      (∀ x y u, H x y → H y u → IntrinsicSum Q x u o) ∧
      ∀ x y u v z, H x y → H y u → H u v → H v z →
        SameRow Q x z ∧ (¬ SameRow Q x o →
          ¬ SameRow Q x y ∧ ¬ SameRow Q x u ∧ ¬ SameRow Q x v) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,p,ei,ii,nj,je,ne,ij,s,neg,_,_,ji,t,r⟩ := an_quarter w en
  obtain ⟨sign,twice,_,sym⟩ := an_flip w
  exact ⟨e,o,n,i,j,am_mul Q e o i,ra_origin w,an_not_two w,en,ne,am_star_one,
    an_self w en,an_center w,fun _ _ => an_left w en,fun _ _ => an_right w en,
    sign,twice,sym,p,ei,ii,nj,je,ij,s,neg,ii,je,ji,t,r⟩

#print axioms an_group
#print axioms an_swap
#print axioms an_unique
#print axioms an_axis
#print axioms an_left
#print axioms an_right
#print axioms an_order_two
#print axioms an_contact
#print axioms an_nonisotropic
#print axioms an_forbidden
#print axioms an_pythagoras
#print axioms an_not_two
#print axioms an_distinct
#print axioms an_self
#print axioms an_map
#print axioms an_fixed
#print axioms an_center
#print axioms an_opposite
#print axioms an_bridge
#print axioms an_square_inverse
#print axioms an_no_real_root
#print axioms an_sum_axis
#print axioms an_skew
#print axioms an_simultaneous
#print axioms an_twice
#print axioms an_exact
#print axioms an_quarter
#print axioms an_flip
#print axioms an_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
