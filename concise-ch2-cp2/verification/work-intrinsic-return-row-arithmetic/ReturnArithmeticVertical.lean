import ReturnArithmeticDist
import ReturnArithmeticSlides
import ReturnArithmeticStar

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

/-- The commutation square at the reference mark gives a second paired
    motion fixing the same image there. Faithfulness extends the square
    to every row. -/
theorem av_root (w : rw_marked Q e o f M D P) (p : sc_pair Q H J)
    (ei : H e i) (eu : D e u) (iv : D i v) (uv : H u v)
    (xy : H x y) (xa : D x a) (yb : D y b) : am_mul Q e o i a b := by
  have d := w.2.2.2.2.1
  obtain ⟨r,ar⟩ := p.1.1 a
  obtain ⟨s,sr⟩ := d.right r
  have q := ir_pair d.flip p
  have ei' : ir_push (fun a b => D b a) H e i := ⟨u,v,eu,iv,uv⟩
  have xs : ir_push (fun a b => D b a) H x s := ⟨a,r,xa,sr,ar⟩
  have ys := (rw_faithful w p q ei ei' am_refl).1 _ _ _ _ xy xs am_refl
  exact am_move w (am_of p ei ar) am_refl am_refl ((ir_push_row d sr yb).mp (am_rev ys))

/-- The transverse turn respects each scalar action. A nonzero action
    factors into two copies of the action in the tested square. -/
theorem av_linear (w : rw_marked Q e o f M D P) (m : am_mul Q e o a x y)
    (xb : D x b) (yc : D y c) : am_mul Q e o a b c := by
  have d := w.2.2.2.2.1
  rcases w.2.2.2.2.2.2.2.2 a (ad_axis w m) with ao|⟨H,J,i,u,v,h,ei,ia,eu,iv,uv,_⟩
  · have zy := (am_is_zero w).mpr ((am_zero w m).mpr (.inl ao))
    exact .inl ⟨ao,(am_is_zero w).mp ((d.origin yc).mp zy)⟩
  have p := am_exact w h
  obtain ⟨q,xq⟩ := p.1.1 x
  obtain ⟨r,qr⟩ := p.1.1 q
  obtain ⟨s,qs⟩ := d.left q
  obtain ⟨t,rt⟩ := d.left r
  have m' : am_mul Q e o a x r := am_of (sc_join p p) ⟨i,ei,ia⟩ ⟨q,xq,qr⟩
  have tc := (ir_push_row d rt yc).mp (am_congr w m' m am_refl am_refl)
  have bs := av_root w p ei eu iv uv xq xb qs
  have st := av_root w p ei eu iv uv qr qs rt
  exact am_move w (am_compose w (am_of p ei ia) bs st) am_refl am_refl tc

theorem av_vertical (w : rw_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    D x y → SameRow Q a y := by
  intro xy
  exact am_congr w (am_one_right w (ad_axis w af))
    (av_linear w af w.2.2.2.2.2.1 xy) am_refl am_refl

theorem av_contact (w : rw_marked Q e o f M D P)
    (af : am_mul Q e o a f x) (bf : am_mul Q e o b f y) : Q x y ↔ Q a b := by
  have d := w.2.2.2.2.1
  obtain ⟨u,xu⟩ := d.left x
  obtain ⟨v,yv⟩ := d.left y
  exact (d.edge xu yv).trans (((av_vertical w af xu v).symm).trans
    (rw_column w.1 (av_vertical w bf yv)).symm)

/-- Every vertical row has a scalar coordinate. The transverse turn
    computes it, independently of the chosen representative. -/
theorem av_axis (w : rw_marked Q e o f M D P) (xy : D x y) :
    Aligned Q f x ↔ am_mul Q e o y f x := by
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  constructor
  · intro ax
    have ay := (ir_aligned d fe xy).mp ax
    obtain ⟨u,m,_⟩ := am_total w ay f
    obtain ⟨v,uv⟩ := d.left u
    have ux := (ir_push_row d uv xy).mpr (am_rev (av_vertical w m uv))
    exact am_move w m am_refl am_refl ux
  intro m
  exact (ir_aligned d fe xy).mpr (ad_axis w m)

theorem av_aligned (w : rw_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    Aligned Q f x := by
  obtain ⟨y,xy⟩ := w.2.2.2.2.1.left x
  exact (av_axis w xy).mpr (am_move w af (av_vertical w af xy) am_refl am_refl)

theorem av_unique (w : rw_marked Q e o f M D P)
    (af : am_mul Q e o a f x) (bf : am_mul Q e o b f y) :
    SameRow Q x y ↔ SameRow Q a b := by
  have d := w.2.2.2.2.1
  obtain ⟨u,xu⟩ := d.left x
  obtain ⟨v,yv⟩ := d.left y
  refine ⟨fun xy => ?_,fun ab => am_congr w af bf ab am_refl⟩
  exact am_trans (av_vertical w af xu)
    (am_trans ((ir_push_row d xu yv).mp xy) (am_rev (av_vertical w bf yv)))

theorem av_read (w : rw_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) : Same Q e z a ∧ Same Q f z x := by
  have g := ag_group w (ra_slides w) (ra_four w)
  have ex := (rsl_reverse_line w x).mpr (av_aligned w af)
  have fa := (rs_line w g.origin a).mpr ra
  have exo : Same Q e x o := fun t rt =>
    ⟨fun h => (ex t rt h).elim,fun h => (g.origin t h).elim⟩
  have fao : Same Q f a o := fun t rt =>
    ⟨fun h => (fa t rt h).elim,fun h => (g.origin t h).elim⟩
  exact ⟨g.reversible.compatible (pmx_live w.1 (ra_step w)) (fun _ _ => Iff.rfl)
    exo s (g.reversible.zero g.origin a).2,
    g.reversible.compatible (af_live w) fao (fun _ _ => Iff.rfl) s
      (g.reversible.zero g.origin x).1⟩

theorem av_test (w : rw_marked Q e o f M D P) (s : Same Q k x y)
    (r : Aligned Q k t) : Q x t ↔ Q y t := by
  obtain ⟨a,ra,row⟩ := r
  exact (rw_column w.1 row).symm.trans ((s a ra).trans (rw_column w.1 row))

theorem av_project (w : rw_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) (rt : Aligned Q e t) :
    Q z t ↔ Q a t :=
  av_test w (av_read w s af ra).1 rt

theorem av_second (w : rw_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) (tf : am_mul Q e o t f y) :
    Q z y ↔ Q b t :=
  (av_test w (av_read w s af ra).2 (av_aligned w tf)).trans (av_contact w af tf)

/-- Every row decomposes as a horizontal scalar plus a vertical scalar
    acting on the transverse mark. -/
theorem av_coordinates (w : rw_marked Q e o f M D P) (z : X) :
    ∃ a b x, Aligned Q e a ∧ Aligned Q e b ∧ am_mul Q e o b f x ∧ IntrinsicSum Q a x z := by
  have g := ag_group w (ra_slides w) (ra_four w)
  obtain ⟨a,fa,ea⟩ := af_foot w z
  have ra := (rs_line w g.origin a).mp (fun t rt h => g.origin t ((fa t rt).mpr h))
  obtain ⟨x,s⟩ := g.reversible.onto a z
  have exo := g.reversible.back (pmx_live w.1 (ra_step w)) s (g.reversible.zero g.origin a).2 ea
  have fx := (rsl_reverse_line w x).mp (fun t rt h => g.origin t ((exo t rt).mp h))
  obtain ⟨b,xb⟩ := w.2.2.2.2.1.left x
  have bf := (av_axis w xb).mp fx
  exact ⟨a,b,x,ra,ad_axis w bf,bf,s⟩

theorem av_separate (w : rw_marked Q e o f M D P) : Generation.Separates Q e f := by
  apply af_separate w (pmx_live w.1 (ra_step w)) (af_live w)
  intro ef
  have ff := (rs_line w (ra_origin w) f).mpr ef
  have fe := w.2.2.2.2.2.1
  have ee := rr_quiet w.2.2.2.2.1 fe fe ff
  exact ra_origin w e (((pmx_contact w.1 (ra_step w) w.2.2.2.1).2 _ _ w.2.2.1).mpr ee)

/-- The two scalar readings classify rows, allowing arbitrary repeated
    names in the original state and in either coordinate. -/
theorem av_same (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x) (ra : Aligned Q e a)
    (r : IntrinsicSum Q c y u) (df : am_mul Q e o d f y) (rc : Aligned Q e c) :
    SameRow Q z u ↔ SameRow Q a c ∧ SameRow Q b d := by
  have g := ag_group w (ra_slides w) (ra_four w)
  constructor
  · intro zu
    have ea := (av_read w s bf ra).1
    have ec := (av_read w r df rc).1
    have fa := (rs_line w g.origin a).mpr ra
    have fc := (rs_line w g.origin c).mpr rc
    have ac := av_separate w
      (show Same Q e a c from fun t rt =>
        (ea t rt).symm.trans ((zu t).trans (ec t rt)))
      (fun t rt => ⟨fun h => (fa t rt h).elim,fun h => (fc t rt h).elim⟩)
    have cy := (ag_rows w ac am_refl am_refl).mpr r
    exact ⟨ac,(av_unique w bf df).mp (g.cancel s cy zu)⟩
  rintro ⟨ac,bd⟩
  exact g.single s ((ag_rows w ac ((av_unique w bf df).mpr bd) am_refl).mpr r)

#print axioms av_root
#print axioms av_linear
#print axioms av_vertical
#print axioms av_contact
#print axioms av_axis
#print axioms av_aligned
#print axioms av_unique
#print axioms av_read
#print axioms av_test
#print axioms av_project
#print axioms av_second
#print axioms av_coordinates
#print axioms av_separate
#print axioms av_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
