import ReturnArithmeticLinear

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
theorem ap_coordinates (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x) (ra : Aligned Q e a) :
    ap_value Q e o z e a ∧ ap_value Q e o z f b := by
  refine ⟨⟨ra,?_⟩,⟨ad_axis w bf,fun m => av_second w s bf ra m⟩⟩
  intro t u te
  have rt := ad_axis w te
  have ut := am_congr w te (am_one_right w rt) am_refl am_refl
  exact (rw_column w.1 ut).trans (av_project w s bf ra rt)

/-- The two coordinates of the second vector supply the two adjoint
    factors. This computation is valid before commutativity is known. -/
theorem ap_formula (w : rw_marked Q e o f M D P)
    (g : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x)
    (h : IntrinsicSum Q c y t) (df : am_mul Q e o d f y)
    (ci : am_star Q e o c i) (dj : am_star Q e o d j)
    (ai : am_mul Q e o a i u) (bj : am_mul Q e o b j v)
    (uv : IntrinsicSum Q u v k) : ap_value Q e o z t k := by
  have co := ap_coordinates w h df (am_star_axis w ci)
  exact ap_add w
    (ap_linear w (ap_swap w co.1 ci) (am_one_right w (ad_axis w ai)) ai)
    (ap_linear w (ap_swap w co.2 dj) bf bj) g uv

theorem ap_total (w : rw_marked Q e o f M D P) (x y : X) :
    ∃ u, ap_value Q e o x y u ∧ ∀ v, ap_value Q e o x y v → SameRow Q v u := by
  obtain ⟨a,b,m,ra,rb,bf,s⟩ := av_coordinates w x
  obtain ⟨c,d,n,rc,rd,df,t⟩ := av_coordinates w y
  obtain ⟨i,_,ci,_⟩ := am_star_total w rc
  obtain ⟨j,_,dj,_⟩ := am_star_total w rd
  obtain ⟨u,ai,_⟩ := am_total w ra i
  obtain ⟨v,bj,_⟩ := am_total w rb j
  obtain ⟨k,h⟩ := (an_group w).reversible.total u v
  have q := ap_formula w s bf t df ci dj ai bj h
  exact ⟨k,q,fun _ z => ap_unique w z q⟩

/-- Reading a diagonal contact in the two orders gives adjoint additivity. -/
theorem ap_star_add (w : rw_marked Q e o f M D P)
    {a b c x y z : X} (ax : am_star Q e o a x) (by' : am_star Q e o b y)
    (ab : IntrinsicSum Q a b c) (xy : IntrinsicSum Q x y z) : am_star Q e o c z := by
  have g := an_group w
  have ra := am_star_axis w ax
  have rb := am_star_axis w by'
  obtain ⟨t,bf,_⟩ := am_total w rb f
  obtain ⟨p,hp⟩ := g.reversible.total a t
  obtain ⟨r,hr⟩ := g.reversible.total e f
  have pr := ap_formula w hp bf hr am_one_left am_star_one am_star_one
    (am_one_right w ra) (am_one_right w rb) ab
  have rp := ap_formula w hr am_one_left hp bf ax by' am_one_left am_one_left xy
  obtain ⟨s,_,cs,_⟩ := am_star_total w pr.1
  exact am_star_move w cs am_refl (ap_unique w (ap_swap w pr cs) rp)

theorem ap_contact (h : ap_value Q e o x y a) : Q x y ↔ Q a e := h.2 am_one_left

theorem ap_scalar (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    ap_value Q e o a e a :=
  (ap_coordinates w (((an_group w).reversible.zero (ra_origin w) a).2) am_zero_left ra).1

#print axioms ap_coordinates
#print axioms ap_formula
#print axioms ap_total
#print axioms ap_star_add
#print axioms ap_contact
#print axioms ap_scalar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
