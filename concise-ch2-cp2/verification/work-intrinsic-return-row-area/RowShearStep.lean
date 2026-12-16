import RowAreaBasis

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

/-- Replace the first vector by itself plus a multiple of the second. -/
def rsh_step (Q : X → X → Prop) (e o x y u : X) :=
  ∃ a b, am_mul Q e o a y b ∧ IntrinsicSum Q x b u

/-- The allowed tests survive shears in either argument and take
    a single truth value on all diagonal pairs. -/
def rsh_test (Q : X → X → Prop) (e o : X) (A : X → X → Prop) :=
  (∀ x y u, rsh_step Q e o x y u → A x y → A u y) ∧
  (∀ x y v, rsh_step Q e o y x v → A x y → A x v) ∧
  ∀ x y, A x x → A y y

theorem rsh_invariant (w : rw_marked Q e o f M D P) (a : X) :
    rsh_test Q e o (fun x y => wa Q e f o x y a) := by
  have r := (an_group w).reversible
  refine ⟨?_,?_,?_⟩
  · rintro x y u ⟨b,c,by',s⟩ h
    exact wa_add w h (wa_scale w (wa_self w y) by' (am_zero_right w (ad_axis w by')))
      s (r.zero (ra_origin w) a).2
  · rintro x y v ⟨b,c,bx,s⟩ h
    exact raq_add_two w h (raq_scale_two w (wa_self w x) bx (am_zero_right w (ad_axis w bx)))
      s (r.zero (ra_origin w) a).2
  · intro x y h
    exact wa_compat w (wa_self w y) am_refl am_refl (wa_unique w (wa_self w x) h)

/-- The negative coefficient reverses the step on the original names. -/
theorem rsh_reverse (w : rw_marked Q e o f M D P)
    (s : rsh_step Q e o x y u) : rsh_step Q e o u y x := by
  obtain ⟨a,b,ay,xb⟩ := s
  have g := an_group w
  obtain ⟨c,ac,_⟩ := g.inverse a
  obtain ⟨d,cy,_⟩ := am_total w (az_diff_axis w (ad_axis w ay) (am_null w) ac) y
  have bd := ad_right w g ac ay cy am_zero_left
  exact ⟨c,d,cy,an_swap w (az_rotate w (an_swap w bd) (an_swap w xb)
    (g.reversible.zero g.origin x).1)⟩

theorem rsh_one (w : rw_marked Q e o f M D P) (t : rsh_test Q e o A)
    (s : rsh_step Q e o x y u) : A x y ↔ A u y :=
  ⟨t.1 x y u s,t.1 u y x (rsh_reverse w s)⟩

theorem rsh_two (w : rw_marked Q e o f M D P) (t : rsh_test Q e o A)
    (s : rsh_step Q e o y x v) : A x y ↔ A x v :=
  ⟨t.2.1 x y v s,t.2.1 x v y (rsh_reverse w s)⟩

/-- Coefficient zero allows any representative of the unchanged row. -/
theorem rsh_alias (w : rw_marked Q e o f M D P) (y : X) (r : SameRow Q x u) :
    rsh_step Q e o x y u :=
  ⟨o,o,am_zero_left,(ag_rows w am_refl am_refl r).mp
    ((an_group w).reversible.zero (ra_origin w) x).2⟩

theorem rsh_from_zero (w : rw_marked Q e o f M D P) (h : SameRow Q x o) (y : X) :
    rsh_step Q e o x y y :=
  ⟨e,y,am_one_left,(ag_rows w h am_refl am_refl).mpr
    ((an_group w).reversible.zero (ra_origin w) y).1⟩

/-- A nonzero reading of the second vector lets a shear assign
    any prescribed value to that reading of the first. -/
theorem rsh_set (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o y k b) (nz : ¬ SameRow Q b o) (x : X) (rc : Aligned Q e c) :
    ∃ u, rsh_step Q e o x y u ∧ ap_value Q e o u k c := by
  obtain ⟨a,xa,_⟩ := ap_total w x k
  obtain ⟨d,rd,da,_⟩ := ah_subtract w rc xa.1
  obtain ⟨j,jb⟩ := ap_divide w p.1 rd nz
  obtain ⟨l,jy,_⟩ := am_total w (ad_axis w jb) y
  obtain ⟨u,xl⟩ := (an_group w).reversible.total x l
  exact ⟨u,⟨j,l,jy,xl⟩,ap_add w xa (ap_linear w p jy jb) xl (an_swap w da)⟩

/-- A zero second coordinate puts the vector on the scalar axis. -/
theorem rsh_flat (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x f o) : Aligned Q e x := by
  obtain ⟨a,xa,_⟩ := ap_total w x e
  obtain ⟨ae,af⟩ := ap_coordinates w ((an_group w).reversible.zero (ra_origin w) a).2
    (am_zero_left (x := f)) xa.1
  exact am_along xa.1 (raq_coords w ae af xa h)

/-- A unit second coordinate writes the second vector as the marked
    direction plus a scalar. -/
theorem rsh_split (w : rw_marked Q e o f M D P) (h : ap_value Q e o y f e) :
    ∃ c, Aligned Q e c ∧ IntrinsicSum Q f c y := by
  obtain ⟨c,yc,_⟩ := ap_total w y e
  obtain ⟨u,cf⟩ := (an_group w).reversible.total c f
  obtain ⟨ue,uf⟩ := ap_coordinates w cf am_one_left yc.1
  exact ⟨c,yc.1,(ag_rows w am_refl am_refl (raq_coords w ue uf yc h)).mp (an_swap w cf)⟩

#print axioms rsh_step
#print axioms rsh_test
#print axioms rsh_invariant
#print axioms rsh_reverse
#print axioms rsh_one
#print axioms rsh_two
#print axioms rsh_alias
#print axioms rsh_from_zero
#print axioms rsh_set
#print axioms rsh_flat
#print axioms rsh_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
