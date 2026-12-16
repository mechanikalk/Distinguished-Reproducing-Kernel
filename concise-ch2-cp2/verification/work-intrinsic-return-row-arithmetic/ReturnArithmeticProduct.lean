import ReturnArithmeticAction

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
theorem am_null (w : rw_marked Q e o f M D P) : Aligned Q e o :=
  rw_align (zero_axis (ra_origin w))

theorem am_is_zero (w : rw_marked Q e o f M D P) : Origin Q x ↔ SameRow Q x o :=
  ⟨fun h t => ⟨fun f => (h t f).elim,fun f => (ra_origin w t f).elim⟩,
   fun r t f => ra_origin w t ((r t).mp f)⟩

theorem am_fixed_zero (w : rw_marked Q e o f M D P)
    (p : sc_pair Q H J) (xy : H x y) : SameRow Q x o ↔ SameRow Q y o :=
  (am_is_zero w).symm.trans ((sc_origin p xy).trans (am_is_zero w))

theorem am_closed (w : rw_marked Q e o f M D P) (m : am_mul Q e o a x y)
    (r : Aligned Q e x) : Aligned Q e y := by
  rcases m with ⟨_,yo⟩|⟨_,_,p,_,xy⟩
  · exact am_along (am_null w) (am_rev yo)
  exact (p.1.2.2 xy e).mp r

theorem am_zero (w : rw_marked Q e o f M D P) (m : am_mul Q e o a x y) :
    SameRow Q y o ↔ SameRow Q a o ∨ SameRow Q x o := by
  rcases m with ⟨ao,yo⟩|⟨H,J,p,ea,xy⟩
  · exact ⟨fun _ => .inl ao,fun _ => yo⟩
  have h := am_exact w p
  have z := am_fixed_zero w h xy
  exact ⟨fun k => .inr (z.mpr k),fun k => z.mp (k.resolve_left (rw_excluded w h ea))⟩

theorem am_zero_right (w : rw_marked Q e o f M D P) (ax : Aligned Q e a) :
    am_mul Q e o a o o := by
  obtain ⟨u,m,_⟩ := am_total w ax o
  exact am_move w m am_refl am_refl ((am_zero w m).mpr (.inr am_refl))

theorem am_compose (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y) (ay : am_mul Q e o a y z) :
    am_mul Q e o c x z := by
  rcases ay with ⟨ao,zo⟩|⟨H,J,p,ea,yz⟩
  · exact .inl ⟨(am_zero w ab).mpr (.inl ao),zo⟩
  have h := am_exact w p
  rcases bx with ⟨bo,yo⟩|⟨A,B,q,eb,xy⟩
  · exact .inl ⟨(am_zero w ab).mpr (.inr bo),(am_fixed_zero w h yz).mp yo⟩
  obtain ⟨t,bt⟩ := h.1.1 b
  have tc := am_congr w (am_of h ea bt) ab am_refl am_refl
  have comp : am_mul Q e o t x z :=
    am_of (sc_join (am_exact w q) h) ⟨b,eb,bt⟩ ⟨y,xy,yz⟩
  exact am_move w comp tc am_refl am_refl

theorem am_assoc (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y)
    (cx : am_mul Q e o c x u) (ay : am_mul Q e o a y v) : SameRow Q u v :=
  am_congr w cx (am_compose w ab bx ay) am_refl am_refl

theorem am_cancel (w : rw_marked Q e o f M D P) (na : ¬ SameRow Q a o)
    (m : am_mul Q e o a x u) (n : am_mul Q e o a y v) :
    SameRow Q x y ↔ SameRow Q u v := by
  obtain ⟨_,_,p,ea,xu⟩ := m.resolve_left (fun h => na h.1)
  obtain ⟨_,_,q,eb,yv⟩ := n.resolve_left (fun h => na h.1)
  exact (am_both w (am_exact w p) (am_exact w q) ea eb am_refl).1 _ _ _ _ xu yv

theorem am_reverse (w : rw_marked Q e o f M D P) (m : am_mul Q e o a b e) :
    am_mul Q e o b a e := by
  obtain ⟨H,J,p,ea,be⟩ := m.resolve_left (fun h => am_one_live w h.2)
  exact am_of (rb_shift_back (am_exact w p)) be ea

theorem am_inverse_iff (w : rw_marked Q e o f M D P) :
    ls_inverse Q e a b ↔ am_mul Q e o a b e :=
  ⟨Or.inr,fun h => h.resolve_left (fun z => am_one_live w z.2)⟩

theorem am_inverse (w : rw_marked Q e o f M D P)
    (ax : Aligned Q e a) (na : ¬ SameRow Q a o) :
    ∃ b, Aligned Q e b ∧ ¬ SameRow Q b o ∧ ls_inverse Q e a b ∧
      am_mul Q e o a b e ∧ am_mul Q e o b a e ∧
      (∀ z, am_mul Q e o a z e → SameRow Q z b) ∧
      ∀ z, am_mul Q e o z a e → SameRow Q z b := by
  obtain ⟨H,J,p,ea⟩ := (ra_axis w ax).resolve_left na
  obtain ⟨b,be⟩ := p.1.2.1 e
  have r := rb_shift_back p
  have inv : am_mul Q e o a b e := am_of p ea be
  exact ⟨b,r.1.aligned be,rw_excluded w r be,(am_inverse_iff w).mpr inv,
    inv,am_reverse w inv,fun _ h => (am_cancel w na h inv).mpr am_refl,
    fun _ h => (am_cancel w na (am_reverse w h) inv).mpr am_refl⟩

#print axioms am_null
#print axioms am_is_zero
#print axioms am_fixed_zero
#print axioms am_closed
#print axioms am_zero
#print axioms am_zero_right
#print axioms am_compose
#print axioms am_assoc
#print axioms am_cancel
#print axioms am_reverse
#print axioms am_inverse_iff
#print axioms am_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
