import ReturnEntryDatum

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- Compute a product with two evaluations. -/
def ent_mul (K : X → X → X → Prop) (e x y z : X) :=
  ∃ i, K x e i ∧ K i y z

theorem ent_invariant (ok : ent_datum Q) (p : pmv_pair Q H J)
    (xu : H x u) (yv : J y v) :
    ent_kernel Q e x y t ↔ ent_kernel Q e u v t := by
  have same := ent_all ok p xu yv
  exact ⟨fun r => ⟨r.1,ent_equiv.2.2 _ _ _ _ _ _ (ent_equiv.2.1 _ _ _ _ same) r.2⟩,
    fun r => ⟨r.1,ent_equiv.2.2 _ _ _ _ _ _ same r.2⟩⟩

theorem ent_radial (h : cpx_base Q e o M) (m : sc_pair Q H J)
    (xa : H x a) (rx : Radial Q e x) : Radial Q e a := by
  obtain ⟨_,ne,axis,_⟩ := ent_facts h
  exact co_radial axis ne ((m.1.2.2 xa e).mp ⟨x,rx,fun _ => Iff.rfl⟩)

theorem ent_times_unique (h : cpx_base Q e o M)
    (a : ent_mul (ent_kernel Q e) e x y u)
    (b : ent_mul (ent_kernel Q e) e x y v) : u=v := by
  obtain ⟨i,xi,iy⟩ := a
  obtain ⟨j,xj,jy⟩ := b
  obtain rfl := ent_unique h xi xj
  exact ent_unique h iy jy

/-- The partner acting backwards gives the adjoint directly as a
kernel reading. Applying the kernel again recovers the original action. -/
theorem ent_action (h : cpx_base Q e o M) (ok : ent_datum Q) (m : sc_pair Q H J)
    (ea : H e a) (je : J j e) (xy : H x y) (rx : Radial Q e x) :
    ent_kernel Q e a e j ∧ ent_mul (ent_kernel Q e) e a x y := by
  have back := rb_shift_back (sc_swap h.1 m)
  have rj := ent_radial h back (x:=e) (a:=j) je (.inl rfl)
  have k := (ent_invariant (e:=e) ok (pmv_of m) ea je).mp
    (show ent_kernel Q e e j j from ⟨rj,ent_equiv.1 _ _⟩)
  have ry := ent_radial h m xy rx
  exact ⟨k,j,k,(ent_invariant (e:=e) ok (pmv_of back) (x:=e) (u:=j) (y:=y) (v:=x)
    je xy).mp ⟨ry,ent_equiv.1 _ _⟩⟩

theorem ent_zero_mul (h : cpx_base Q e o M) (y : X) :
    ent_mul (ent_kernel Q e) e o y o := by
  have zero := (ent_facts h).1
  have off := (ent_normal h).2.2.2
  exact ⟨o,(off o e).mpr (ent_void h zero),(off o y).mpr (ent_void h zero)⟩

/-- The product exists and is unique on the original axis, before
choosing any chart, arithmetic witnesses, or numerical carrier. -/
theorem ent_product (h : cpx_base Q e o M) (ok : ent_datum Q)
    (ra : Radial Q e a) (rx : Radial Q e x) :
    ∃ y, Radial Q e y ∧ ent_mul (ent_kernel Q e) e a x y ∧
      ∀ z, ent_mul (ent_kernel Q e) e a x z → z=y := by
  obtain ⟨zero,_,axis,_⟩ := ent_facts h
  rcases axis a ra with rfl|⟨⟨_,_,m,ea⟩,_⟩
  · exact ⟨_,zero_axis zero,ent_zero_mul h x,fun _ b => ent_times_unique h b (ent_zero_mul h x)⟩
  obtain ⟨j,je⟩ := m.2.1.2.1 e
  obtain ⟨y,xy⟩ := m.1.1 x
  have v := (ent_action h ok m ea je xy rx).2
  exact ⟨y,ent_radial h m xy rx,v,fun _ b => ent_times_unique h b v⟩

#print axioms ent_mul
#print axioms ent_invariant
#print axioms ent_radial
#print axioms ent_times_unique
#print axioms ent_action
#print axioms ent_zero_mul
#print axioms ent_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
