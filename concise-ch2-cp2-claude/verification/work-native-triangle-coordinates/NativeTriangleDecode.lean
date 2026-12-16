import NativeTriangleRead
import NativeTriangleProject

/-! For either graph the formula with three labels gives the actual coefficients and admits exactly one pair of outputs. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


variable {q0 q1 q2 t0 t1 t2 : X}
variable (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
include h vA

theorem read_offsets (rx : Radial Q e x)
    (m0 : RowMeasure Q e f o o x q0 t0) (m1 : RowMeasure Q e f o x e q1 t1)
    (m2 : RowMeasure Q e f o x i q2 t2) (half : Plus Q e f k k e) :
    TableCoordinates A i x a b ↔ ScaledOffset A k t0 t1 a ∧ ScaledOffset A k t0 t2 b := by
  have p := h.spine
  have visible := (mutually_presented h vA).radial e x
  constructor
  · rintro ⟨_,_,_,_,_,_,one,zero,_,d,r,s,t,u,v⟩
    obtain rfl := (table_one h vA _).mp one
    obtain rfl := (centre_iff h vA _).mp zero
    obtain rfl := bisect_unique p ((read_plus h vA _ _ _).mp d) half
    obtain rfl := (from_label h vA m0 _).mp r
    obtain rfl := (from_label h vA m1 _).mp s
    obtain rfl := (from_label h vA m2 _).mp t
    exact ⟨u,v⟩
  exact fun g => ⟨e,o,k,t0,t1,t2,(table_one h vA _).mpr rfl,(centre_iff h vA _).mpr rfl,
    visible.mp rx,(read_plus h vA _ _ _).mpr half,(from_label h vA m0 _).mpr rfl,
    (from_label h vA m1 _).mpr rfl,(from_label h vA m2 _).mpr rfl,g⟩

theorem decode_cartesian (c : Abelian Q e f) (phase : AxialPhase Q e f o i)
    (d : Cartesian Q e f i x a b) : TableCoordinates A i x a b ∧
    ∀ r s, TableCoordinates A i x r s → r=a ∧ s=b := by
  have p := h.spine
  obtain ⟨_,half⟩ := bisect_scalar p (x:=e) (.inl rfl)
  obtain ⟨_,_,m0,_⟩ := h.arithmetic.values o x
  obtain ⟨_,_,m1,_⟩ := h.arithmetic.values x e
  obtain ⟨_,_,m2,_⟩ := h.arithmetic.values x i
  obtain ⟨nt,_,_,av,bw,l,r,_⟩ := cartesian_formula h c phase d m0 m1 m2 half
  have test (a b : X) := read_offsets (a:=a) (b:=b) h vA d.radial m0 m1 m2 half
  have vals := (test a b).mpr ⟨⟨_,(read_times h vA _ _ _).mpr av,(read_plus h vA _ _ _).mpr l⟩,
    _,(read_times h vA _ _ _).mpr bw,(read_plus h vA _ _ _).mpr r⟩
  obtain ⟨u,v⟩ := (test a b).mp vals
  refine ⟨vals,fun _ _ g => ?_⟩
  obtain ⟨m,n⟩ := (test _ _).mp g
  exact ⟨offset_unique h vA nt m u,offset_unique h vA nt n v⟩

theorem table_coordinates (c : Abelian Q e f) (phase : AxialPhase Q e f o i) :
    TableCoordinates A i x a b ↔ Cartesian Q e f i x a b := by
  refine ⟨fun v => ?_,fun d => (decode_cartesian h vA c phase d).1⟩
  have rx : Radial Q e x := by
    obtain ⟨_,_,_,_,_,_,k,_,r,_⟩ := v
    obtain rfl := (table_one h vA _).mp k
    exact ((mutually_presented h vA).radial _ _).mpr r
  obtain ⟨_,_,d⟩ := cartesian_exists h.spine c phase rx
  obtain ⟨rfl,rfl⟩ := (decode_cartesian h vA c phase d).2 _ _ v
  exact d

#print axioms read_offsets
#print axioms decode_cartesian
#print axioms table_coordinates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
