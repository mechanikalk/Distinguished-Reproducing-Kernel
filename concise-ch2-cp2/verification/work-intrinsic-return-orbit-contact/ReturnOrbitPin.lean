import ReturnOrbitMatch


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
/-- Sharing a transverse direction survives a paired motion. -/
theorem oc_quiet (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (xy : H x y) (fx : sx_quiet Q f x) : sx_quiet Q f y := by
  intro t rt yt
  obtain ⟨v,vt⟩ := p.2.1.2.1 t
  obtain ⟨b,rb,row⟩ := (p.2.1.2.2 vt f).mpr ⟨_,rt,fun _ => Iff.rfl⟩
  exact fx b rb (sym _ _ ((row x).mpr (sym _ _ ((p.2.2 xy vt).mpr yt))))

/-- Every comparison used to generate the matches already isolates the
reference among labels with a common transverse direction. -/
theorem oc_pin (sym : ∀ x y, Q x y → Q y x) (ne : e≠o)
    (eu : Q e u) (r : oc_matches Q e o u D) :
    sx_next Q (sx_quiet Q e) e ∧
    ∀ z, sx_next Q (sx_quiet Q e) z → Q z u → z=e := by
  obtain ⟨H,J,v,p,_,uv,mt⟩ := (r e (.inl rfl)).resolve_left ne
  obtain ⟨act,k,vk,se,ek,pin⟩ := oc_target eu (.inl rfl) p uv mt
  refine ⟨se,?_⟩
  intro z sz zu
  obtain ⟨x,ex⟩ := p.1.1 e
  obtain ⟨y,xy⟩ := p.1.1 x
  have ee : Chain H H e e := ⟨x,ex,act x y ex xy ▸ xy⟩
  have pp := sc_double p
  obtain ⟨b,zb⟩ := pp.1.1 z
  have bk := (pp.2.2 zb ⟨v,uv,vk⟩).mp zu
  obtain ⟨f,nf,ef,fz⟩ := id sz
  have eq := pin b ⟨f,nf,ef,oc_quiet sym pp zb fz⟩ bk
  have ze : Chain H H z e := eq ▸ zb
  obtain ⟨t,kt⟩ := pp.2.1.1 k
  exact pin z sz ((pp.2.2 ze kt).mpr ((pp.2.2 ee kt).mp ek))

#print axioms oc_quiet
#print axioms oc_pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
