import ReturnArithmeticCubic
import ReturnPureRecords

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
/-- Pointwise transfer keeps every mark and every motion, even if several
    names have the same contact row. No equality of predicates is needed. -/
theorem au_motion (d : Equivalent Q N) (p : pmv_pair Q H J) : pmv_pair N H J := by
  have line {B} (s : LineMotion Q B) : LineMotion N B :=
    ⟨s.1,s.2.1,fun h k => (aligned_change d _ _).symm.trans
      ((s.2.2 h k).trans (aligned_change d _ _))⟩
  exact ⟨line p.1,line p.2.1,fun a b h => (d _ _).mp (p.2.2 a b ((d _ _).mpr h))⟩

theorem au_marked (d : Equivalent Q N) (w : rw_marked Q e o f M D P) :
    rw_marked N e o f M D P := by
  obtain ⟨sym,m,oe,q,v,fe,r,⟨T,i,j,p,ei,je,diff⟩,g⟩ := w
  refine ⟨fun x y h => (d _ _).mp (sym x y ((d _ _).mpr h)),
    ⟨m.1,m.2.1,fun nk xu yv s => (d.same _ _ _).mp
      (m.2.2 (fun ok => nk ((d.origin _).mp ok)) xu yv ((d.same _ _ _).mpr s))⟩,
    oe,(po_move_quiet d).mp q,po_move_bridge d v,fe,?_,
    ⟨T,i,j,au_motion d p,ei,je,fun h => diff ((d.row _ _).mpr h)⟩,?_⟩
  · intro x u h
    rcases r x u h with ⟨t,rt,k⟩|⟨k,a|⟨t,a,V,rt,ut,b,xa,ra⟩⟩
    · exact .inl ⟨t,(d.radial _ _).mp rt,(d _ _).mp k⟩
    · exact .inr ⟨(d _ _).mp k,.inl ((aligned_change d _ _).mp a)⟩
    exact .inr ⟨(d _ _).mp k,.inr ⟨t,a,V,(d.radial _ _).mp rt,(d _ _).mp ut,
      po_move_bridge d b,xa,(aligned_change d _ _).mp ra⟩⟩
  intro a ra
  rcases g a ((aligned_change d _ _).mpr ra) with h|⟨H,J,k,u,z,b,ek,ka,eu,kz,uz,t,s⟩
  · exact .inl ((d.row _ _).mp h)
  exact .inr ⟨H,J,k,u,z,au_motion d b,ek,ka,eu,kz,uz,fun h => t ((d _ _).mpr h),s⟩

theorem au_mul (d : Equivalent Q N) (h : am_mul Q e o a x y) : am_mul N e o a x y := by
  rcases h with ⟨p,r⟩|⟨H,J,m,ea,xy⟩
  · exact .inl ⟨(d.row _ _).mp p,(d.row _ _).mp r⟩
  exact .inr ⟨H,J,au_motion d m,ea,xy⟩

theorem au_value (d : Equivalent Q N) (v : ap_value Q e o x y a) : ap_value N e o x y a :=
  ⟨(aligned_change d _ _).mp v.1,fun m => (d _ _).symm.trans
    ((v.2 (au_mul d.reverse m)).trans (d _ _))⟩

theorem au_shift (d : Equivalent Q N) (h : ac_shift Q e o a z) : ac_shift N e o a z := by
  obtain ⟨b,c,s,u,v⟩ := h
  exact ⟨b,c,(d.sum _ _ _).mp s,au_mul d u,au_mul d v⟩

theorem au_compact (d : Equivalent Q N) (h : ac_compact Q e o x y z) :
    ac_compact N e o x y z := by
  obtain ⟨a,v,s⟩ := h
  exact ⟨a,au_value d v,au_shift d s⟩

theorem au_partner (d : Equivalent Q N) (h : ac_partner Q e o x y z) :
    ac_partner N e o x y z := by
  obtain ⟨a,b,c,v,s,g,r⟩ := h
  refine ⟨a,b,c,au_value d v,(d.sum _ _ _).mp s,au_shift d g,?_⟩
  exact r.imp (fun h => ⟨(d.row _ _).mp h.1,(d.row _ _).mp h.2⟩) (au_mul d)

#print axioms au_motion
#print axioms au_marked
#print axioms au_mul
#print axioms au_value
#print axioms au_shift
#print axioms au_compact
#print axioms au_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
