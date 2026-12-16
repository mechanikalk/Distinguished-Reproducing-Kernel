import StateExchangeProbes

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


local notation "L" => Links K


/-- When y reads the horizontal axis, some point in the kernel
    of y has nonzero vertical reading. -/
theorem se_incline (h : se_setup K e i o D) (pa : Partner K e a) (ya : Links K y a) :
    ∃ w, Same L y o w ∧ ¬ Same L i o w := by
  obtain ⟨ho,_,ax,rot,_,_,_,low,high,_⟩ := id h
  obtain ⟨r,U,c,yr,ar⟩ := rot y
  obtain ⟨w,wi⟩ := c.2.1 i
  obtain ⟨_,ov⟩ := c.1 o
  have oo : U o o := se_pin h ((c.bridge.origin ov).mp ho) ▸ ov
  have pr := (ax r ar).resolve_left (fun eq => (c.bridge.origin yr).mpr (eq.symm ▸ ho) a ya)
  have yw := c.bridge.flip.same yr oo wi ((cm_partner_same pr o i).mpr
    ((high i).mpr ⟨i,.inl rfl,fun _ => Iff.rfl⟩))
  refine ⟨w,yw,?_⟩
  intro zero
  have pw := (ax _ ((low _).mp zero)).resolve_left (fun eq =>
    se_live h ((c.bridge.origin wi).mp (eq.symm ▸ ho)))
  obtain ⟨M,N,m,wa⟩ := pair_then (pair_back pw) pa
  obtain ⟨t,ty⟩ := m.2.1.2.1 y
  have yt : Aligned L y t := (show Partner K y t from pair_back ⟨_,_,m.swap,ty⟩).aligned
  exact ho _ ((total_on_line yw yt).mpr ((m.link wa ty).mpr (links_swap ya)))

/-- Rescale the point in the kernel to the desired vertical reading.
    This uses only the first step of a linked pair. -/
theorem se_level (h : se_setup K e i o D) (pa : Partner K e a) (ya : Links K y a)
    (b : X) (ab : Aligned L i b) : ∃ w, Same L y o w ∧ Same L i w b := by
  obtain ⟨ho,_,_,_,_,_,_,_,_,_⟩ := id h
  have ni := se_live h
  obtain ⟨w,yw,nw⟩ := se_incline h pa ya
  obtain ⟨_,z,_,_,az,wz⟩ := se_vertical h w
  have nz : ¬ Origin L z := by
    intro hz
    have zz := se_pin h hz
    subst z
    exact nw (flip wz)
  rcases se_pair h ni az with ez|⟨A,B,l,p,il,lz⟩
  · exact (nz (ez.symm ▸ ho)).elim
  rcases se_pair h ni ab with eb|⟨C,R,t,q,it,tb⟩
  · subst b
    exact ⟨o,ident,ident⟩
  have m := linked_join (linked_reverse p) q
  have lt : Chain (Reverse A) C l t := ⟨i,il,it⟩
  obtain ⟨v,wv⟩ := m.1.1 w
  have oo := m.fixes ho (fun hz => se_pin h hz)
  exact ⟨v,(m.parallel.compare (fun hy => hy a ya) oo wv).mp yw,
    link ((m.parallel.compare ni wv lt).mp (link wz (fun r _ => (lz r).symm)))
      (fun r _ => tb r)⟩

/-- Every reading against a probe meeting the first axis can be
    realized on that same axis, without an exchange hypothesis. -/
theorem se_read (h : se_setup K e i o D) (pa : Partner K e a) (ya : Links K y a)
    (x : X) : ∃ z, Aligned L e z ∧ Same L y z x := by
  obtain ⟨_,_,_,_,_,_,_,low,_⟩ := id h
  obtain ⟨_,b,_,_,ab,xb⟩ := se_vertical h x
  obtain ⟨w,yw,wb⟩ := se_level h pa ya b ab
  obtain ⟨_,m,wx⟩ := se_slide h (link wb (flip xb))
  obtain ⟨z,oz⟩ := m.total o
  exact ⟨z,(low z).mp (m.along oz),(m.compare (fun hy => hy a ya) oz wx).mp yw⟩

#print axioms se_incline
#print axioms se_level
#print axioms se_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
