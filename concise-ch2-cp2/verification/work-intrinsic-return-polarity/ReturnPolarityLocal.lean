import ReturnPolarityBase
import ReturnPolarityRead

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


variable {U V A B : X → X → Prop} {S : X → Prop}

/-- The two motions on the column commute up to row equality already
    at the base. Thus each paired action preserves every paired reading. -/
theorem po_compare (g : gr_base Q e o M) (d : sc_pair Q U V)
    (xu : U x u) (yv : V y v) (t : sc_pair Q A B) :
    ProbeHit Q A x y ↔ ProbeHit Q A u v := by
  obtain ⟨a,ya⟩ := t.1.1 y
  obtain ⟨b,ab⟩ := d.2.1.1 a
  obtain ⟨c,vc⟩ := t.1.1 v
  have row := uf_commute g (sc_swap g.1 d) t
    (show Chain A V y b from ⟨a,ya,ab⟩) (show Chain V A y c from ⟨v,yv,vc⟩)
  have eq : Q u b ↔ Q u c :=
    ⟨fun h => g.1 _ _ ((row u).mp (g.1 _ _ h)),fun h => g.1 _ _ ((row u).mpr (g.1 _ _ h))⟩
  exact (mi_read g.1 t ya).trans
    ((d.2.2 xu ab).trans (eq.trans (mi_read g.1 t vc).symm))

/-- Conjugating the column motion and then reading the inverse
    column change recovers exactly the same pair, even on repeated names. -/
theorem po_pairs (g : gr_base Q e o M) (p : po_map Q o) :
    sc_pair (po_flip Q o) U V ↔ sc_pair Q U V := by
  constructor
  · intro h
    have t := mi_conjugate g.1 p.1 h
    refine ⟨t.1,(mi_line g.1 p.1).mp h.2.1,?_⟩
    intro x y u v xu yv
    obtain ⟨a,ya⟩ := p.1.1.1 y
    obtain ⟨b,vb⟩ := p.1.1.1 v
    have q := po_compare g t xu
      (show Chain (Chain (Reverse (po_neg Q o)) V) (po_neg Q o) a b from
        ⟨v,⟨y,ya,yv⟩,vb⟩) p.1
    exact (po_read g p (p.2 ya)).symm.trans (q.trans (po_read g p (p.2 vb)))
  intro h
  exact ⟨(mi_line g.1 p.1).mpr h.1,(mi_line g.1 p.1).mpr h.2.1,
    fun a b => po_compare g h a b p.1⟩

theorem po_back (g : gr_base Q e o M) (p : po_map Q o) (d : sc_pair (po_flip Q o) U V) :
    ∃ W, sc_pair Q U W := ⟨V,(po_pairs g p).mp d⟩

/-- The same walk goes through the same points. Its angular layers
    have the same members at every stage. -/
theorem po_walk (g : gr_base Q e o M) (p : po_map Q o) (run : rb_walk Q e b U S a z) :
    ∃ T, rb_walk (po_flip Q o) e b U T a z ∧ ∀ t, T t ↔ S t := by
  apply run (fun A x y => ∃ T, rb_walk (po_flip Q o) e b U T x y ∧ ∀ t, T t ↔ A t)
  · exact fun _ _ ex by' => ⟨_,fun _ first _ => first _ _ ex by',fun _ => po_quiet g p⟩
  rintro A x y u v ⟨T,w,eq⟩ xu yv
  exact ⟨_,fun R first step => step _ _ _ _ _ (w R first step) xu yv,fun _ =>
    exists_congr fun t => and_congr (not_congr (po_org g p))
      (and_congr (eq t) (po_quiet g p))⟩

/-- The local square retains both of its paired actions. -/
theorem po_local (g : gr_base Q e o M) (p : po_map Q o) :
    rb_local (po_flip Q o) e o := by
  intro x y rx ry
  rcases uf_local g x y ((po_ray g p).mp rx) ((po_ray g p).mp ry) with
    eq|eq|⟨A,C,B,D,_,z,m,n,ey,xz,w,h,r⟩
  · exact .inl eq
  · exact .inr (.inl eq)
  obtain ⟨_,t,q⟩ := po_walk g p w
  exact .inr (.inr ⟨A,C,B,D,_,z,(po_pairs g p).mpr m,(po_pairs g p).mpr n,ey,xz,t,
    (q x).mpr h,fun a ha => (po_ray g p).mpr (r a ((q a).mp ha))⟩)

#print axioms po_compare
#print axioms po_pairs
#print axioms po_back
#print axioms po_walk
#print axioms po_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
