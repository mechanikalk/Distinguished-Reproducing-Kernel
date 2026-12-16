import ReturnLocalPlane
import ReturnLocalCarry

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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

theorem lm_old :
    pj_law Q e o ↔ Thin Q ∧ ir_base Q e o ∧ sc_cycle Q e o :=
  pj_return.trans (and_congr Iff.rfl ((exists_congr fun _ => gr_exact).trans ex_marked))

/-- Separation belongs to the space constructed from the input rows.
    Any two original labels with the same row reach the same point. -/
theorem lm_realize (h : lm_law Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y),
      Bridge Q R G ∧ (∀ u v, SameRow R u v → u=v) ∧ G e E ∧ G o O ∧ pj_law R E O := by
  obtain ⟨Y,R,G,d,sep⟩ := lm_rows h.1 h.2.1 h.2.2.1
  obtain ⟨E,ee⟩ := d.left e
  obtain ⟨O,oo⟩ := d.left o
  have t : Thin R := fun r n => n (sep _ _ r)
  have p : DistinctAxis R E := fun _ r => sep _ _ r
  exact ⟨Y,R,G,E,O,d,sep,ee,oo,lm_thin.mp ⟨t,lm_carry_law d ee oo p h⟩⟩

/-- No separated chart, axis pin on the original presentation or
    independent dilation family is supplied to this equivalence. -/
theorem lm_marked : lm_law Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o := by
  constructor
  · intro h
    obtain ⟨Y,R,G,E,O,d,sep,ee,oo,v⟩ := lm_realize h
    obtain ⟨t,g,c⟩ := lm_old.mp v
    obtain ⟨F,s,r⟩ := sc_recover.mp ⟨ir_relax.mpr ⟨t,g⟩,c⟩
    exact ir_iff.mpr ⟨lm_axis_distinct h.1,Y,R,G,E,F,O,d,sep,ee,oo,s,r⟩
  intro h
  obtain ⟨p,Y,R,G,E,F,O,d,_,ee,oo,st,r⟩ := ir_iff.mp h
  obtain ⟨g,c⟩ := sc_recover.mpr ⟨F,st,r⟩
  have v : pj_law R E O := lm_old.mpr ⟨g.2.1,(ir_relax.mp g).2,c⟩
  exact lm_carry_law d.flip ee oo p (lm_thin.mpr v).2

theorem lm_growth : lm_law Q e o ↔ ∃ M, gr_return Q e o M :=
  lm_marked.trans (ex_marked.symm.trans (exists_congr fun _ => gr_exact.symm))

theorem lm_compact : (∃ e o, lm_law Q e o) ↔ uf_datum Q :=
  (exists_congr fun _ => exists_congr fun _ => lm_growth).trans uf_return.symm

#print axioms lm_old
#print axioms lm_realize
#print axioms lm_marked
#print axioms lm_growth
#print axioms lm_compact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
