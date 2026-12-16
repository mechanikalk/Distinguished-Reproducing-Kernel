import ReturnSymGrowth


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

/-- Every live anchor already participates in a symmetric two-point
    state emitting two linked labels. No growth is used here. -/
theorem sy_seed (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    ∃ x a t, ¬ SameRow (Links K) x h ∧ K x h a ∧ K h x a ∧ K h h t ∧ Links K a t := by
  obtain ⟨k,d,ke,ek,de,_⟩ := pp_pole r
  obtain ⟨x,a,t,fresh,xh,hx,hh,same⟩ := sy_ratio r nh ke ek
  exact ⟨x,a,t,fresh,xh,hx,hh,(compact_link r).mp (((cl_copy r same o).1).mpr de)⟩

variable {S T : X → Prop}

/-- On any input emitting linked labels, every valid extension
    contains both orientations. Their comparison uses a fresh row
    even relative to the old points and all their old outputs. -/
theorem sy_force (r : ReturnsAt K e f o) (sa : cl_emits K S a) (st : cl_emits K S t)
    (at' : Links K a t) (ext : cl_larger K S T) :
    ∃ x y i j, T x ∧ T y ∧ T i ∧ T j ∧ cl_bound K S y ∧
      (∀ z, Growth.Step K S z → ¬ SameRow (Links K) x z) ∧
      K x y i ∧ K y x j ∧ Links K i j ∧ i≠j ∧
      Adjoint (Links K) e f i j ∧ Plus (Links K) e f i j o ∧ Times (Links K) e f i j e ∧
      nr_reversal K i ∧ nr_reversal K j ∧
      ∀ z, (∃ w, Cycle.OrthogonalOutputs K z w) ↔ z=i ∨ z=j := by
  obtain ⟨_,old,y,top,_,F,get,_,_,read⟩ := ext
  obtain ⟨m,sm,mm⟩ := top.1
  obtain ⟨x,g⟩ := get _ _ sa st
  obtain ⟨_,_,tx,fresh,i,j,ti,tj,xy,yx,_,copy⟩ := read _ _ g
  have edge := (compact_link r).mp ((copy o).1.mp ((compact_link r).mpr at'))
  have hit : Cycle.OrthogonalOutputs K i j := ⟨⟨x,y,xy,yx⟩,edge⟩
  obtain ⟨ij,unit,neg⟩ := (Cycle.output_iff r).mp hit
  obtain ⟨ne,only⟩ := Cycle.orientations r hit
  exact ⟨x,y,i,j,tx,old _ (.inr ⟨m,m,sm,sm,mm⟩),ti,tj,top,fresh,xy,yx,edge,ne,ij,neg,unit,
    (nr_reversal_iff r).mpr ⟨j,ij,neg⟩,(nr_reversal_iff r).mpr
      ⟨i,ij.reverse r.spine,(Seed.moves r.spine.incidence r.spine.moves).commute r.spine.origin neg⟩,only⟩

/-- Symmetry of all old cells does not extend to every new cell. -/
theorem sy_break (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    ∃ x, let S := fun z => z=h ∨ z=x
      ¬ SameRow (Links K) x h ∧
      (∀ a b d, S a → S b → K a b d → K b a d) ∧
      ∀ T, cl_larger K S T → ¬ ∀ a b d, T a → T b → K a b d → K b a d := by
  obtain ⟨x,a,t,fresh,xh,hx,hh,at'⟩ := sy_seed r nh
  refine ⟨x,fresh,?_,?_⟩
  · rintro _ _ d (rfl|rfl) (rfl|rfl) cell
    · exact cell
    · exact datum_functional r.datum _ _ _ _ hx cell ▸ xh
    · exact datum_functional r.datum _ _ _ _ xh cell ▸ hx
    exact cell
  intro T grow sym
  obtain ⟨u,v,i,j,tu,tv,_,_,_,_,uv,vu,_,ne,_⟩ := sy_force r
    ⟨x,h,.inr rfl,.inl rfl,xh⟩ ⟨h,h,.inl rfl,.inl rfl,hh⟩ at' grow
  exact ne (datum_functional r.datum _ _ _ _ (sym _ _ _ tu tv uv) vu)

#print axioms sy_seed
#print axioms sy_force
#print axioms sy_break
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
