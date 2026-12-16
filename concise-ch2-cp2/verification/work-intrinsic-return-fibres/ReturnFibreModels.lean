import ReturnFibreProgress
import ReturnFibreSimultaneous
import ReturnFibreEscape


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

/-- Both sectors can reproduce the same unit, permit non-worsening
    renewal everywhere and yet omit an optimum at the unit endpoint.
    Here the bounded scores can always be strictly improved. -/
theorem fr_missing :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      (∃ d, ordered_products r.spine d) ∧ fr_progress K e f o ∧
      (¬ ∃ y, fr_peak K e f o e y) ∧ ¬ ir_datum (Links K) ∧
      (∃ d, fr_path K e f o e o d) ∧
      ∀ y d, fr_path K e f o e y d → ∀ S : X → Prop, Batch S →
        ∃ z j, fr_path K e f o e z j ∧ NormBelow (Links K) e f j d ∧ j≠d ∧
          ∀ u, S u → ¬ SameRow (Links K) z u := by
  obtain ⟨X,K,L,e,f,o,r,du,_,_,_,_,prod,miss,_,_,bad,_⟩ := ptl_gap
  have ne : e≠o := fun eq => r.spine.unit (eq.symm ▸ r.spine.origin)
  refine ⟨X,K,L,e,f,o,r,du,dg_uniform_iff r,prod,fr_sustain r (ro_sign_witness r prod),
    ?_,bad,fr_start r e,fun _ _ path _ fs => fr_escape r ne miss fs path⟩
  rintro ⟨y,best⟩
  obtain ⟨w,heat⟩ := (fr_thermal r ne).mp ⟨y,(fr_peak_iff r).mp best⟩
  exact miss w heat

/-- Attainment alone also falls short. In the fixed-involution model
    exactly two observable optimal intermediates occur at the unit. -/
theorem fr_frozen :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ x, x≠o → ∃ y, fr_peak K e f o x y) ∧ ¬ fr_progress K e f o ∧
      (∃ x y, fr_peak K e f o e x ∧ fr_peak K e f o e y ∧ ¬ SameRow (Links K) x y ∧
        ∀ z, fr_peak K e f o e z → SameRow (Links K) z x ∨ SameRow (Links K) z y) ∧
      ¬ ir_datum (Links K) := by
  obtain ⟨X,K,e,f,o,r,_,un,one,⟨x,y,t,hx,hy,ne,all⟩,_,bad⟩ := ca_real
  have no : ¬ ir_datum (Links K) := fun h => bad ((ca_datum r).mp h)
  have opt : ∀ a, a≠o → ∃ b, fr_peak K e f o a b := by
    intro a na
    obtain ⟨b,_,leg,_⟩ := one a na o
    exact ⟨b,(fr_peak_iff r).mpr (fr_from_leg r na leg)⟩
  have stop : ¬ fr_progress K e f o := fun h => no ((fr_decompose r).mpr ⟨h,opt⟩)
  have live : e≠o := fun eq => r.spine.unit (eq.symm ▸ r.spine.origin)
  refine ⟨X,K,e,f,o,r,un,opt,stop,⟨x,y,(fr_peak_iff r).mpr (fr_from_leg r live hx),
    (fr_peak_iff r).mpr (fr_from_leg r live hy),ne,?_⟩,no⟩
  intro z peak
  obtain ⟨_,ot,_⟩ := fr_read r o e
  obtain ⟨s,oz,ze,ss⟩ := (fr_optimum r live ot).mp ((fr_peak_iff r).mp peak)
  rcases fr_at_unit r oz ze ss ot with move|⟨l,leg⟩
  · exact (stop (fr_sustain r move)).elim
  exact (all z l leg).2

/-- Closed joint example with a finite successor for every nonempty history. -/
theorem fr_example :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Partners K L e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      fr_progress K e f o ∧ (∀ x, x≠o → ∃ y, fr_peak K e f o x y) ∧
      ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, fr_next K e f o S T := by
  obtain ⟨X,K,L,e,f,o,r,du,un,h,_⟩ := ca_example
  have strong := (ca_datum r).mpr h
  obtain ⟨grow,opt⟩ := (fr_decompose r).mp strong
  exact ⟨X,K,L,e,f,o,r,du,un,grow,opt,(fr_next_iff r).mp strong⟩

#print axioms fr_missing
#print axioms fr_frozen
#print axioms fr_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
