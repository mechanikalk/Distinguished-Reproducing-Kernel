import ReturnUnitCone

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

open HistoricalGram
variable {s : mg_side Q e f} {q r : X} {A B C U V W : X × X × X}

/-- Read the signed diagonal as a difference on the recovered axis.
    Equality is the null cone and strict comparison is the positive side. -/
theorem mg_cone_negative (p : Spine Q e f o) (side : Plus Q e f e s.val o)
    (aa : mg_form Q e f s A A u) (first : hg_slot Q e f A.1 A.1 x)
    (l : hg_slot Q e f A.2.1 A.2.1 y) (r : hg_slot Q e f A.2.2 A.2.2 z)
    (tail : Plus Q e f y z w) :
    Plus Q e f w u x ∧ (u=o ↔ x=w) ∧
    (SquareValue Q e f u ∧ ¬ Origin Q u ↔ NormBelow Q e f w x ∧ w≠x) := by
  obtain ⟨_,_,_,_,a,b,c,d,h⟩ := aa
  obtain rfl := hg_slot_unique p a first
  obtain rfl := hg_slot_unique p b l
  obtain rfl := hg_slot_unique p c r
  have ops := Seed.moves p.incidence p.moves
  obtain rfl := ops.single p.origin d tail
  have sub := (mg_neg p side).mp h
  refine ⟨sub,?_,and_congr ?_ (norm_strict p sub).symm⟩
  · exact ⟨fun eq => ((norm_equal p sub).mpr (eq.symm ▸ p.origin)).symm,
      fun eq => p.pin ((norm_equal p sub).mp eq.symm)⟩
  refine ⟨fun su => ⟨u,su,sub⟩,?_⟩
  rintro ⟨v,sv,other⟩
  exact ops.cancel p.origin other sub ▸ sv

/-- Even a nontrivial null vector must have nonzero first coordinate.
    At infinity only the zero triple has a diagonal represented by a norm. -/
theorem mg_cone_infinity (st : Start Q e f o) (side : Plus Q e f e s.val o)
    (aa : mg_form Q e f s A A u) (sq : SquareValue Q e f u) (zero : Origin Q A.1) :
    A=(o,o,o) ∧ u=o := by
  have p := st.1.spine
  obtain ⟨_,_,_,_,first,l,r,add,h⟩ := aa
  have sub := (mg_neg p side).mp h
  obtain ⟨sw,rest⟩ := mg_cone_tail st l r add
  have zx := (mg_cone_slot p first).2.mpr zero
  obtain ⟨zw,zu⟩ := (mg_cone_sum p sw sq sub).mp zx
  exact ⟨(mg_cone_triple p).mp ⟨zero,rest.mp zw⟩,p.pin zu⟩

theorem mg_cone_leading (st : Start Q e f o) (side : Plus Q e f e s.val o)
    (aa : mg_form Q e f s A A u) (sq : SquareValue Q e f u) (nu : ¬ Origin Q u) :
    ¬ Origin Q A.1 :=
  fun zero => nu ((mg_cone_infinity st side aa sq zero).2.symm ▸ st.1.spine.origin)

/-- The null cone is inhabited even after deleting the zero vector.
    No readings with this first argument can divide by its diagonal. -/
theorem mg_cone_witness (p : Spine Q e f o) (side : Plus Q e f e s.val o) :
    hg_vector Q e (e,e,o) ∧ (e,e,o) ≠ (o,o,o) ∧ mg_form Q e f s (e,e,o) (e,e,o) o ∧
    ∀ B q t, ¬ mg_read Q e f o s (e,e,o) B q t := by
  have re : Radial Q e e := .inl rfl
  have ro : Radial Q e o := zero_axis p.origin
  have unit : hg_slot Q e f e e e := ⟨e,adjoint_unit p,p.unit_left re⟩
  have zero : hg_slot Q e f o o o := ⟨o,adjoint_zero p,p.times_zero_left ro⟩
  have add := (Seed.moves p.incidence p.moves).plus_zero re p.origin
  have null : mg_form Q e f s (e,e,o) (e,e,o) o :=
    ⟨e,e,o,e,unit,unit,zero,add,(mg_neg p side).mpr add⟩
  refine ⟨⟨re,re,ro⟩,?_,null,?_⟩
  · intro eq
    have eo : e=o := congrArg Prod.fst eq
    exact p.unit (eo.symm ▸ p.origin)
  rintro B q t ⟨_,_,_,_,_,_,_,bb,_,nb,_⟩
  exact nb (mg_unique p null bb ▸ p.origin)

#print axioms mg_cone_negative
#print axioms mg_cone_infinity
#print axioms mg_cone_leading
#print axioms mg_cone_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
