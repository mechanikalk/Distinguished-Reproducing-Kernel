import ReturnPolarityOps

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


variable {P R U V A B T : X → X → Prop}

theorem po_mark (g : gr_base Q e o M) :
    Projective.Mark (po_flip Q o) a x ↔ Projective.Mark Q a x := by
  have p := po_opposite g
  constructor
  · intro h S zero next
    exact h S (fun _ k => zero _ ((po_org g p).mp k))
      (fun _ _ v add => next _ _ v ((po_plus g).mp add))
  intro h S zero next
  exact h S (fun _ k => zero _ ((po_org g p).mpr k))
    (fun _ _ v add => next _ _ v ((po_plus g).mpr add))

/-- An arbitrary recursion along the recovered marks survives a
    change of polarity whenever its step relation does. -/
theorem po_rec_graph (g : gr_base Q e o M) {Y : Sort _}
    {init v : Y} {A B : X → Y → Y → Prop}
    (step : ∀ i j k, A i j k ↔ B i j k) :
    Projective.RecGraph (po_flip Q o) a init A x v ↔ Projective.RecGraph Q a init B x v := by
  have p := po_opposite g
  constructor
  · intro h S zero next
    exact h S (fun _ k => zero _ ((po_org g p).mp k))
      (fun _ _ _ _ w add s => next _ _ _ _ w ((po_plus g).mp add) ((step _ _ _).mp s))
  intro h S zero next
  exact h S (fun _ k => zero _ ((po_org g p).mpr k))
    (fun _ _ _ _ w add s => next _ _ _ _ w ((po_plus g).mpr add) ((step _ _ _).mpr s))

theorem po_exponent (g : gr_base Q e o M) :
    Projective.exponent (po_flip Q o) a x y z ↔ Projective.exponent Q a x y z :=
  and_congr (po_ray g (po_opposite g)) (po_rec_graph g fun _ _ _ => po_times g)

theorem po_bit (g : gr_base Q e o M) :
    Projective.bit (po_flip Q o) a x ↔ Projective.bit Q a x :=
  po_times g

theorem po_both (g : gr_base Q e o M) :
    Projective.both (po_flip Q o) a x y z ↔ Projective.both Q a x y z :=
  and_congr (po_bit g) (and_congr (po_bit g) (po_times g))

theorem po_either (g : gr_base Q e o M) :
    Projective.either (po_flip Q o) a x y z ↔ Projective.either Q a x y z :=
  and_congr (po_bit g) (and_congr (po_bit g) (exists_congr fun _ => exists_congr fun _ =>
    and_congr (po_plus g) (and_congr (po_times g) (po_minus g))))

/-- The identity correspondence carries all the point operations.
    The reference a is arbitrary and no growth condition is needed. -/
theorem po_ops (g : gr_base Q e o M) (a : X) : ir_carry_ops Eq (po_flip Q o) Q a a := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ _ _ _ rfl rfl rfl
    exact po_plus g
  · rintro _ _ _ _ _ _ rfl rfl rfl
    exact po_minus g
  · rintro _ _ _ _ _ _ rfl rfl rfl
    exact po_times g
  · rintro _ _ _ _ _ _ rfl rfl rfl
    exact po_exponent g
  · rintro _ _ _ _ _ _ rfl rfl rfl
    exact po_both g
  · rintro _ _ _ _ _ _ rfl rfl rfl
    exact po_either g
  rintro _ _ _ _ rfl rfl
  exact po_inverse g

#print axioms po_mark
#print axioms po_rec_graph
#print axioms po_exponent
#print axioms po_bit
#print axioms po_both
#print axioms po_either
#print axioms po_ops
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
