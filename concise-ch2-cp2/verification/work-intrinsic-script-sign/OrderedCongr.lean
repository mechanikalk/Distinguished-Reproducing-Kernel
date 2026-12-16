import OrderedBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

theorem ordered_pair (Q : X → X → Prop) (e : X) :
    Equivalence (ordered_eq2 (Q:=Q) (e:=e)) := by
  have R := polar_code_equivalence Q e
  exact ⟨fun _ => ⟨R.refl _,R.refl _⟩,fun h => ⟨R.symm h.1,R.symm h.2⟩,
    fun h k => ⟨R.trans h.1 k.1,R.trans h.2 k.2⟩⟩

theorem ordered_triple (Q : X → X → Prop) (e : X) :
    Equivalence (ordered_eq3 (Q:=Q) (e:=e)) := by
  have R := polar_code_equivalence Q e
  have P := ordered_pair Q e
  exact ⟨fun _ => ⟨R.refl _,P.refl _⟩,fun h => ⟨R.symm h.1,P.symm h.2⟩,
    fun h k => ⟨R.trans h.1 k.1,P.trans h.2 k.2⟩⟩

theorem ordered_scale_congr (p : Spine Q e f o) {s t : Sc} {u v : Sc × Sc}
    (st : eqc s t) (uv : ordered_eq2 u v) :
    ordered_eq2 (ordered_scale p s u) (ordered_scale p t v) :=
  ⟨polar_code_prod p st uv.1, polar_code_prod p st uv.2⟩

theorem ordered_h_congr (p : Spine Q e f o) {v u y x : Sc × Sc}
    (uv : ordered_eq2 u v) (xy : ordered_eq2 x y) :
    eqc (ordered_h p u x) (ordered_h p v y) :=
  polar_code_sum p (polar_code_prod p uv.1 (polar_code_conj p xy.1))
    (polar_code_prod p uv.2 (polar_code_conj p xy.2))

theorem ordered_act_congr (p : Spine Q e f o) {s t : Sc} {x y : Sc × Sc × Sc}
    (st : eqc s t) (xy : ordered_eq3 x y) :
    ordered_eq3 (ordered_act p s x) (ordered_act p t y) :=
  ⟨polar_code_prod p st xy.1,ordered_scale_congr p st xy.2⟩

theorem ordered_B_congr (p : Spine Q e f o) (v : Sc × Sc) {x y : Sc × Sc × Sc}
    (xy : ordered_eq3 x y) :
    ordered_eq3 (ordered_boost p v x) (ordered_boost p v y) :=
  ⟨ordered_h_congr p xy.2 ((ordered_pair Q e).refl v),
    ordered_scale_congr p xy.1 ((ordered_pair Q e).refl v)⟩

theorem ordered_C_congr (p : Spine Q e f o) {v w : Sc × Sc} {x y : Sc × Sc × Sc}
    (vw : ordered_eq2 v w) (xy : ordered_eq3 x y) :
    ordered_eq3 (ordered_compact p v x) (ordered_compact p w y) :=
  ⟨polar_code_opposite p (ordered_h_congr p xy.2 vw),ordered_scale_congr p xy.1 vw⟩

theorem ordered_twice (r : ReturnsAt K e f o) (a b : Rc) (x : Rc × Rc × Rc) :
    ordered_eq3 (ordered_act r.spine a (ordered_act r.spine b x))
      (ordered_act r.spine (polar_code_mul r.spine a b) x) := by
  obtain ⟨_,_,_,_,assoc,_⟩ := polar_code_laws r
  have R := polar_code_equivalence (Links K) e
  exact ⟨R.symm (assoc a b x.1),R.symm (assoc a b x.2.1),R.symm (assoc a b x.2.2)⟩

#print axioms ordered_pair
#print axioms ordered_triple
#print axioms ordered_scale_congr
#print axioms ordered_h_congr
#print axioms ordered_act_congr
#print axioms ordered_B_congr
#print axioms ordered_C_congr
#print axioms ordered_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
