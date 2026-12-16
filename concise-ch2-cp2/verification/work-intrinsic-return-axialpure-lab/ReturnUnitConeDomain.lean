import ReturnUnitConeChart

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

/-- On the compact side the exact domain of the two readings is all
    pairs of nonzero homogeneous vectors. -/
theorem mg_cone_domain (st : Start Q e f o) (side : s.val=e)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) :
    (A≠(o,o,o) ∧ B≠(o,o,o)) ↔ ∃ q t, mg_read Q e f o s A B q t := by
  have p := st.1.spine
  obtain ⟨u,_,aa⟩ := mg_value p s ha ha
  obtain ⟨v,_,bb⟩ := mg_value p s hb hb
  have ca := (mg_cone_compact st side aa).2
  have cb := (mg_cone_compact st side bb).2
  constructor
  · rintro ⟨na,nb⟩
    obtain ⟨q,t,read,_⟩ := (mg_domain p (cx_ab st) ha hb aa bb).mp
      ⟨fun z => na (ca.mp (p.pin z)),fun z => nb (cb.mp (p.pin z))⟩
    exact ⟨q,t,read⟩
  rintro ⟨q,t,_,_,_,_,_,_,_,a,b,nu,nv,_⟩
  exact ⟨fun h => nu (((mg_unique p a aa).trans (ca.mpr h)).symm ▸ p.origin),
    fun h => nv (((mg_unique p b bb).trans (cb.mpr h)).symm ▸ p.origin)⟩

/-- Non-nullity alone leaves additional indefinite directions. This
    vector at infinity admits the two readings but cannot be normalized
    to the affine chart and its diagonal is not a norm. -/
theorem mg_cone_exterior (st : Start Q e f o) (side : Plus Q e f e s.val o) :
    hg_vector Q e (o,e,o) ∧ mg_form Q e f s (o,e,o) (o,e,o) s.val ∧
    ¬ Origin Q s.val ∧ ¬ SquareValue Q e f s.val ∧
    (∀ k a b, ¬ hg_scale Q e f k (o,e,o) (e,a,b)) ∧
    ∃ q t, mg_read Q e f o s (o,e,o) (o,e,o) q t := by
  have p := st.1.spine
  have re : Radial Q e e := .inl rfl
  have ro : Radial Q e o := zero_axis p.origin
  have ha : hg_vector Q e (o,e,o) := ⟨ro,re,ro⟩
  have unit : hg_slot Q e f e e e := ⟨e,adjoint_unit p,p.unit_left re⟩
  have zero : hg_slot Q e f o o o := ⟨o,adjoint_zero p,p.times_zero_left ro⟩
  have aa : mg_form Q e f s (o,e,o) (o,e,o) s.val :=
    ⟨o,e,o,e,zero,unit,zero,(Seed.moves p.incidence p.moves).plus_zero re p.origin,
      (mg_neg p side).mpr side⟩
  have live := Temperature.live_right p s.property p.unit
  obtain ⟨q,t,read,_⟩ := (mg_domain p (cx_ab st) ha ha aa aa).mp ⟨live,live⟩
  exact ⟨ha,aa,live,fun sq => mg_cone_leading st side aa sq live p.origin,
    fun _ _ _ sc => Temperature.live_right p sc.1 p.unit p.origin,q,t,read⟩

#print axioms mg_cone_domain
#print axioms mg_cone_exterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
