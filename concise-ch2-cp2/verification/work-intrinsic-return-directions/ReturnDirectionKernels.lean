import ReturnDirectionTurns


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

/-- On two returning tables with the same incidence, the unit is
    exactly the remaining freedom in the pair of signed formulas. -/
theorem dr_calibration (r : ReturnsAt K e f o) (s : ReturnsAt L i j k)
    (q : Equivalent (Links K) (Links L)) :
    (Agree K L ∧ Agree (sh_table K) (sh_table L)) ↔
      ∀ a, dg_uniform K a ↔ dg_uniform L a := by
  constructor
  · rintro ⟨same,_⟩ a
    have eq := s.spine.pin ((q.origin o).mp r.spine.origin)
    obtain rfl := eq
    have id := datum_functional s.datum _ _ _ _ ((same _ _ _).mp (r.1.1 e)) (s.1.1 e)
    exact (dg_uniform_iff r a).trans (id.symm ▸ (dg_uniform_iff s a).symm)
  intro un
  have id := (dg_uniform_iff s e).mp ((un e).mp ((dg_uniform_iff r e).mpr rfl))
  obtain rfl := id
  exact ⟨fun x y z => ((geometry r).2.2.2 x y z).trans
      ((q.dual _ true x y z).trans ((geometry s).2.2.2 x y z).symm),
    fun x y z => (sh_exact r x y z).trans
      ((q.dual _ false x y z).trans (sh_exact s x y z).symm)⟩

/-- The partner can be computed from the compact table alone. Even
    if trials choose different marks, all partners agree pointwise. -/
theorem dr_kernels (rep : ∃ L, FullReply K L ∧ Expands K L) :
    ∃ e f o, ReturnsAt K e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree K (Dual (Links K) e true) ∧ Agree (sh_table K) (Dual (Links K) e false) ∧
      (∀ i j k L, ReturnsAt K i j k → (Partners K L i j k ↔ Agree L (sh_table K))) ∧
      (∀ M N, dr_action K M N → dr_pair (sh_table K) M N) := by
  obtain ⟨e,f,o,r⟩ := comparison_one.mp (one_reply.mpr rep)
  refine ⟨e,f,o,r,dg_uniform_iff r,(geometry r).2.2.2,sh_exact r,
    fun _ _ _ _ t => sh_choose t,?_⟩
  intro M N h
  have p := (dr_both r).mp h
  refine ⟨p.1,p.2.1,?_⟩
  intro x y u v mx ny z
  have eq := sh_exact r
  exact ⟨(eq _ _ _).trans ((dr_signed r p mx ny false z).trans (eq _ _ _).symm),
    (eq _ _ _).trans ((dr_signed r (dr_reverse p) ny mx false z).trans (eq _ _ _).symm)⟩

#print axioms dr_calibration
#print axioms dr_kernels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
