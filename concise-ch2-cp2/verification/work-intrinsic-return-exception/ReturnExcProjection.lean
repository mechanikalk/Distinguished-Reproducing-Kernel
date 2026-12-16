import ReturnTransOpposite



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


/-- Bare displacement and the contact alternative. -/
def ex_shift (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  Generation.Parallel Q M ∧ M o e ∧
    ∀ x y, M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t

theorem ex_shift_of (s : tr_step Q e o M) : ex_shift Q e o M :=
  ⟨s.1,s.2.1,s.2.2.2⟩

theorem ex_live_e (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M) : ¬ Origin Q e := by
  intro zero
  rcases step.2.2 _ _ step.2.1 with h|⟨t,_,h⟩
  · exact zero o (sym _ _ h)
  exact zero t h


/-- Incidence with e is exactly silence in the outgoing e projection. -/
theorem ex_contact_of (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (quiet : sx_quiet Q e f) :
    (∃ b, Q b e) ∧ ∀ x y, M x y → (Q x e ↔ sx_quiet Q e y) := by
  obtain ⟨m,_,alt⟩ := step
  obtain ⟨b,bf⟩ := m.onto f
  have be := (alt _ _ bf).resolve_right fun ⟨_,rt,ft⟩ => quiet _ rt ft
  have ne : ¬ Origin Q e := fun z => z _ (sym _ _ be)
  refine ⟨⟨b,be⟩,?_⟩
  intro x y xy
  exact ⟨fun xe t rt yt => quiet t rt
    (((m.compare ne xy bf).mp (rb_shift_meet sym xe be) t rt).mp yt),
    fun off => (alt _ _ xy).resolve_right fun ⟨_,rt,yt⟩ => off _ rt yt⟩

theorem ex_contact (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) :
    (∃ b, Q b e) ∧ ∀ x y, M x y → (Q x e ↔ sx_quiet Q e y) := by
  obtain ⟨_,_,q⟩ := sx_live (ex_live_e sym step) ret
  exact ex_contact_of sym step q

theorem ex_decide (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y := by
  obtain ⟨x,xy⟩ := step.1.onto y
  exact (step.2.2 _ _ xy).elim (fun xe => .inr (((ex_contact sym step ret).2 _ _ xy).mp xe)) Or.inl

/-- Disjoint silent projections would exclude every common neighbor
    of two distinct directions. The argument needs no choice of one. -/
theorem ex_intersect (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (nk : ¬ Origin Q k)
    (ind : ∀ t, Radial Q k t → ¬ Radial Q e t)
    (line : ∀ t, Radial Q k t → ∀ w, Radial Q k w → Aligned Q t w)
    (ze : Q z e) (kz : sx_quiet Q k z)
    (dis : ∀ y, sx_quiet Q e y → sx_quiet Q k y → False) : False := by
  obtain ⟨a,az⟩ := step.1.onto z
  have no (x : X) (xe : Q x e) (same : Same Q k x a) : False := by
    obtain ⟨y,xy⟩ := step.1.total x
    apply dis y (((ex_contact sym step ret).2 _ _ xy).mp xe)
    exact fun t rt h => kz t rt (((step.1.compare nk xy az).mp same t rt).mp h)
  have off : sx_quiet Q k a := by
    intro t rt at'
    apply ind t rt
    right
    rintro ⟨x,ex,tx⟩
    apply no x (sym _ _ ex)
    intro w rw
    obtain ⟨u,ru,row⟩ := line t rt w rw
    have useRow (p : X) : Q p u ↔ Q p w :=
      ⟨fun v => sym _ _ ((row p).mp (sym _ _ v)),fun v => sym _ _ ((row p).mpr (sym _ _ v))⟩
    exact (useRow x).symm.trans ((rb_shift_meet sym (sym _ _ tx) at' _ ru).trans (useRow a))
  exact no z ze fun t rt =>
    ⟨fun h => (kz t rt h).elim,fun h => (off t rt h).elim⟩

#print axioms ex_shift
#print axioms ex_shift_of
#print axioms ex_live_e
#print axioms ex_contact_of
#print axioms ex_contact
#print axioms ex_decide
#print axioms ex_intersect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
