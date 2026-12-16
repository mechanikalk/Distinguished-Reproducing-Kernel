import ReturnMacBase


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- A collection of table points and a set of scalars give exactly
    the same upper comparisons when a point is tested by its radius. -/
def mc_profile (K : X → X → X → Prop) (e f : X) (A U : X → Prop) :=
  ∀ x a, Projective.pairing (Links K) e x x a →
    (rv_top K A x ↔ lub_upper (Links K) e f U a)

/-- Every upper bound of a positive cut is nonnegative, so it can be
    tested at a point. Thus the profile determines the entire cut. -/
theorem mc_profile_unique (s : Start (Links K) e f o) {A W : X → Prop}
    (u : mc_pos (Links K) e f o U) (up : mc_profile K e f A U)
    (w : mc_pos (Links K) e f o W) (wp : mc_profile K e f A W) (a : X) :
    W a ↔ U a := by
  constructor
  · intro wa
    refine (u.1.2.2 a).mpr ⟨mc_fixed w.1 wa,?_⟩
    intro b ub
    obtain ⟨x,xx⟩ := rv_realize s (ub.2 o u.2)
    exact ((wp x b xx).mp ((up x b xx).mpr ub)).2 a wa
  intro ua
  refine (w.1.2.2 a).mpr ⟨mc_fixed u.1 ua,?_⟩
  intro b wb
  obtain ⟨x,xx⟩ := rv_realize s (wb.2 o w.2)
  exact ((up x b xx).mp ((wp x b xx).mpr wb)).2 a ua

/-- An existing point answers the profile exactly when the cut has
    a greatest scalar. This identifies its principal lower set. -/
theorem mc_profile_reply (s : Start (Links K) e f o) (r : ReturnsAt K e f o)
    {A : X → Prop} (u : mc_pos (Links K) e f o U) (up : mc_profile K e f A U) :
    rv_reply K A ↔ ∃ z, Adjoint (Links K) e f z z ∧
      ∀ a, U a ↔ mc_point (Links K) e f z a := by
  have p := s.1.spine
  have pop : ∃ t, U t ∧ NormBelow (Links K) e f o t :=
    ⟨o,u.2,norm_refl p (adjoint_zero p).1⟩
  apply (rv_sup s r (U:=A) pop (fun xx => up _ _ xx)).trans
  constructor
  · rintro ⟨z,uz,least⟩
    have top := (u.1.2.2 z).mpr ⟨uz.1,least⟩
    exact ⟨z,uz.1,fun a => ⟨uz.2 a,fun az => mc_down s u.1 top az⟩⟩
  rintro ⟨z,fz,eq⟩
  exact ⟨z,⟨fz,fun a => (eq a).mp⟩,fun _ ub => ub.2 z ((eq z).mpr (norm_refl p fz.1))⟩

/-- Adjoin zero to the squared radii and close under all their upper
    comparisons. This gives a positive cut even for the empty history.
    No completeness hypothesis is used to construct the cut. -/
theorem mc_history (s : Start (Links K) e f o) (r : ReturnsAt K e f o)
    {A : X → Prop} (bound : ∃ b, rv_top K A b) :
    ∃ U, mc_pos (Links K) e f o U ∧ mc_profile K e f A U ∧
      (∀ W, mc_pos (Links K) e f o W → mc_profile K e f A W → ∀ a, W a ↔ U a) ∧
      (rv_reply K A ↔ ∃ z, Adjoint (Links K) e f z z ∧
        ∀ a, U a ↔ mc_point (Links K) e f z a) := by
  have p := s.1.spine
  let R := fun t => t=o ∨ ∃ y, A y ∧ Projective.pairing (Links K) e y y t
  have ro : R o := .inl rfl
  have fixed : ∀ t, R t → Adjoint (Links K) e f t t := by
    rintro t (rfl|⟨_,_,yy⟩)
    · exact adjoint_zero p
    exact rv_fixed s yy
  have raw : mc_profile K e f A R := by
    intro x a xx
    constructor
    · intro top
      refine ⟨rv_fixed s xx,?_⟩
      rintro _ (rfl|⟨y,ay,yy⟩)
      · exact rv_nonneg s xx
      exact (rv_le r yy xx).mp (top y ay)
    intro ub y ay
    obtain ⟨t,_,yy,_⟩ := pair_value p y y
    exact (rv_le r yy xx).mpr (ub.2 t (.inr ⟨y,ay,yy⟩))
  obtain ⟨x,top⟩ := bound
  obtain ⟨b,_,xx,_⟩ := pair_value p x x
  have pos : mc_pos (Links K) e f o (mc_hull (Links K) e f R) :=
    ⟨mc_close s fixed ⟨o,ro⟩ ⟨b,(raw x b xx).mp top⟩,mc_in (adjoint_zero p) ro⟩
  have profile : mc_profile K e f A (mc_hull (Links K) e f R) :=
    fun y t yy => (raw y t yy).trans (mc_upper fixed).symm
  exact ⟨_,pos,profile,fun _ => mc_profile_unique s pos profile,mc_profile_reply s r pos profile⟩

#print axioms mc_profile
#print axioms mc_profile_unique
#print axioms mc_profile_reply
#print axioms mc_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
