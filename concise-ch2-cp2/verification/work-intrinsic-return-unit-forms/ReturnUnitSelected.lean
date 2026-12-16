import ReturnUnitResponse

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

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- The two normalized forms are selected by the unmarked center of
    the incidence structure. The response rule is common to both. -/
theorem mg_selected (st : Start Q e f o) (r : cor_roots Q e f) :
    ∃ l m : mg_side Q e f, l.val=e ∧ Plus Q e f e m.val o ∧ l ≠ m ∧
      (∀ t : mg_side Q e f, t=l ∨ t=m) ∧
      mg_center Q (mg_opposite Q) ∧
      Agree (mg_response_form Q e f Eq) (mg_affine Q e f l) ∧
      Agree (mg_response_form Q e f (mg_opposite Q)) (mg_affine Q e f m) ∧
      ¬ Agree (mg_affine Q e f l) (mg_affine Q e f m) ∧
      ∀ H, mg_center Q H → ∃ t : mg_side Q e f,
        Agree (mg_response_form Q e f H) (mg_affine Q e f t) ∧
        ∀ u : mg_side Q e f, Agree (mg_response_form Q e f H) (mg_affine Q e f u) → u=t := by
  have p := st.1.spine
  obtain ⟨l,m,one,neg,ne,all,fst,snd⟩ := mg_canonical st
  have eq := mg_negative (pure_datum st r) ((pure_frame st).mp r)
  have full : ∀ x, ∃ y, mg_opposite Q x y := by
    intro x
    obtain ⟨y,h⟩ := (negate_bridge p).left x
    exact ⟨y,(eq x y).mpr h⟩
  have act : ∀ {x y}, mg_opposite Q x y → ProjectiveScale Q e m.val x y :=
    fun k => snd ((eq _ _).mp k)
  have op := (mg_center_classify st (mg_opposite Q)).mpr ⟨full,.inr (fun k => (eq _ _).mp k)⟩
  have diff : ¬ Agree (mg_affine Q e f l) (mg_affine Q e f m) := by
    intro ag
    have ee := line_pair p (Or.inl rfl) (adjoint_unit p) (p.unit_left (Or.inl rfl))
    obtain ⟨u,_,v⟩ := mg_affine_value p l e e
    exact (mg_compact st one v).2 ((mg_boundary p neg ee ((ag _ _ _).mp v)).mp rfl)
  refine ⟨l,m,one,neg,ne,all,op,mg_response_scalar st (mg_center_id Q).1 fst,
    mg_response_scalar st full act,diff,?_⟩
  intro H c
  obtain ⟨t,_,sc,_⟩ := mg_center_unique st c
  have read := mg_response_scalar st c.1 sc
  refine ⟨t,read,?_⟩
  intro u h
  have a : Agree (mg_affine Q e f u) (mg_affine Q e f t) :=
    fun x y z => (h x y z).symm.trans (read x y z)
  rcases all u with i|i <;> rcases all t with j|j
  · exact i.trans j.symm
  · subst u
    subst t
    exact (diff a).elim
  · subst u
    subst t
    exact (diff (fun x y z => (a x y z).symm)).elim
  exact i.trans j.symm

#print axioms mg_selected
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
