import ReturnUnitOpposite
import ReturnUnitBall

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
/-- Move one argument by a central map before testing it against
    the other. The single unit offset is common to both readings. -/
def mg_response_form (Q : X → X → Prop) (e f : X) (M : X → X → Prop) (x y u : X) :=
  ∃ v n, M x v ∧ Projective.pairing Q e v y n ∧ Plus Q e f e n u

theorem mg_response_scalar (st : Start Q e f o) {r : mg_side Q e f}
    (all : ∀ x, ∃ y, M x y) (sc : ∀ {x y}, M x y → ProjectiveScale Q e r.val x y) :
    Agree (mg_response_form Q e f M) (mg_affine Q e f r) := by
  have p := st.1.spine
  intro x y u
  constructor
  · rintro ⟨v,t,xv,i,a⟩
    obtain ⟨n,rn,j,_⟩ := pair_value p x y
    obtain ⟨b,w⟩ := p.product (product_axes r.property).1 rn
    have eq := pair_unique p (scale_pairing_left p (sc xv) j w) i
    exact ⟨n,j,t,eq ▸ w,a⟩
  rintro ⟨n,j,b,w,a⟩
  obtain ⟨v,xv⟩ := all x
  exact ⟨v,b,xv,scale_pairing_left p (sc xv) j w,a⟩

/-- Both canonical representatives exist, even with duplicate names. -/
theorem mg_canonical (st : Start Q e f o) :
    ∃ l r : mg_side Q e f, l.val=e ∧ Plus Q e f e r.val o ∧ l≠r ∧
      (∀ t : mg_side Q e f, t=l ∨ t=r) ∧
      (∀ {x y}, x=y → ProjectiveScale Q e l.val x y) ∧
      (∀ {x y}, po_neg Q o x y → ProjectiveScale Q e r.val x y) := by
  have p := st.1.spine
  obtain ⟨l,r,one,minus,ne,all⟩ := mg_sides st
  have act : ∀ x, ProjectiveScale Q e l.val x x := by
    intro x
    rw [one]
    exact mg_central_one Q e x
  refine ⟨l,r,one,minus,ne,all,fun eq => eq ▸ act _,?_⟩
  obtain ⟨t,_,sc,_⟩ := mg_center_unique st (mg_center_neg p)
  rcases all t with a|a
  · subst t
    obtain ⟨y,ey,d⟩ := mg_negation_distinct p
    exact (d (pj_same p (act e) (sc ey))).elim
  subst t
  exact sc

theorem mg_response_exhaustive (st : Start Q e f o) (M : X → X → Prop)
    (h : mg_center Q M) :
    Agree (mg_response_form Q e f M) (mg_response_form Q e f Eq) ∨
    Agree (mg_response_form Q e f M) (mg_response_form Q e f (po_neg Q o)) := by
  have p := st.1.spine
  obtain ⟨l,r,_,_,_,all,i,j⟩ := mg_canonical st
  obtain ⟨t,_,sc,_⟩ := mg_center_unique st h
  have z := mg_response_scalar st h.1 sc
  rcases all t with a|a
  · subst t
    have d := mg_response_scalar st (mg_center_id Q).1 i
    exact .inl (fun x y u => (z x y u).trans (d x y u).symm)
  subst t
  have d := mg_response_scalar st (mg_center_neg p).1 j
  exact .inr (fun x y u => (z x y u).trans (d x y u).symm)

#print axioms mg_response_form
#print axioms mg_response_scalar
#print axioms mg_canonical
#print axioms mg_response_exhaustive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
