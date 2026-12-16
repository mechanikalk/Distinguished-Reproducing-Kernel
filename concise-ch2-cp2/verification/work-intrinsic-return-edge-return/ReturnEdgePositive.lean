import ReturnLocalRecord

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- Contact with one common column separates all labels of the
    reference direction. This works even with aliases elsewhere. -/
theorem er_project (g : lm_base Q e o) (a1 : Aligned Q e a) (a2 : Aligned Q e b)
    (ak : Q a k) (bk : Q b k) : a=b := by
  obtain ⟨t,rt,row⟩ := a1
  have eq : a=t := lm_axis_distinct g rt (fun z => (row z).symm)
  subst t
  obtain ⟨⟨_,_,d,ea⟩,_⟩ := (g.2.2.2.2 a rt).resolve_left
    (fun ao => g.2.1 k (ao ▸ ak))
  obtain ⟨u,ru,ub⟩ := total_aligned_flip ((d.1.2.2 ea b).mp (total_aligned_flip a2))
  obtain rfl := ru.resolve_right (fun n => n ⟨k,ak,(ub k).mpr bk⟩)
  exact (lm_axis_distinct g rt (fun z => (ub z).symm)).symm

/-- In each moving frame a single positive comparison determines
    the entire set of output labels. -/
theorem er_positive (g : lm_base Q e o) (ra : Radial Q e a) (ak : Q a k)
    (m : sc_pair Q M N)
    (h : ∀ A B, sc_pair Q A B → ∃ t v j, A e t ∧ M t v ∧ B k j ∧ Q v j) :
    ∀ A B, sc_pair Q A B → ∀ b, A a b ↔ ∃ t v, A e t ∧ M t v ∧ SameRow Q v b := by
  intro A B d b
  obtain ⟨t,v,j,et,tv,kj,vj⟩ := h A B d
  have ev : Aligned Q e v := (m.1.2.2 tv e).mp
    ((d.1.2.2 et e).mp ⟨e,.inl rfl,fun _ => Iff.rfl⟩)
  have aim {c} (ac : A a c) : v=c :=
    er_project g ev ((d.1.2.2 ac e).mp ⟨a,ra,fun _ => Iff.rfl⟩) vj ((d.2.2 ac kj).mp ak)
  constructor
  · intro ab
    exact ⟨t,v,et,tv,fun z => (aim ab) ▸ Iff.rfl⟩
  rintro ⟨u,w,eu,uw,wb⟩
  obtain ⟨c,ac⟩ := d.1.1 a
  have eq := aim ac
  have vw := (ge_rows m tv uw).mp (sc_row d et eu)
  have same : SameRow Q v b := fun z => (vw z).trans (wb z)
  have bj := (same j).mp vj
  have a2 : Aligned Q e b := by
    obtain ⟨p,rp,pv⟩ := ev
    exact ⟨p,rp,fun z => (pv z).trans (same z)⟩
  have cb : c=b := eq.symm.trans (er_project g ev a2 vj bj)
  exact cb ▸ ac

theorem er_positive_back (_g : lm_base Q e o) (_ra : Radial Q e a) (ak : Q a k)
    (_m : sc_pair Q M N)
    (h : ∀ A B, sc_pair Q A B → ∀ b, A a b ↔ ∃ t v, A e t ∧ M t v ∧ SameRow Q v b) :
    ∀ A B, sc_pair Q A B → ∃ t v j, A e t ∧ M t v ∧ B k j ∧ Q v j := by
  intro A B d
  obtain ⟨b,ab⟩ := d.1.1 a
  obtain ⟨j,kj⟩ := d.2.1.1 k
  obtain ⟨t,v,et,tv,vb⟩ := (h _ _ d b).mp ab
  exact ⟨t,v,j,et,tv,kj,(vb j).mpr ((d.2.2 ab kj).mp ak)⟩

#print axioms er_project
#print axioms er_positive
#print axioms er_positive_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
