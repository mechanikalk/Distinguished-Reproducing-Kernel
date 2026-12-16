import NativeOrbitReturnActions

/-! If the two actions mix the exceptional point into the unit orbit, any constant label propagates to every row. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

theorem action_tag (d : Transport K D) (h : D x y) :
    ConstantRow K x z ↔ ConstantRow K y z := by
  constructor
  · intro row t
    obtain ⟨_,a⟩ := d.2.1 t
    exact (d.2.2 h a _).mp (row _)
  intro row t
  obtain ⟨_,a⟩ := d.1 t
  exact (d.2.2 h a _).mpr (row _)

theorem partner_tag (h : Partner K x y) :
    ConstantRow K x z ↔ ConstantRow K y z := by
  obtain ⟨_,_,m,h⟩ := h
  constructor
  · intro row t
    obtain ⟨_,a⟩ := m.2.1.2.1 t
    exact (m.2.2 h a _).1.mp (row _)
  intro row t
  obtain ⟨_,a⟩ := m.2.1.1 t
  exact (m.2.2 h a _).1.mpr (row _)

theorem orbit_two (r : AxisCover K e o) (a : Orient K e) (P : X → Prop)
    (t : ∀ D, Transport K D → ∀ x y, D x y → (P x ↔ P y))
    (p : ∀ x y, Partner K x y → (P x ↔ P y)) (x : X) : (P x ↔ P o) ∨ (P x ↔ P e) := by
  obtain ⟨y,⟨_,d,h⟩,v⟩ := a x
  rcases r y v with rfl|b
  · exact .inl (t _ d _ _ h)
  exact .inr ((t _ d _ _ h).trans (p _ _ b).symm)

theorem orbit_tag (r : AxisCover K e o) (a : Orient K e) (x w : X) :
    (ConstantRow K x w ↔ ConstantRow K o w) ∨ (ConstantRow K x w ↔ ConstantRow K e w) :=
  orbit_two r a (fun j => ConstantRow K j w)
    (fun _ d _ _ => action_tag d) (fun _ _ => partner_tag) x

theorem orbit_no_collapse (r : AxisCover K e o) (a : Orient K e)
    (fails : ¬ ∀ x y, Links K x y) (h : ConstantRow K x z) :
    ¬ (ConstantRow K o z ↔ ConstantRow K e z) := by
  intro eq
  have unit := (orbit_tag r a x z).elim (fun v => eq.mp (v.mp h)) (fun v => v.mp h)
  have all (y : X) : ConstantRow K y z :=
    (orbit_tag r a y z).elim (fun v => v.mpr (eq.mpr unit)) (fun v => v.mpr unit)
  exact fails fun j k => .inl ⟨_,_,all j k,all z⟩

theorem orbit_static (r : AxisCover K e o) (a : Orient K e)
    (fails : ¬ ∀ x y, Links K x y) (h : ConstantRow K x z) : RowStill K o := by
  obtain ⟨y,⟨_,d,b⟩,ay⟩ := a o
  have no := orbit_no_collapse r a fails h
  rcases r y ay with rfl|m
  · intro u p
    obtain ⟨_,_,q,ou⟩ := p
    rcases r u ((q.1.2.2 ou e).mp ay) with rfl|k
    · exact fun _ => Iff.rfl
    exact False.elim (no ((partner_tag (show Partner K o u from ⟨_,_,q,ou⟩)).trans (partner_tag k).symm))
  exact False.elim (no ((action_tag d b).trans (partner_tag m).symm))

theorem motion_breaks_all (m : PairedMotion K) : ¬ ∀ x y, Links K x y :=
  fun full => m fun _ _ _ _ => ⟨fun _ => full _ _,fun _ => full _ _⟩

#print axioms action_tag
#print axioms partner_tag
#print axioms orbit_two
#print axioms orbit_tag
#print axioms orbit_no_collapse
#print axioms orbit_static
#print axioms motion_breaks_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
