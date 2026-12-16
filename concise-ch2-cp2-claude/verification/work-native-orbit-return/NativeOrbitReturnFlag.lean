import NativeOrbitReturnPath

/-! If every paired motion fixes the incidence rows then a comparison reads just one incidence bit. A contact supplies every address. -/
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

variable {B : X → Prop}

theorem still_flag (m : ∀ x, RowStill K x) (p : SymmetryPairing K e x y a) :
    Links K x y ↔ Links K a e := by
  obtain ⟨M,N,g,t⟩ := pair_self K e
  obtain ⟨u,v⟩ := g.1.1 y
  have row := m y u ⟨M,N,g,v⟩
  exact (show Links K x y ↔ Links K x u from
    ⟨fun h => links_swap ((row _).mp (links_swap h)),fun h => links_swap ((row _).mpr (links_swap h))⟩).trans
      (p.2 M N e u g t v)

theorem still_pairing (m : ∀ x, RowStill K x) (p : SymmetryPairing K e x y a)
    (eq : Links K u v ↔ Links K x y) : SymmetryPairing K e u v a := by
  refine ⟨p.1,?_⟩
  intro M N t w g s l
  have rv := m v w ⟨_,_,g,l⟩
  have re := m e t ⟨_,_,g,s⟩
  have flipRow {a b c : X} (h : SameRow (Links K) a b) : Links K c a ↔ Links K c b :=
    ⟨fun k => links_swap ((h c).mp (links_swap k)),fun k => links_swap ((h c).mpr (links_swap k))⟩
  exact (flipRow rv).symm.trans (eq.trans ((still_flag m p).trans (flipRow re)))

theorem contact_addresses (g : PathEquation K e f o B) (hit : Links K x y) :
    ∀ z, Address K e z := by
  obtain ⟨_,_,c⟩ : ∃ u v, ConstantRow K u v :=
    hit.elim (fun ⟨_,_,_,h⟩ => ⟨_,_,h⟩) (fun ⟨_,_,_,h⟩ => ⟨_,_,h⟩)
  exact fun z => ((g.read _ _ _).mp (c z)).2.1

theorem still_transfer (g : PathEquation K e f o B) (m : ∀ x, RowStill K x)
    (addr : ∀ z, Address K e z) (eq : Links K u v ↔ Links K x y) (h : K x y z) :
    K u v z := by
  obtain ⟨_,_,_,_,_,tick,stop,⟨_,_,a,r,me,t⟩,path⟩ := (g.read _ _ _).mp h
  exact (g.read _ _ _).mpr
    ⟨addr u,addr v,_,_,_,tick,stop,⟨_,_,still_pairing m a eq,r,me,t⟩,path⟩

theorem contact_address_flag (m : ∀ x, RowStill K x)
    (ax : ∀ t, Radial (Links K) e t → t=o ∨ SameRow (Links K) e t)
    (addr : ∀ z, Address K e z) (t : X) :
    (Links K e t ↔ Links K e e) ∨ (Links K e t ↔ Links K e o) := by
  obtain ⟨_,h⟩ := addr t
  have eq := still_flag m h
  have flipLink {x y : X} : Links K y x ↔ Links K x y := ⟨links_swap,links_swap⟩
  rcases ax _ h.1 with rfl|s
  · exact .inr (flipLink.trans (eq.trans flipLink))
  exact .inl (flipLink.trans (eq.trans (s e).symm))

theorem still_axis (m : ∀ x, RowStill K x) (r : AxisCover K e o) (t : X)
    (rad : Radial (Links K) e t) : t=o ∨ SameRow (Links K) e t :=
  (r t ⟨_,rad,fun _ => Iff.rfl⟩).imp id (m e t)

#print axioms still_flag
#print axioms still_pairing
#print axioms contact_addresses
#print axioms still_transfer
#print axioms contact_address_flag
#print axioms still_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
