import NativeOrbitReturnFlag

/-! An occupied link produces a constant label. Its propagation separates the candidate poles. Under a static paired action the contact of the unit is decidable. -/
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

def Varies (K : X → X → X → Prop) := ¬ ∀ x y, Links K x y

variable {B : X → Prop}

theorem OrbitEquation.varies (g : OrbitEquation K e f o) (s : Productive K e f o)
    (many : ∃ x y : X, x≠y) : Varies K := by
  obtain ⟨_,_,ne⟩ := many
  exact fun full => g.thin s (fun _ => ⟨fun _ => full _ _,fun _ => full _ _⟩) ne

theorem orbit_no_common (r : AxisCover K e o) (a : Orient K e)
    (nc : Varies K) (rows : Transport K (SameRow (Links K))) (tag : ConstantRow K x z) :
    ¬ ∃ t, Links K e t ∧ Links K o t := by
  have no := orbit_no_collapse r a nc tag
  obtain ⟨y,⟨_,d,h⟩,v⟩ := a o
  rcases r y v with eq|p
  · subst y
    obtain ⟨u,rad,row⟩ := v
    rcases rad with rfl|b
    · exact False.elim (no (action_tag rows (show SameRow (Links K) o e from fun t => (row t).symm)))
    exact fun ⟨_,hit,k⟩ => b ⟨_,hit,(row _).mpr k⟩
  exact False.elim (no ((action_tag d h).trans (partner_tag p).symm))

theorem blank_probe (apart : ¬ ∃ t, Links K e t ∧ Links K o t) (lo : Same (Links K) f o e) :
    (¬ Links K o f) ∧ ¬ Links K e f := by
  have eq := lo f (.inl rfl)
  exact ⟨fun h => apart ⟨_,eq.mp h,h⟩,fun h => apart ⟨_,h,eq.mpr h⟩⟩

theorem still_test (m : ∀ x, RowStill K x) (r : AxisCover K e o)
    (addr : ∀ z, Address K e z) (apart : ¬ ∃ t, Links K e t ∧ Links K o t)
    (h : Links K e x) :
    (Links K e o ∨ Links K e e) ∧ ∀ t, Links K e t ∨ ¬ Links K e t := by
  have p := contact_address_flag m (still_axis m r) addr
  have cases : Links K e o ∨ Links K e e :=
    (p x).elim (fun g => Or.inr (g.mp h)) (fun g => Or.inl (g.mp h))
  refine ⟨cases,fun t => ?_⟩
  rcases cases with eo|ee
  · exact (p t).elim (fun u => .inr (fun k => apart ⟨_,u.mp k,links_swap eo⟩))
      (fun u => .inl (u.mpr eo))
  exact (p t).elim (fun u => .inl (u.mpr ee))
    (fun u => .inr (fun k => apart ⟨_,ee,links_swap (u.mp k)⟩))

theorem still_export (g : PathEquation K e f o B) (m : ∀ x, RowStill K x)
    (addr : ∀ z, Address K e z) (u : Links K x y) (v : ¬ Links K x f)
    (dec : ∀ t, Links K a t ∨ ¬ Links K a t) (c : ConstantRow K x z) :
    ConstantRow K a z := by
  intro t
  rcases dec t with h|h
  · exact still_transfer g m addr ⟨fun _ => u,fun _ => h⟩ (c y)
  exact still_transfer g m addr ⟨fun i => (h i).elim,fun i => (v i).elim⟩ (c f)

theorem still_absurd (g : PathEquation K e f o B) (m : ∀ x, RowStill K x)
    (r : AxisCover K e o) (a : Orient K e) (nc : Varies K)
    (tag : ConstantRow K k z) (apart : ¬ ∃ t, Links K e t ∧ Links K o t)
    (lo : Same (Links K) f o e) (u : Links K e x) (v : Links K o y)
    (de : ∀ t, Links K e t ∨ ¬ Links K e t) (do' : ∀ t, Links K o t ∨ ¬ Links K o t) :
    False := by
  have addr := contact_addresses g u
  have miss := blank_probe apart lo
  exact orbit_no_collapse r a nc tag
    ⟨still_export g m addr v miss.1 de,still_export g m addr u miss.2 do'⟩

#print axioms Varies
#print axioms OrbitEquation.varies
#print axioms orbit_no_common
#print axioms blank_probe
#print axioms still_test
#print axioms still_export
#print axioms still_absurd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
