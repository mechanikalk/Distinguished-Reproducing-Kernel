import NativeOrbitReturnBase

/-! Compare the simultaneous and paired actions without specifying an origin. A moving pair is detected by a change of incidence row. -/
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

def PairedMotion (K : X → X → X → Prop) :=
  ¬ ∀ x y, Partner K x y → SameRow (Links K) x y

def AxisCover (K : X → X → X → Prop) (e o : X) :=
  ∀ a, Aligned (Links K) e a → a=o ∨ Partner K e a

def RowStill (K : X → X → X → Prop) (x : X) :=
  ∀ y, Partner K x y → SameRow (Links K) x y

theorem pair_self (K : X → X → X → Prop) (x : X) : Partner K x x := by
  have m : LineMotion (Links K) Eq :=
    ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  exact ⟨Eq,Eq,⟨m,m,by rintro _ _ _ _ rfl rfl _; exact ⟨Iff.rfl,Iff.rfl⟩⟩,rfl⟩

theorem pair_back (p : Partner K x y) : Partner K y x := by
  obtain ⟨_,_,m,h⟩ := p
  exact ⟨_,_,linked_reverse m,h⟩

theorem pair_then (p : Partner K x y) (r : Partner K y z) : Partner K x z := by
  obtain ⟨_,_,m,h⟩ := p
  obtain ⟨_,_,n,k⟩ := r
  exact ⟨_,_,linked_join m n,y,h,k⟩

theorem pair_rows (p : Partner K x y) : RowStill K x ↔ RowStill K y := by
  have move {u v} (k : Partner K u v) (g : RowStill K u) : RowStill K v :=
    fun _ r t => (g _ k t).symm.trans (g _ (pair_then k r) t)
  exact ⟨move p,move (pair_back p)⟩

theorem orbit_back (m : Transport K D) : Transport K (Reverse D) :=
  ⟨m.2.1,m.1,fun h k z => (m.2.2 h k z).symm⟩

theorem still_move (m : Transport K D) (xy : D x y) (h : RowStill K y) : RowStill K x := by
  intro u xu t
  obtain ⟨_,uv⟩ := m.1 u
  obtain ⟨_,tw⟩ := m.1 t
  have yv := total_orbit_transfer (orbit_back m) xy uv (pair_self K x) xu
  have b := Transport.links m
  exact (b.edge xy tw).trans ((h _ yv _).trans (b.edge uv tw).symm)

theorem rows_move (m : Transport K D) (xy : D x y) : RowStill K x ↔ RowStill K y :=
  ⟨still_move (orbit_back m) xy,still_move m xy⟩

theorem row_partner_contact (h : RowStill K x) (hit : Links K x y) : RowStill K y := by
  rintro z ⟨_,_,m,yz⟩
  obtain ⟨u,xu⟩ := m.2.1.1 x
  have hz := (h _ ⟨_,_,m.swap,xu⟩ z).mpr ((m.swap.link xu yz).mp hit)
  obtain ⟨_,rfl|r,row⟩ := m.1.aligned yz
  · exact row
  exact False.elim (r ⟨_,links_swap hit,(row x).mpr (links_swap hz)⟩)

#print axioms PairedMotion
#print axioms AxisCover
#print axioms RowStill
#print axioms pair_self
#print axioms pair_back
#print axioms pair_then
#print axioms pair_rows
#print axioms orbit_back
#print axioms still_move
#print axioms rows_move
#print axioms row_partner_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
