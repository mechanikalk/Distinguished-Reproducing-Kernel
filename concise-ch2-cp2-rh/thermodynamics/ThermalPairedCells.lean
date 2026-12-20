import ThermalCellPeak
import ThermalReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- All points in the open ball which have a diagonal in common
    with a compact input. No representative of a shell is preferred. -/
def MatchedRows (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (S : X → Prop) (u : X) : Prop :=
  rball Q e o u ∧ ∃ x i, S x ∧ K x x i ∧ L u u i

/-- Retain the inputs and read all cells of both matched tables once. -/
def RetainedRows (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (S : X → Prop) (a : X) : Prop :=
  S a ∨ (∃ x y, S x ∧ S y ∧ K x y a) ∨
    ∃ u v, MatchedRows Q e o K L S u ∧ MatchedRows Q e o K L S v ∧ L u v a

/-- An attained largest squared radius. Input rows may tie. -/
def RadiusPeak (Q : X → X → Prop) (e o : X) (S : X → Prop) (x r : X) : Prop :=
  S x ∧ ap_value Q e o x x r ∧
    ∀ y t, S y → ap_value Q e o y y t → RadialLe Q e o t r

/-- The diagonal of every input also occurs on the partner side. -/
theorem thermal_matched_row (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (sx : U' x) (xd : K x x d) :
    ∃ u, MatchedRows Q e o K L U' u ∧ L u u d := by
  obtain ⟨_,_,_,_,_,_,_,u,_,_,_,_,_,_,_,_,_,_,_,_,_,ball,_,_,hit,_⟩ :=
    thermal_reading w k' l' xd
  exact ⟨u,⟨ball,x,d,sx,xd,hit⟩,hit⟩

/-- Both collections of cells have the same largest output. Distinct
    input rows are strictly below it, even if their readings coincide. -/
theorem thermal_paired_cells (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (peak : RadiusPeak Q e o U' x r)
    (xd : K x x d) (pd : ro_positive Q e o d) (dd : am_mul Q e o d d s) :
    ∀ u v a t, ((U' u ∧ U' v ∧ K u v a) ∨
      (MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v a)) →
      ap_value Q e o a a t →
      RadialLe Q e o t s ∧ (SameRow Q t s ↔ SameRow Q a d) ∧
      (SameRow Q t s → SameRow Q u v) := by
  have bound : ∀ y i, U' y → K y y i → RadialLe Q e o i d := by
    intro y i sy yi
    obtain ⟨b,yy,_⟩ := ap_total w y y
    exact (thermal_diagonal_le w k' yy peak.2.1 yi xd (peak.2.2 y b sy yy)).1
  have applyCell : ∀ {u v i j a b t}, CellBound Q e o u v i j a b →
      RadialLe Q e o i d → RadialLe Q e o j d → ap_value Q e o a a t →
      RadialLe Q e o t s ∧ (SameRow Q t s ↔ SameRow Q a d) ∧
      (SameRow Q t s → SameRow Q u v) := by
    intro u v i j a b t cell hi hj aa
    obtain ⟨le,eq,ad⟩ := thermal_cell_peak w cell hi hj pd dd aa
    exact ⟨le,ad,fun ts => (eq.mp ts).1⟩
  intro u v a t uv aa
  rcases uv with ⟨su,sv,hit⟩|⟨⟨bu,y,i,sy,yi,ui⟩,⟨bv,z,j,sz,zj,vj⟩,hit⟩
  · obtain ⟨i,ui,_⟩ := (compact_entries w k').2.2 u
    obtain ⟨j,vj,_⟩ := (compact_entries w k').2.2 v
    obtain ⟨b,vu,_⟩ := (ac_total w v u).1
    exact applyCell (compact_cells w k' ui vj hit ((k' _ _ _).mpr vu))
      (bound u i su ui) (bound v j sv vj) aa
  obtain ⟨b,vu,_⟩ := (ac_total w v u).2
  exact applyCell (partner_cells w l' bu bv ui vj hit ((l' _ _ _).mpr vu))
    (bound y i sy yi) (bound z j sz zj) aa

#print axioms MatchedRows
#print axioms RetainedRows
#print axioms RadiusPeak
#print axioms thermal_matched_row
#print axioms thermal_paired_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
