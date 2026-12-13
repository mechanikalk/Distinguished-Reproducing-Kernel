import NativeCellCross

/-! Derive feedback, separation and exact recovery from inclusions and the two pencil tests. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem ExtendsCells.agreement (h : ExtendsCells Q e f o K) : Agree K (Recorded Q e f) := by
  intro x y z
  refine ⟨fun k => ?_,h.2.2.1 _ _ _⟩
  obtain ⟨w,g⟩ := recorded_total h.spine x y
  exact h.pin g k ▸ g

theorem ExtendsCells.separates (h : ExtendsCells Q e f o K) : Separates Q e o K := by
  intro a z _ k v
  have t := h.2.2.2.1 a e ⟨o,z,k,v⟩
  have g := seed_row h.spine (generated_stable Q e f).seed
  have eq := h.pin (g e) (v e)
  refine ⟨eq ▸ t,fun j => ?_⟩
  have oz := h.pin ((h.agreement a e o).mp k) j
  exact h.spine.origin a (h.spine.symmetric (show Q a o from oz.symm ▸ (eq ▸ t : Q a z)))

theorem ExtendsCells.replays (h : ExtendsCells Q e f o K) : Replays Q e f o :=
  ⟨h.1,h.2.1,h.separates.feedback.restrict h.2.2.1⟩

theorem extends_iff : ExtendsCells Q e f o K ↔ Reconstructs Q e f o K := by
  constructor
  · exact fun h => reconstructs_recorded.mpr ⟨h.replays.start,h.agreement⟩
  intro h
  obtain ⟨s,g⟩ := reconstructs_recorded.mp h
  have m := motion_converse s.1.spine
  refine ⟨m.toMotionCore,m.slide,fun x y z => (g x y z).mpr,fun x y => (h.both.1 x y).mpr,?_⟩
  rintro x y t _ ⟨z,a,r⟩ w b
  have p := s.1.spine
  obtain ⟨_,_,_,j⟩ := dual_value p s.from_contact ((commute_abelian p).mp s.2.1) true x y
  exact ((j _ ((h.both.2.1 x y z).mp a)).trans (j _ ((h.both.2.1 x y w).mp b)).symm) ▸ r

theorem cells_iff : CellLaws Q e f o K ↔ Reconstructs Q e f o K :=
  cross_cells.symm.trans extends_iff

theorem has_cells : HasCells Q ↔ AdmitsPair Q :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => cells_iff

theorem cell_hits (h : ExtendsCells Q e f o K) (x y t : X) :
    PossibleHit Q K x y t ↔ RequiredHit Q K x y t := by
  obtain ⟨z,k,_⟩ := h.unique x y
  exact ⟨(cross_cells.mp h).2.2.2.2 x y t,fun g => ⟨_,k,g z k⟩⟩

#print axioms ExtendsCells.agreement
#print axioms ExtendsCells.separates
#print axioms ExtendsCells.replays
#print axioms extends_iff
#print axioms cells_iff
#print axioms has_cells
#print axioms cell_hits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
