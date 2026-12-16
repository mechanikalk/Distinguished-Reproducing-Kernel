import NativeTotalProduct

/-! The same row and column symmetries supply the pairing, scale and round trip for the stopping test. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def JointEntry (K : X → X → X → Prop) (e f o x y b : X) :=
  ∃ a M, SymmetryPairing K e x y a ∧ Slide (Links K) f M ∧ M o e ∧ M a b

def JointProjection (K : X → X → X → Prop) (e f o x y u v : X) :=
  ∃ a b c, JointEntry K e f o x y a ∧ JointEntry K e f o y y b ∧
    SymmetryProduct K e o a u c ∧ SymmetryProduct K e o b v c

def RoundTrip (K : X → X → X → Prop) (e f o x y u z : X) :=
  ∃ v, JointProjection K e f o x y u v ∧ JointProjection K e f o y x v z

def JointStop (K : X → X → X → Prop) (e f o t : X) :=
  ∃ u F x, Scan (Links K) K (RoundTrip K e f o) e o t F x u ∧
    Finished (Links K) F ∧ SameRow (Links K) u e

theorem joint_pair_rows (l : SameRow (Links K) x u) (r : SameRow (Links K) y v)
    (g : SymmetryPairing K e x y a) : SymmetryPairing K e u v a := by
  refine ⟨g.1,?_⟩
  intro M N t w m mt mw
  obtain ⟨b,hb⟩ := m.1.1 y
  obtain ⟨c,hc⟩ := m.2.1.2.1 u
  have j : Links K u w ↔ Links K u b :=
    (m.swap.link hc mw).symm.trans
      ((show Links K c v ↔ Links K c y from
        ⟨fun h => links_swap ((r c).mpr (links_swap h)),fun h => links_swap ((r c).mp (links_swap h))⟩).trans
        (m.swap.link hc hb))
  exact j.trans ((l b).symm.trans (g.2 _ _ _ _ m mt hb))

theorem joint_entry_rows (l : SameRow (Links K) x u) (r : SameRow (Links K) y v) :
    JointEntry K e f o x y z ↔ JointEntry K e f o u v z :=
  exists_congr fun _ => exists_congr fun _ => and_congr
    ⟨joint_pair_rows l r,joint_pair_rows (fun k => (l k).symm) (fun k => (r k).symm)⟩ Iff.rfl

#print axioms JointEntry
#print axioms JointProjection
#print axioms RoundTrip
#print axioms JointStop
#print axioms joint_pair_rows
#print axioms joint_entry_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
