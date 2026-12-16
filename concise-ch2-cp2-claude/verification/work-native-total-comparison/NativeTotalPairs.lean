import NativeTotalAligned

/-! An independent change of rows and columns. Both readings are held fixed, and both legs preserve the sets of points on each line through the centre, allowing indistinguishable representatives. -/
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

def LineMotion (Q T : X → X → Prop) :=
  (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧
    ∀ {x y}, T x y → ∀ k, Aligned Q k x ↔ Aligned Q k y

def LinkedPair (K : X → X → X → Prop) (M N : X → X → Prop) :=
  LineMotion (Links K) M ∧ LineMotion (Links K) N ∧
    ∀ {x y u v}, M x u → N y v → ∀ z, (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z)

theorem LinkedPair.swap (m : LinkedPair K M N) : LinkedPair K N M :=
  ⟨m.2.1,m.1,fun n r z => ⟨(m.2.2 r n z).2,(m.2.2 r n z).1⟩⟩

theorem LinkedPair.link (m : LinkedPair K M N) (a : M x u) (b : N y v) :
    Links K x y ↔ Links K u v :=
  or_congr (exists_congr fun z => exists_congr fun _ => and_congr (m.2.2 a b z).1 Iff.rfl)
    (exists_congr fun z => exists_congr fun _ => and_congr (m.2.2 a b z).2 Iff.rfl)

theorem LinkedPair.zero (m : LinkedPair K M N) (a : M x u) :
    Origin (Links K) x ↔ Origin (Links K) u := by
  constructor
  · intro h v g
    obtain ⟨_,b⟩ := m.2.1.2.1 v
    exact h _ ((m.link a b).mpr g)
  intro h y g
  obtain ⟨_,b⟩ := m.2.1.1 y
  exact h _ ((m.link a b).mp g)

theorem total_on_line (s : Same (Links K) k x y) (a : Aligned (Links K) k t) :
    Links K x t ↔ Links K y t := by
  obtain ⟨v,h,g⟩ := a
  exact (show Links K x t ↔ Links K x v from
      ⟨fun i => links_swap ((g x).mpr (links_swap i)),fun i => links_swap ((g x).mp (links_swap i))⟩).trans
    ((s v h).trans ⟨fun i => links_swap ((g y).mp (links_swap i)),
      fun i => links_swap ((g y).mpr (links_swap i))⟩)

theorem LinkedPair.parallel (m : LinkedPair K M N) : Generation.Parallel (Links K) M := by
  refine ⟨m.1.1,m.1.2.1,?_⟩
  intro k x y u v _ xu yv
  constructor
  · intro h t rt
    obtain ⟨s,st⟩ := m.2.1.2.1 t
    have eq := total_on_line h ((m.2.1.2.2 st k).mpr ⟨_,rt,fun _ => Iff.rfl⟩)
    exact (m.link xu st).symm.trans (eq.trans (m.link yv st))
  intro h t rt
  obtain ⟨s,ts⟩ := m.2.1.1 t
  have eq := total_on_line h ((m.2.1.2.2 ts k).mp ⟨_,rt,fun _ => Iff.rfl⟩)
  exact (m.link xu ts).trans (eq.trans (m.link yv ts).symm)

theorem LineMotion.aligned (m : LineMotion Q M) (r : M x y) : Aligned Q x y :=
  (m.2.2 r x).mp ⟨_,.inl rfl,fun _ => Iff.rfl⟩

theorem LinkedPair.dilate (m : LinkedPair K M N) :
    Dilation (Links K) (fun x y => Radial (Links K) x y ∧ SaturateRows (Links K) M x y) := by
  refine ⟨?_,fun h => h.1,?_⟩
  · intro x
    obtain ⟨_,v⟩ := m.1.1 x
    obtain ⟨_,r,s⟩ := m.1.aligned v
    exact ⟨_,r,_,v,fun t => (s t).symm⟩
  exact fun n h a b => ((parallel_saturate m.parallel).compare n a.2 b.2).mp h

#print axioms LineMotion
#print axioms LinkedPair
#print axioms LinkedPair.swap
#print axioms LinkedPair.link
#print axioms LinkedPair.zero
#print axioms total_on_line
#print axioms LinkedPair.parallel
#print axioms LineMotion.aligned
#print axioms LinkedPair.dilate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
