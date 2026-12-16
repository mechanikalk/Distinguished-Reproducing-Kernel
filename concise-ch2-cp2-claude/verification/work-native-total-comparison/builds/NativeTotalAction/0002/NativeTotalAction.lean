import NativeTotalPairs
import NativeTotalReach

/-! Recovery of all paired actions from the ternary comparison relation. No chosen centre or basis appears in LinkedPair. -/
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

theorem aligned_change (h : Equivalent Q P) (x y : X) : Aligned Q x y ↔ Aligned P x y :=
  exists_congr fun z => and_congr (h.radial x z)
    ⟨fun r t => (h z t).symm.trans ((r t).trans (h y t)),
      fun r t => (h z t).trans ((r t).trans (h y t).symm)⟩

theorem LinkedPair.fixes (m : LinkedPair K M N) (z : Origin (Links K) o)
    (pin : ∀ {x}, Origin (Links K) x → x=o) : M o o := by
  obtain ⟨_,h⟩ := m.1.1 o
  exact pin ((m.zero h).mp z) ▸ h

theorem total_action (d : Datum K e f o) : LinkedPair K M N ↔ Action K o M N := by
  have p := (links_tests d).1.geometry.spine
  have h := datum_links d
  constructor
  · intro m
    exact ⟨parallel_under h m.parallel,parallel_under h m.swap.parallel,
      m.fixes p.origin p.pin,m.swap.fixes p.origin p.pin,fun a b z => (m.2.2 a b z).1⟩
  intro m
  exact ⟨⟨m.rows.total,m.rows.onto,fun t => total_aligned p (parallel_under h.reverse m.rows) m.left t⟩,
    ⟨m.cols.total,m.cols.onto,fun t => total_aligned p (parallel_under h.reverse m.cols) m.right t⟩,
    fun a b z => ⟨m.labels a b z,(reverse_action d m).labels b a z⟩⟩

theorem total_orbit (d : Datum K e f o) (nx : ¬ Origin (Links K) x) :
    Aligned (Links K) x y ↔ y=o ∨ ∃ M N, LinkedPair K M N ∧ M x y := by
  constructor
  · intro a
    have h := datum_links d
    exact (total_action_reach d (fun z => nx ((h.origin x).mpr z))
      ((aligned_change h x y).mp a)).imp id fun ⟨_,_,m,k⟩ => ⟨_,_,(total_action d).mpr m,k⟩
  rintro (rfl|⟨_,_,m,k⟩)
  · exact ⟨_,zero_axis ((links_tests d).1.geometry.spine.origin),fun _ => Iff.rfl⟩
  exact m.1.aligned k

#print axioms aligned_change
#print axioms LinkedPair.fixes
#print axioms total_action
#print axioms total_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
