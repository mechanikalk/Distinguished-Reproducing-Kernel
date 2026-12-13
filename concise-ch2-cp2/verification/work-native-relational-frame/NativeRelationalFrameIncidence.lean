import NativeRelationalFrameScaling
import NativeRelationalFrameMaskFrame

/-! Construct the full table frame from projective incidence geometry and one positive comparison. No pre-existing paired label actions are used. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o)
include p

theorem incidence_action (m : Generation.Parallel Q M) (n : Generation.Parallel Q N)
    (u : M o o) (v : N o o) (g : ∀ x y a b, M x a → N y b → (Q x y ↔ Q a b)) :
    Action (Mask Q e o) o M N := by
  have j := mask_edges p
  refine ⟨parallel_under j m,parallel_under j n,u,v,?_⟩
  intro x y a b h s z
  have i : Origin Q x ↔ Origin Q a := by
    constructor
    · intro l t w
      obtain ⟨_,r⟩ := n.onto t
      exact l _ ((g _ _ _ _ h r).mpr w)
    · intro l t w
      obtain ⟨_,r⟩ := n.total t
      exact l _ ((g _ _ _ _ h r).mp w)
  have k : Origin Q y ↔ Origin Q b := by
    constructor
    · intro l t w
      obtain ⟨_,r⟩ := m.onto t
      exact l _ (p.symmetric ((g _ _ _ _ r s).mpr (p.symmetric w)))
    · intro l t w
      obtain ⟨_,r⟩ := m.total t
      exact l _ (p.symmetric ((g _ _ _ _ r s).mp (p.symmetric w)))
  exact or_congr (and_congr (g _ _ _ _ h s) Iff.rfl)
    (and_congr (or_congr i k) Iff.rfl)

theorem mask_orbit (edge : ∃ x, Q e x) : Reach (Mask Q e o) e o := by
  intro a ra na
  have j := mask_edges p
  have r := (j.radial _ _).mpr ra
  obtain ⟨_,_,m,n,u,v,t,h⟩ := scale_pair p edge r (fun z => na ((j.origin _).mp z))
  refine ⟨_,_,incidence_action p m n u v h,t,?_⟩
  intro b l
  exact p.axis_unique r (p.parallel_axis m u (.inl rfl) l) ((m.compare p.unit t l).mp ident)

theorem incidence_frame (edge : ∃ x, Q e x) : Frame (Mask Q e o) e f o :=
  mask_structure p edge (mask_orbit p edge)

theorem incidence_frame_iff : Frame (Mask Q e o) e f o ↔ ∃ x, Q e x := by
  refine ⟨fun d => ?_,incidence_frame p⟩
  obtain ⟨a,_,h⟩ := d.meeting
  exact ⟨a,p.symmetric ((mask_edges p a e).mpr h)⟩

theorem incidence_frame_possible : ¬ ¬ Frame (Mask Q e o) e f o :=
  fun h => p.unit (fun x v => h (incidence_frame p ⟨x,v⟩))

#print axioms incidence_action
#print axioms mask_orbit
#print axioms incidence_frame
#print axioms incidence_frame_iff
#print axioms incidence_frame_possible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
