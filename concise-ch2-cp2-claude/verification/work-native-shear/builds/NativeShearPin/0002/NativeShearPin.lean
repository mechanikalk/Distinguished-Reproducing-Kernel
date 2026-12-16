import NativeShearOrigin
import NativeShearLive

/-! One inclusion between the generated table and the original incidence forces both normalization and commutativity. No consistency axiom for labels is used. -/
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

theorem FeedsBack.restrict (h : FeedsBack Q e o K) (t : Subtable L K) : FeedsBack Q e o L :=
  fun a z r g v => h a z r (t _ _ _ g) (fun y => t _ _ _ (v y))

theorem pin_seed (p : Spine Q e f o) (h : FeedsBack Q e o (Recorded Q e f)) :
    Anchor Q e ∧ ∀ z, GeneratedPair Q e f e f z → z=e := by
  obtain ⟨a,ra,u,g⟩ := origin_probe p
  have k := h a e ra g (seed_row p (generated_stable Q e f).seed)
  refine ⟨⟨o,a,p.origin,ra,u,k⟩,fun z v => ?_⟩
  have nz : ¬ Origin Q a := fun t => t e k
  exact p.axis_unique (seed_radial p v) (.inl rfl)
    ((p.change ra nz _ _).mp (form_same p (p.symmetric (h a z ra g (seed_row p v))) (p.symmetric k)))

theorem Replays.start (h : Replays Q e f o) : Start Q e f o := by
  have p := h.spine
  obtain ⟨a,g⟩ := pin_seed p h.2.2
  obtain ⟨_,_,z,_,w,t⟩ := a
  exact ⟨weak_sketch_iff.mpr p,seed_commute p g,(contact_iff p).mpr ⟨_,_,z,w,t⟩⟩

theorem Start.from_contact (s : Start Q e f o) : Anchor Q e :=
  axial_normal s.1.spine (.inl rfl) ((contact_iff s.1.spine).mp s.2.2)

theorem Replays.determinant (h : Replays Q e f o) :
    Agree (GeneratedPair Q e f) (Area Q e f) :=
  generated_area h.spine h.start.2.1

#print axioms FeedsBack.restrict
#print axioms pin_seed
#print axioms Replays.start
#print axioms Start.from_contact
#print axioms Replays.determinant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
