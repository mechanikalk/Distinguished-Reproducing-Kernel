import ReadingRigidity
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open NativeIncidenceDiagram (Relabel)

/- A motion of an arbitrary point moves at least one of its two
   axial coordinates. Only the coordinates need decidable equality. -/
theorem moved_coordinate (p : Spine Q e f o) (r : Relabel Q Q)
    (re : r.send e=e) (rf : r.send f=f) (moved : ∃ z, r.send z≠z) :
    ∃ i, Radial Q e i ∧ r.send i≠i := by
  obtain ⟨z,nz⟩ := moved
  obtain ⟨a,b,gz⟩ := p.cover z
  have ra := (map_radial r re a).mp gz.1
  have rb := (map_radial r re b).mp gz.2.1
  rcases axis_split p ra gz.1 with fa|na
  · rcases axis_split p rb gz.2.1 with fb|nb
    · have gr := (r.grid e f a b z).mp gz
      rw [re,rf,fa,fb] at gr
      exact False.elim (p.thin (p.labels gr gz) nz)
    exact ⟨b,gz.2.1,nb⟩
  exact ⟨a,gz.1,na⟩

/- Exactly two induced actions on rows. A single moved coordinate
   distinguishes them without a chosen generator. On the marked ray
   the conclusion is equality of points. Elsewhere it is equality of rows. -/
theorem two_frame_actions (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (d : Distinguishes Q e A) (motion : MovesFrame Q e f) :
    ∃ (r : Relabel Q Q) (i : X), r.send e=e ∧ r.send f=f ∧ Radial Q e i ∧
      ¬ SameRow Q i (r.send i) ∧ (∀ x, Twin Q e f x (r.send x)) ∧
      ∀ s : Relabel Q Q, s.send e=e → s.send f=f →
        ((∀ x, Radial Q e x → s.send x=x) ∧ ∀ x, SameRow Q x (s.send x)) ∨
        ((∀ x, Radial Q e x → s.send x=r.send x) ∧ ∀ x, SameRow Q (r.send x) (s.send x)) := by
  obtain ⟨r,re,rf,moved⟩ := motion
  have p := h.spine
  obtain ⟨i,ri,ni⟩ := moved_coordinate p r re rf moved
  have twin := motion_twin h g ab re rf (pinned_real h g d r re) moved
  have ai := (twin i).axis p ri
  have diff : ¬ SameRow Q i (r.send i) :=
    fun same => ni (p.axis_unique ri ai.1 (fun t _ => same t)).symm
  refine ⟨r,i,re,rf,ri,diff,twin,?_⟩
  intro s se sf
  have fix := pinned_real h g d s se
  have branch := motion_branch h g ab se sf fix
  rcases branch i ri with eq|adj
  · have axis : ∀ x, Radial Q e x → s.send x=x :=
      fun _ rx => ((mirror_fixed p se sf branch ai eq rx).resolve_left
        (fun v => ni v.symm)).symm
    refine .inl ⟨axis,?_⟩
    intro x
    obtain ⟨a,b,gx⟩ := p.cover x
    have gy := (s.grid e f a b x).mp gx
    rw [se,sf,axis a gx.1,axis b gx.2.1] at gy
    exact p.labels gx gy
  have ne : s.send i≠i := fun eq => ni ((adjoint_unique p ai adj).trans eq)
  have other := motion_twin h g ab se sf fix ⟨i,ne⟩
  exact .inr ⟨fun x rx => adjoint_unique p ((other x).axis p rx) ((twin x).axis p rx),
    fun x => (twin x).same p (other x)⟩

#print axioms moved_coordinate
#print axioms two_frame_actions
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
