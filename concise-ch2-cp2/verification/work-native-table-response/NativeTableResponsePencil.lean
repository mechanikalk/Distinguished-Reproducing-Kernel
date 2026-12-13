import NativeTableResponseUniform
import NativeTableResponseAxialRule

/-! An intrinsic test on one pencil generates the full table response and the label-preserving motions. The test itself uses no tangent, area, metric or scalar operation graph. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem PencilData.spine (d : PencilData K e f o) : Spine (KernelEdges K) e f o := d.1.spine

theorem PencilData.anchor (d : PencilData K e f o) : Anchor (KernelEdges K) e :=
  pencil_anchor d.spine d.2.1 d.2.2 (fun _ h => h)

theorem PencilData.comm (d : PencilData K e f o) : Abelian (KernelEdges K) e f :=
  pencil_comm d.spine d.2.1 d.2.2

theorem PencilData.agree (d : PencilData K e f o) : Agree K (Dual (KernelEdges K) e true) :=
  pencil_agree d.spine d.2.1 d.2.2

theorem PencilData.uniform (d : PencilData K e f o) : UniformArea (KernelEdges K) e f K :=
  agrees_uniform d.spine d.anchor d.comm d.agree

theorem PencilData.normalized (d : PencilData K e f o) : Normalized (KernelEdges K) e f o :=
  Polar.normalized d.spine d.anchor

theorem pencil_data_iff : PencilData K e f o ↔ Datum K e f o := by
  refine ⟨fun d => datum_iff.mpr ⟨d.spine,d.anchor,d.comm,d.agree⟩,?_⟩
  intro d
  obtain ⟨p,a,c,k⟩ := datum_iff.mp d
  exact ⟨p.local_spine,dual_probes p true k,(axial_iff p).mpr
    (fun x y _ _ => ⟨d.2.1 x y,d.2.2.1 x y⟩)⟩

theorem pencil_response : PencilData K e f o ↔ Reproduces K e f o :=
  pencil_data_iff.trans reproduce_iff.symm

theorem silent_anchor (p : Spine Q e f o) (silent : SilentRule Q K) (rule : LineRule Q e K)
    (edge : ∀ x, KernelEdges K x e → Q x e) : Anchor Q e := by
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  have ee := p.unit_right one
  have ro : Radial Q e o := zero_axis p.origin
  have row : ConstantRow K o e := by
    intro y
    have empty (w : X) : Generation.Silent Q o w := fun _ _ ⟨t,_,hit⟩ => p.origin t hit
    exact (silent o y o e (empty y) (empty e) e).mpr
      ((at_unit p rule ro (m.plus_zero one p.origin) ee ee).mpr rfl)
  obtain ⟨x,sum⟩ := m.solve p.origin one ro
  have neg := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin sum)
  have zz := p.times_zero_right ro
  have value : K x e o := (at_unit p rule neg.1 sum zz zz).mpr rfl
  exact ⟨o,x,p.origin,neg.1,neg.2.2.2,edge x ⟨o,e,value,row⟩⟩

theorem pencil_hit_iff : PencilData K e f o ↔
    let Q := KernelEdges K
    LocalSpine Q e f o ∧ HitRule Q K ∧ SilentRule Q K ∧ LineRule Q e K := by
  constructor
  · intro h
    have j := (Reproduction.rules_iff h.spine h.anchor).mp h.2.1
    exact ⟨h.1,j.1,j.2,h.2.2⟩
  · rintro ⟨l,hit,none,rule⟩
    have a := silent_anchor l.spine none rule (fun _ h => h)
    exact ⟨l,(Reproduction.rules_iff l.spine a).mpr ⟨hit,none⟩,rule⟩

#print axioms PencilData.spine
#print axioms PencilData.anchor
#print axioms PencilData.comm
#print axioms PencilData.agree
#print axioms PencilData.uniform
#print axioms PencilData.normalized
#print axioms pencil_data_iff
#print axioms pencil_response
#print axioms silent_anchor
#print axioms pencil_hit_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
