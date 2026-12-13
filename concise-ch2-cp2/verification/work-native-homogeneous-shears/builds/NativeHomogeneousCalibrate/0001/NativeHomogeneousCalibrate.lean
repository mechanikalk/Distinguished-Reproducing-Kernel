import NativeHomogeneousPin

/-! Identify the displacement label after the frame loop is forced to close. No power operation occurs in the test for the observed column. -/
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

variable {M N D : X → X → Prop}

theorem frame_pin_iff (p : Spine Q e f o) : FramePin Q e f o ↔ Abelian Q e f := by
  refine ⟨frame_abelian p,fun c z v => ?_⟩
  have re : Radial Q e e := .inl rfl
  have mul := p.incidence.projective_times p.moves
  obtain ⟨_,ee,w⟩ := frame_sound p c re v
  obtain rfl := p.incidence.rays.single ((mul _ _ _).mp ee) (p.unit_left re)
  exact p.incidence.rays.single ((mul _ _ _).mp w) (p.unit_left re)

theorem moved_frame (p : Spine Q e f o) (rx : Radial Q e x) :
    Displaced Q e f o x z ↔ ∃ h, Projective.plus Q e e x h ∧ FrameRead Q e f o h z := by
  constructor
  · rintro ⟨_,h,m,start,step,read⟩
    have rh := (p.low h).mpr (link ((p.low x).mp rx) (m.stays step))
    exact ⟨h,⟨.inl rfl,rx,rh,along_adds p p.upright m start step⟩,read⟩
  rintro ⟨_,s,t⟩
  exact displaced_step p ((p.incidence.projective_plus p.moves _ _ _).mp s) t

theorem displaced_iff (p : Spine Q e f o) (c : Abelian Q e f) (rx : Radial Q e x) (z : X) :
    Displaced Q e f o x z ↔ Dual Q e true x e z := by
  refine (moved_frame p rx).trans (Iff.trans ?_ (column_value p rx z).symm)
  exact exists_congr fun _ => ⟨fun ⟨s,t⟩ => ⟨s,frame_sound p c s.2.2.1 t⟩,
    fun ⟨s,t⟩ => ⟨s,frame_cube p t⟩⟩

theorem origin_const (p : Spine Q e f o) :
    ConstantRow (Dual Q e true) o e := by
  have one := p.unit_left (show Radial Q e e from .inl rfl)
  have u := (p.incidence.projective_times p.moves _ _ _).mpr one
  exact fun y => ⟨e,p.origin_form y,e,u,u⟩

theorem tests_raw (d : DualTests Q e f o) : RawReturn Q e f o := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c := dilation_order p a d.2
  intro x z rx dx dz
  have t := (displaced_iff p c (zero_axis p.origin) z).mp dz
  have k : Agree (Dual Q e true) (Dual Q e true) := fun _ _ _ => Iff.rfl
  have row : ConstantRow (Dual Q e true) o z := by
    intro y
    obtain ⟨_,m,cu⟩ := t
    have v := (p.incidence.projective_plus p.moves _ _ _).mp m.2
    obtain rfl := pair_unique p m.1 (p.unit_pair (zero_axis p.origin))
    obtain rfl := p.incidence.single p.moves v
      ((Seed.moves p.incidence p.moves).plus_zero (.inl rfl) p.origin)
    exact ⟨e,p.origin_form y,cu⟩
  obtain rfl := (read_unit p a c true k z).mp ⟨_,row⟩
  exact (dual_edges p a c _ _).mpr ⟨o,e,(displaced_iff p c rx o).mp dx,origin_const p⟩

theorem raw_iff : LoosePlane Q e f o ∧ RawReturn Q e f o ↔ DualTests Q e f o :=
  ⟨fun g => raw_tests g.1 g.2,fun d => ⟨loose_of_plane d.1,tests_raw d⟩⟩

#print axioms frame_pin_iff
#print axioms moved_frame
#print axioms displaced_iff
#print axioms origin_const
#print axioms tests_raw
#print axioms raw_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
