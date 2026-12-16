import NativeHomogeneousForce
import NativeHomogeneousTrack

/-! The two measured transfers select an actual endpoint. Its sole generated exponent is the successor of the doubled unit. No nonempty or unique endpoint is assumed. -/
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

variable {h : X}

theorem end_iff (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (sq : Times Q e f h h i) (cu : Times Q e f i h t) :
    AdmissibleEnd Q e f o h z ↔ z=t := by
  refine ⟨fun g => (transferStop_iff p a c two sq cu).mp g.1,?_⟩
  rintro rfl
  have first := panel_left p (p.unit_right two.1)
  have second := panel_left p sq
  exact ⟨(transferStop_iff p a c two sq cu).mpr rfl,i,
    (PanelTrack.start.step first first).step second second,panel_left p (c cu)⟩

theorem end_width (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (stop : AdmissibleEnd Q e f o h t) :
    Projective.exponent Q e h j t ↔ Plus Q e f h e j := by
  obtain ⟨_,sq⟩ := p.product two.1 two.1
  obtain ⟨_,cu⟩ := p.product (product_axis sq) two.1
  have v := (end_iff p a c two sq cu).mp stop
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  obtain ⟨u,s⟩ := m.sum_exists p.origin two.1 one
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have first := m.commute p.origin (m.plus_zero one p.origin)
  have init : Projective.exponent Q e h o e := ⟨two.1,.zero p.origin⟩
  have r := init.2.next ((add _ _ _).mpr first) ((mul _ _ _).mpr (p.unit_left two.1))
  have k := r.next ((add _ _ _).mpr two) ((mul _ _ _).mpr sq)
  have x : Projective.exponent Q e h u t :=
    ⟨two.1,k.next ((add _ _ _).mpr s) ((mul _ _ _).mpr (v.symm ▸ cu))⟩
  exact ⟨fun y => panel_clock_injective p a two x y ▸ s,
    fun y => p.incidence.single p.moves s y ▸ x⟩

theorem end_exists (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) :
    ∃ t, AdmissibleEnd Q e f o h t ∧ (∀ u, AdmissibleEnd Q e f o h u → u=t) ∧
      ∀ j, Projective.exponent Q e h j t ↔ Plus Q e f h e j := by
  obtain ⟨_,sq⟩ := p.product two.1 two.1
  obtain ⟨_,cu⟩ := p.product (product_axis sq) two.1
  have ok := (end_iff p a c two sq cu).mpr rfl
  exact ⟨_,ok,fun _ => (end_iff p a c two sq cu).mp,fun _ => end_width p a c two ok⟩

theorem ends_cube (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (ex : Plus Q e f e x b) :
    AllEnds Q e f o b h z ↔ Cube Q e b z := by
  obtain ⟨_,sq⟩ := p.product two.1 two.1
  obtain ⟨_,cu⟩ := p.product (product_axis sq) two.1
  constructor
  · exact fun g => (panel_track_iff p a c two sq cu ex).mp
      (g.2 _ ((end_iff p a c two sq cu).mpr rfl))
  intro g
  obtain ⟨_,_,u⟩ := id g
  exact ⟨u.2.2.1,fun _ r => ((end_iff p a c two sq cu).mp r).symm ▸ panel_track_cube p sq cu g⟩

#print axioms end_iff
#print axioms end_width
#print axioms end_exists
#print axioms ends_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
