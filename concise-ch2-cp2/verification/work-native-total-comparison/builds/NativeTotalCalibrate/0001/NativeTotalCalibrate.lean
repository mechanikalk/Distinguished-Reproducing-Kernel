import NativeTotalAction
import NativeTotalProduct

/-! A single axis orbit suffices to compare the paired motions with the geometric readings. -/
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

theorem axis_unit (_ne : ¬ Origin (Links K) e) (ho : Origin (Links K) o)
    (r : AxisOrbit K e o) (h : SymmetryPairing K e x e a) : Same (Links K) e a x := by
  intro t rt
  rcases r.1 t ⟨t,rt,fun _ => Iff.rfl⟩ with eq|⟨M,N,m,mt⟩
  · subst t
    exact ⟨fun v => (ho _ (links_swap v)).elim,fun v => (ho _ (links_swap v)).elim⟩
  exact (h.2 M N t t m mt mt).symm

theorem axis_pairing (p : Spine (Links K) e f o) (r : AxisOrbit K e o) :
    Agree (SymmetryPairing K e) (Projective.pairing (Links K) e) := by
  intro x y a
  constructor
  · intro h
    obtain ⟨b,rb,g,_⟩ := pair_value p x y
    suffices a=b from this.symm ▸ g
    apply p.axis_unique h.1 rb
    intro t rt
    rcases r.1 t ⟨t,rt,fun _ => Iff.rfl⟩ with eq|⟨M,N,m,mt⟩
    · subst t
      exact ⟨fun v => (p.origin _ (links_swap v)).elim,fun v => (p.origin _ (links_swap v)).elim⟩
    obtain ⟨u,my⟩ := m.1.1 y
    have sc := move_scale p m.parallel (m.fixes p.origin p.pin) mt my
    exact (h.2 M N t u m mt my).symm.trans (g.2 t u sc).symm
  intro g
  exact ⟨g.1,fun _ _ t u m mt my =>
    (g.2 t u (move_scale p m.parallel (m.fixes p.origin p.pin) mt my)).symm⟩

theorem axis_product (p : Spine (Links K) e f o) (r : AxisOrbit K e o) :
    Agree (SymmetryProduct K e o) (Times (Links K) e f) := by
  intro x y z
  constructor
  · rintro ⟨ry,⟨rfl,rfl⟩|⟨_,_,m,mx,my⟩⟩
    · exact p.times_zero_left ry
    exact p.parallel_product m.parallel (m.fixes p.origin p.pin) mx ry my
  intro xy
  obtain ⟨rx,ry⟩ := product_axes xy
  refine ⟨ry,?_⟩
  rcases r.1 x ⟨x,rx,fun _ => Iff.rfl⟩ with eq|⟨M,N,m,mx⟩
  · subst x
    exact .inl ⟨rfl,p.incidence.rays.single xy (p.times_zero_left ry)⟩
  exact .inr ⟨M,N,m,mx,p.parallel_at m.parallel (m.fixes p.origin p.pin) mx xy⟩

#print axioms axis_unit
#print axioms axis_pairing
#print axioms axis_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
