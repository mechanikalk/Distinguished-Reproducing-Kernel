import NativeTableResponseAtLine
import NativeTableResponseCancel

/-! Probe equivalence constrains the two orders independently of normalization. The marked column and the constant row then pin the opposite of the unit. -/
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
variable (p : Spine Q e f o)
include p

theorem pencil_comm (probes : PreservesProbes Q K) (rule : LineRule Q e K) :
    Abelian Q e f := by
  intro x k a xk
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  obtain ⟨rx,rk⟩ := product_axes xk
  obtain ⟨y,j⟩ := adjoint_exists p rk
  have adj := j.reverse p
  obtain ⟨_,kx⟩ := p.product rk rx
  obtain ⟨h,ea⟩ := m.sum_exists p.origin one (product_axis xk)
  obtain ⟨_,eb⟩ := m.sum_exists p.origin one (product_axis kx)
  obtain ⟨_,ht⟩ := p.product ea.1 eb.1
  obtain ⟨w,uh⟩ := p.product (product_axis ht) ea.1
  obtain ⟨_,hh⟩ := p.product ea.1 ea.1
  obtain ⟨_,vh⟩ := p.product (product_axis hh) ea.1
  have same := (probe_equal p (line_pair p rx adj xk) (probe_unit p (product_axis xk))).mpr rfl
  have xy := (at_line p rule adj xk kx ea eb ht uh).mpr rfl
  have eq := (at_unit p rule (product_axis xk) ea hh vh).mp ((probes x y a e same w).mp xy)
  exact (sandwich_cancel p xk kx ea eb ht uh hh (eq.symm ▸ vh)).symm ▸ kx

theorem project_label (probes : PreservesProbes Q K) (pair : Projective.pairing Q e x y a) :
    K x y z ↔ K a e z :=
  probes x y a e ((probe_equal p pair (probe_unit p pair.1)).mpr rfl) z

theorem pencil_anchor (probes : PreservesProbes Q K) (rule : LineRule Q e K)
    (edge : ∀ x, KernelEdges K x e → Q x e) : Anchor Q e := by
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  have ee := p.unit_right one
  have ro : Radial Q e o := zero_axis p.origin
  have row : ConstantRow K o e := by
    intro y
    have r : Projective.pairing Q e o y o := by
      refine ⟨ro,?_⟩
      exact fun _ _ _ => ⟨fun t => (p.origin _ t).elim,fun t => (p.origin _ t).elim⟩
    exact (project_label p probes r).mpr
      ((at_unit p rule ro (m.plus_zero one p.origin) ee ee).mpr rfl)
  obtain ⟨x,sum⟩ := m.solve p.origin one ro
  have neg := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin sum)
  have zz := p.times_zero_right ro
  have value : K x e o := (at_unit p rule neg.1 sum zz zz).mpr rfl
  exact ⟨o,x,p.origin,neg.1,neg.2.2.2,edge x ⟨o,e,value,row⟩⟩

theorem pencil_agree (probes : PreservesProbes Q K) (rule : LineRule Q e K) :
    Agree K (Dual Q e true) := by
  intro x y z
  obtain ⟨h,rh,form,only⟩ := form_value p true x y
  obtain ⟨u,hh⟩ := p.product rh rh
  obtain ⟨w,uh⟩ := p.product (product_axis hh) rh
  have atH : K x y z ↔ z=w := by
    obtain ⟨_,pair,add⟩ := form
    exact (project_label p probes pair).trans
      (at_unit p rule pair.1 ((p.incidence.projective_plus p.moves _ _ _).mp add) hh uh)
  have mul := p.incidence.projective_times p.moves
  refine atH.trans ⟨?_,?_⟩
  · rintro rfl
    exact ⟨_,form,u,(mul _ _ _).mpr hh,(mul _ _ _).mpr uh⟩
  · rintro ⟨b,g,c⟩
    obtain rfl := only b g
    obtain ⟨_,sq,cu⟩ := (show Cube Q e _ z from c)
    obtain rfl := p.incidence.rays.single ((mul _ _ _).mp sq) hh
    exact p.incidence.rays.single ((mul _ _ _).mp cu) uh

#print axioms pencil_comm
#print axioms project_label
#print axioms pencil_anchor
#print axioms pencil_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
