import NativeRechartAtlas
import NativeRechartContact

/-! The implicit chart equation excludes a zero compact form. Covering
the pivot column by contacts and chart values then supplies the anchor. -/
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


variable (p : Spine Q e f o)
include p

theorem value_product (v : ChartValue Q e o x y u)
    (r : Projective.pairing Q e u y b) (h : Projective.pairing Q e x y c)
    (s : Plus Q e f e c a) : Times Q e f b a c := by
  obtain ⟨_,z,k,g,t⟩ := v
  obtain rfl := pair_unique p ((read_pair p _ _ _).mp k) r
  obtain ⟨w,mul⟩ := p.product r.1 h.1
  have zw : Projective.pairing Q e z y w := by
    rcases g with ⟨rfl,rfl⟩|⟨_,m,mo,mb,mx⟩
    · exact p.incidence.rays.single (p.times_zero_left h.1) mul ▸ origin_pair p y
    exact pair_left p m mo mb mx h mul
  obtain ⟨_,ba⟩ := p.product r.1 s.1
  have total := p.left_dist s (p.unit_right r.1) mul ba
  have eq := pair_unique p (add_first p ((point_shift p _ _ _).mp t) r zw total) h
  exact eq ▸ ba

theorem value_regular (v : ChartValue Q e o x y u)
    (h : Projective.form Q e true x y a) : ¬ Origin Q a := by
  intro ha
  obtain rfl := p.pin ha
  obtain ⟨_,t,g⟩ := h
  obtain ⟨_,rb,r,_⟩ := pair_value p u y
  have s := (p.incidence.projective_plus p.moves _ _ _).mp g
  obtain rfl := p.incidence.rays.single (value_product p v r t s) (p.times_zero_right rb)
  have eq := p.incidence.single p.moves s ((Seed.moves p.incidence p.moves).plus_zero (.inl rfl) p.origin)
  exact p.unit (eq ▸ p.origin)

theorem value_anchor (t : ∀ x, Radial Q e x → Q x e ∨ ∃ u, ChartValue Q e o x e u) :
    Anchor Q e := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨x,s⟩ := m.solve p.origin (.inl rfl) (zero_axis p.origin)
  have v := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin s)
  refine ⟨o,x,p.origin,v.1,v.2.2.2,?_⟩
  rcases t x v.1 with k|⟨_,h⟩
  · exact k
  exact (value_regular p h (p.unit_form s) p.origin).elim

#print axioms value_product
#print axioms value_regular
#print axioms value_anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
