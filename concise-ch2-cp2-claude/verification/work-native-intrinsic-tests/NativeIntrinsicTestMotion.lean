import NativeIntrinsicTestAxes

/-! Matching axis readings gives an isometry of the ordered form, even when the original incidence bridge moves scalar labels. -/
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

variable (p : Spine Q e f o) (anc : Anchor Q e)
include p anc

theorem axes_pair (d : Bridge Q Q D) (du : D e u) (dv : D f v)
    (l : ReadAxes Q e f u v x z) (r : ReadAxes Q e f u v y w) (a : X) :
    Projective.pairing Q e x y a ↔ Projective.pairing Q e z w a := by
  obtain ⟨_,_,xu,xv,g⟩ := l
  obtain ⟨_,_,yu,yv,k⟩ := r
  obtain ⟨_,_,_,sa,sb,s,bu,bv⟩ := axes_sum p d du dv anc g.1 g.2.1
  have row := axes_same p d du dv xu xv bu bv
  obtain ⟨_,_,uy,_⟩ := pair_value p u y
  obtain ⟨_,_,vy,_⟩ := pair_value p v y
  obtain ⟨_,i⟩ := p.product g.1 uy.1
  obtain ⟨_,j⟩ := p.product g.2.1 vy.1
  obtain ⟨b,plus⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis i) (product_axis j)
  have zw := pair_grid p g k (pair_hermitian p yu uy) (pair_hermitian p yv vy) i j plus
  have t := add_first p s (scale_pairing_left p sa uy i) (scale_pairing_left p sb vy j) plus
  have xy : Projective.pairing Q e x y b :=
    ⟨t.1,fun _ _ sc => (t.2 _ _ sc).trans (row _).symm⟩
  exact ⟨fun h => pair_unique p xy h ▸ zw,
    fun h => pair_unique p zw h ▸ xy⟩

theorem axes_transport (d : Bridge Q Q D) (du : D e u) (dv : D f v) :
    Transport (Projective.form Q e true) (ReadAxes Q e f u v) := by
  refine ⟨axes_total p u v,axes_onto p d du dv anc,?_⟩
  intro x y z w l r t
  exact exists_congr fun a => and_congr (axes_pair p anc d du dv l r a) Iff.rfl

theorem axes_swap :
    ∃ S, Transport (Projective.form Q e true) S ∧ S e f ∧ S f e ∧
      ∀ k x, Corner Q e f k → Radial Q k x → S x x := by
  obtain ⟨S,d,ef,fe,fix⟩ := p.exchange
  have act := axes_transport p anc d ef fe
  have t {x z} (s : S x z) : ReadAxes Q e f f e x z := by
    obtain ⟨_,_,g⟩ := p.cover x
    obtain ⟨l,r⟩ := slot_axes p g
    exact ⟨_,_,r,l,p.exchange_grid d ef fe fix g s⟩
  exact ⟨_,act,t ef,t fe,fun _ _ k r => t (fix k r)⟩

theorem axes_move (x : X) :
    ∃ S y, Transport (Projective.form Q e true) S ∧ S x y ∧ Radial Q e y ∧
      ∀ z, S z y → ¬ x≠z := by
  obtain ⟨_,t,d,xt,rt⟩ := p.orbits.transitive x
  obtain ⟨u,eu⟩ := d.right e
  obtain ⟨v,fv⟩ := d.right f
  obtain ⟨a,ra,xu,_⟩ := pair_value p x u
  have xv := silent_pair p (silent_bridge d.flip xt fv
    (fun k r hit => p.origin _ (((p.low t).mp rt k r).mpr hit)))
  refine ⟨_,a,axes_transport p anc d.flip eu fv,⟨a,o,xu,xv,p.row_zero ra⟩,ra,?_⟩
  rintro _ ⟨_,_,zu,zv,g⟩
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves g (p.row_zero ra) (fun _ => Iff.rfl)
  exact p.thin (axes_same p d.flip eu fv xu xv zu zv)

theorem form_along (eq : Agree K (Projective.form Q e true)) : AlongTable Q e f K := by
  obtain ⟨_,m,g,j,s⟩ := axes_swap p anc
  refine ⟨⟨_,(transport_labels eq).mpr m,g,j,s⟩,?_⟩
  intro x
  obtain ⟨_,_,t,a,r,k⟩ := axes_move p anc x
  exact ⟨_,_,(transport_labels eq).mpr t,a,r,k⟩

#print axioms axes_pair
#print axioms axes_transport
#print axioms axes_swap
#print axioms axes_move
#print axioms form_along
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
