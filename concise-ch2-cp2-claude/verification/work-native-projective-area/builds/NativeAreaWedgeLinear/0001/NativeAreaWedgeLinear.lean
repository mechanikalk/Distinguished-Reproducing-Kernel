import NativeAreaBase

/-! Scalar linear combinations over a reciprocal panel. All products and sums are witnessed on the axis. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate Pairing AddPoint)
open PencilMoves (zero_axis product_axis gram_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l h q n : X}
variable (p : ReciprocalPanel Q e f i)
include p

def wedge_mix (Q : X → X → Prop) (e f a b x y z : X) :=
  ∃ u v, Times Q e f a x u ∧ Times Q e f b y v ∧ Plus Q e f u v z

omit p in
theorem wedge_axes (ab : Times Q e f a b c) : Radial Q e a ∧ Radial Q e b := by
  obtain ⟨_,_,g,k,_⟩ := ab
  exact ⟨g.1,k.2.1⟩

theorem wedge_comp (ax : Times Q e f a x u) (xt : Times Q e f x t v)
    (ut : Times Q e f u t w) : Times Q e f a v w := by
  obtain ⟨hb,m,g,s⟩ := p.toPanel
  obtain ⟨_,av⟩ := m.product_exists g s (wedge_axes ax).1 (product_axis xt)
  exact (m.mul_assoc g s hb ax xt ut av).symm ▸ av

theorem wedge_mix_single (a1 : wedge_mix Q e f a b x y u)
    (a2 : wedge_mix Q e f a b x y v) : u=v := by
  obtain ⟨_,ho⟩ := p.reflection.origin
  obtain ⟨_,_,ax,by',st⟩ := a1
  obtain ⟨_,_,ay,bx,tu⟩ := a2
  obtain rfl := (p.moves.full_rays p.reflection p.projection).single ax ay
  obtain rfl := (p.moves.full_rays p.reflection p.projection).single by' bx
  exact p.moves.single ho st tu

theorem wedge_mix_total (ra : Radial Q e a) (rb : Radial Q e b) (rx : Radial Q e x)
    (ry : Radial Q e y) : ∃ z, wedge_mix Q e f a b x y z := by
  obtain ⟨_,m,g,s⟩ := p.toPanel
  obtain ⟨_,ho⟩ := g.origin
  obtain ⟨_,ax⟩ := m.product_exists g s ra rx
  obtain ⟨_,by'⟩ := m.product_exists g s rb ry
  obtain ⟨_,sum⟩ := m.sum_exists ho (product_axis ax) (product_axis by')
  exact ⟨_,_,_,ax,by',sum⟩

theorem wedge_mix_mul (mix : wedge_mix Q e f a b x y z)
    (xt : Times Q e f x t r) (yt : Times Q e f y t s) (zt : Times Q e f z t u) :
    wedge_mix Q e f a b r s u := by
  obtain ⟨hb,m,g,pr⟩ := p.toPanel
  obtain ⟨_,_,ax,by',st⟩ := mix
  have rt := (wedge_axes xt).2
  obtain ⟨_,at'⟩ := m.product_exists g pr (product_axis ax) rt
  obtain ⟨_,bt'⟩ := m.product_exists g pr (product_axis by') rt
  exact ⟨_,_,wedge_comp p ax xt at',wedge_comp p by' yt bt',m.right_dist g pr hb st at' bt' zt⟩

theorem wedge_mix_add (mix : wedge_mix Q e f a b x y z)
    (mix' : wedge_mix Q e f a b r s t)
    (xr : Plus Q e f x r u) (ys : Plus Q e f y s v) (zt : Plus Q e f z t w) :
    wedge_mix Q e f a b u v w := by
  obtain ⟨hb,m,g,pr⟩ := p.toPanel
  obtain ⟨_,_,ax,by',st⟩ := mix
  obtain ⟨_,_,ar,bs,st'⟩ := mix'
  obtain ⟨_,au⟩ := m.product_exists g pr (wedge_axes ax).1 xr.1
  obtain ⟨_,bv⟩ := m.product_exists g pr (wedge_axes by').1 ys.1
  exact ⟨_,_,au,bv,Interpolation.crossed p st st'
    (m.left_dist g pr hb xr ax ar au) (m.left_dist g pr hb ys by' bs bv) zt⟩

theorem wedge_mix_diff (mix : wedge_mix Q e f a b x y z)
    (mix' : wedge_mix Q e f a b r s t)
    (xr : Difference Q e f x r u) (ys : Difference Q e f y s v) (zt : Difference Q e f z t w) :
    wedge_mix Q e f a b u v w := by
  obtain ⟨_,ho⟩ := p.reflection.origin
  have m1 := mix
  have m2 := mix'
  obtain ⟨_,_,ax,by',_⟩ := mix
  obtain ⟨_,_,_,_,st⟩ := mix'
  obtain ⟨_,_,_,au,bv,uv⟩ := wedge_mix_total p (wedge_axes ax).1 (wedge_axes by').1
    ((p.moves.vertical ho).mpr xr).axes.2.1 ((p.moves.vertical ho).mpr ys).axes.2.1
  obtain ⟨_,sum⟩ := p.moves.sum_exists ho st.1 uv.1
  have m3 : wedge_mix Q e f a b u v _ := ⟨_,_,au,bv,uv⟩
  have eq := wedge_mix_single p (wedge_mix_add p m2 m3 xr ys sum) m1
  exact p.moves.cancel ho (eq ▸ sum) zt ▸ m3

#print axioms wedge_mix
#print axioms wedge_axes
#print axioms wedge_comp
#print axioms wedge_mix_single
#print axioms wedge_mix_total
#print axioms wedge_mix_mul
#print axioms wedge_mix_add
#print axioms wedge_mix_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
