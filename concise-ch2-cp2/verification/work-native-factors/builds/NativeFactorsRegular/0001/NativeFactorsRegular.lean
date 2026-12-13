import NativeFactorsAdjoint

/-! Pull an annihilating probe back across a regular deflection. A nonzero probe cannot vanish on both transported axes. -/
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

theorem deflection_kernel (g : Projective.form Q e true x y a)
    (n : ¬ Origin Q a) (d : Deflect Q e y x k o) : Origin Q k := by
  obtain ⟨b,xy,sum⟩ := g
  obtain ⟨v,sc⟩ := scale_full p xy.1 x
  obtain ⟨w,s⟩ := sum_full p x v
  have h : Deflect Q e x y x w := (deflect_iff p).mpr ⟨_,_,xy,sc,s⟩
  obtain ⟨_,rb,xk,_⟩ := pair_value p x k
  obtain ⟨_,m⟩ := p.product (add_scaled p sc s sum).1 rb
  have z := pair_unique p (deflection_pair p h d
    (scale_pairing_left p (add_scaled p sc s sum) xk m)) (pair_origin p x)
  have eq := cancel_factor p.incidence.rays n (z ▸ m) (p.times_zero_right (add_scaled p sc s sum).1)
  obtain ⟨_,_,kx,sy,add⟩ := (deflect_iff p).mp d
  obtain rfl := adjoint_unique p (pair_hermitian p (eq ▸ xk) kx) (adjoint_zero p)
  intro t hit
  obtain ⟨_,rt,kt,_⟩ := pair_value p k t
  obtain ⟨_,_,yt,_⟩ := pair_value p y t
  have ot := add_first p add kt (scale_pairing_left p sy yt (p.times_zero_left yt.1))
    ((Seed.moves p.incidence p.moves).plus_zero rt p.origin)
  exact p.origin t ((pair_hit p ot).mpr ((pair_hit p kt).mp hit))

theorem relay_silent (g : Projective.form Q e true x y a) (n : ¬ Origin Q a)
    (d : Deflect Q e y x k j) (r : Relay Q e x y w z) (nk : ¬ Origin Q k)
    (s : Same Q k o z) : Projective.pairing Q e w j o := by
  obtain ⟨_,_,h,t,v⟩ := r
  obtain ⟨_,_,_,only⟩ := form_value p true x y
  obtain rfl := (only _ (follow_form p t)).trans (only _ g).symm
  obtain ⟨_,m,mo,_,mu⟩ := ((point_scale p _ _ _).mpr v).resolve_left
    (fun b => n (b.1.symm ▸ p.origin))
  have silent := (m.compare nk mo mu).mpr s
  exact deflection_pair p h d (Reproduction.silent_pair p
    (fun t r b => p.origin _ ((silent t r).mpr b)))

theorem regular_rank (g : Projective.form Q e true x y a) (n : ¬ Origin Q a)
    (l : Relay Q e x y e u) (r : Relay Q e x y f v) : ¬ RankDrop Q o u v := by
  rintro ⟨k,nk,s,t⟩
  obtain ⟨_,_,kx,_⟩ := pair_value p k x
  obtain ⟨c,sc⟩ := scale_full p kx.1 y
  obtain ⟨j,b⟩ := sum_full p k c
  have d : Deflect Q e y x k j := (deflect_iff p).mpr ⟨_,_,kx,sc,b⟩
  obtain rfl := p.pin (null_basis p (relay_silent p g n d l nk s) (relay_silent p g n d r nk t))
  exact nk (deflection_kernel p g n d)

#print axioms deflection_kernel
#print axioms relay_silent
#print axioms regular_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
