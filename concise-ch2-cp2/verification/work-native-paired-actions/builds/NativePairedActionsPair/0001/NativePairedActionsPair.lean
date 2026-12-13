import NativeTableResponseDual

/-! A parallel motion through the origin scales the first argument on
the left. Reversing the pairing puts the adjoint of the second motion
on the right. The two factors stay in order throughout. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Generation
open NativeIncidencePlane (Times)
open PencilMoves (product_axis)
variable {X : Type} {Q M N : X → X → Prop} {e f o x y a b u v t r z k : X}
variable (p : Spine Q e f o)
include p

theorem move_scale (m : Generation.Parallel Q M) (mo : M o o)
    (ma : M e a) (mx : M x u) : ProjectiveScale Q e a x u := by
  have h : ShiftFrame Q e f := ⟨p.frame,p.moves.shifts⟩
  have c : ColumnMap Q e f M := by
    refine ⟨m.total,⟨o,p.origin,mo⟩,?_⟩
    intro k _ _ _ _ col s l r
    have nk := col.elim (fun eq => eq.symm ▸ p.upright) h.column_nonzero
    exact (m.compare nk l r).mp s
  have ra := p.parallel_axis m mo (.inl rfl) ma
  obtain ⟨w,rw,s⟩ := h.radial_image p.sweep c mx
  exact ⟨ra,_,w,h.dilation p.sweep c,⟨ra,a,ma,fun _ => Iff.rfl⟩,
    ⟨rw,u,mx,s⟩,fun j => (s j).symm⟩

theorem pair_left (m : Generation.Parallel Q M) (mo : M o o) (ma : M e a) (mx : M x u)
    (g : Projective.pairing Q e x y t) (at' : Times Q e f a t r) :
    Projective.pairing Q e u y r := by
  obtain ⟨ra,_,_,_,_,gx,ac,ad,gu⟩ :=
    (p.incidence.projective_scale p.moves _ _ _).mp (move_scale p m mo ma mx)
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,j⟩ := adjoint_exists p gy.1
  obtain ⟨_,l⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,cj⟩ := p.product gx.1 j.1
  obtain ⟨_,dl⟩ := p.product gx.2.1 l.1
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis cj) (product_axis dl)
  obtain rfl := pair_unique p (pair_grid p gx gy j l cj dl s) g
  obtain ⟨_,acj⟩ := p.product ra (product_axis cj)
  obtain ⟨_,adl⟩ := p.product ra (product_axis dl)
  exact pair_grid p gu gy j l (p.associate ac cj acj) (p.associate ad dl adl)
    (p.left_dist s acj adl at')

theorem pair_right (n : Generation.Parallel Q N) (no : N o o) (nb : N e b)
    (adj : Adjoint Q e f b k) (ny : N y v) (g : Projective.pairing Q e u y r)
    (rk : Times Q e f r k z) : Projective.pairing Q e u v z := by
  obtain ⟨_,rs,yu,_⟩ := pair_value p y u
  obtain ⟨_,bs⟩ := p.product adj.radial rs
  have vu := pair_left p n no nb ny yu bs
  have j := adj.product p (pair_hermitian p yu g) bs rk
  obtain ⟨_,_,uv,_⟩ := pair_value p u v
  exact adjoint_unique p (pair_hermitian p vu uv) j ▸ uv

theorem pair_move (m : Generation.Parallel Q M) (n : Generation.Parallel Q N)
    (mo : M o o) (no : N o o) (ma : M e a) (nb : N e b)
    (adj : Adjoint Q e f b k) (mx : M x u) (ny : N y v)
    (g : Projective.pairing Q e x y t) (at' : Times Q e f a t r)
    (rk : Times Q e f r k z) : Projective.pairing Q e u v z :=
  pair_right p n no nb adj ny (pair_left p m mo ma mx g at') rk

#print axioms move_scale
#print axioms pair_left
#print axioms pair_right
#print axioms pair_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
