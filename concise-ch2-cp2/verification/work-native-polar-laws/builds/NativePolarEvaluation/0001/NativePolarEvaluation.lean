import NativePolarPointGroup
import NativePolarEdge

/-! Regard each point as a test on the group of translations. Both
the tests and their argument admit rescaling using point drawings. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Pairing Grid Plus Times Conjugate AddPoint)
open NativeJointOperatorScalarsCore (PointGroup)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d k t : X} {G : PointGroup X}

structure PolarEvaluation (Q : X → X → Prop) (e f i : X) (G : PointGroup X) where
  moves : PencilMoves Q e f
  mirror : Reflection Q e f i
  project : Projection Q e f
  no_box : ¬ Box Q
  group : GridGroup Q e f G
  val : X → X → X
  reads : ∀ x k, Pairing Q e f x k (val x k)

namespace PolarEvaluation
variable (h : PolarEvaluation Q e f i G)
local notation "P" => h.val
local notation "O" => G.zero
local notation "m" => G.neg e
local notation "p" => h.moves
local notation "r" => h.mirror
local notation "s" => h.project
local notation "B" => h.no_box
local notation "g" => h.group
include h

theorem equal (hp : Pairing Q e f x k a) : P x k=a :=
  p.pairing_unique r s (h.reads x k) hp

theorem axis (x k : X) : Radial Q e (P x k) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := h.reads x k
  exact q.1

theorem add (u : Plus Q e f a b c) : G.add a b=c := by
  have h₁ := ((p.vertical g.zero).mpr u).axes
  have z := zero_axis (e:=e) g.zero
  exact ((g.2 _ _ _).mp ⟨_,_,_,_,_,_,p.on_axis h₁.1 g.zero,p.on_axis h₁.2.1 g.zero,
    u,p.plus_zero z g.zero,p.on_axis u.1 g.zero⟩).symm

theorem edge (x k : X) : Q x k ↔ P x k=m := by
  apply (p.edge_pairing r s B (h.reads x k)).trans
  constructor
  · rintro ⟨_,hz,hp⟩
    exact G.add_left_cancel ((h.add hp).trans (((g.1 _).mp hz).trans (G.add_neg e).symm))
  · intro eq
    obtain ⟨_,hs⟩ := p.sum_exists g.zero (.inl rfl) (h.axis x k)
    exact ⟨_,(g.1 _).mpr ((h.add hs).symm.trans (eq.symm ▸ G.add_neg e)),hs⟩

theorem add_four {a' b' u v w : X}
    (ab : Plus Q e f a b u) (cd : Plus Q e f c d v)
    (ac : Plus Q e f a c a') (bd : Plus Q e f b d b') (q : Plus Q e f a' b' w) :
    G.add u v=w := by
  rw [← h.add ab,← h.add cd,G.add_four,h.add ac,h.add bd,h.add q]

theorem plus_left (x y k : X) : P (G.add x y) k=G.add (P x k) (P y k) := by
  obtain ⟨_,_,_,_,_,_,_,_,gx,gk,hc,hd,ux,vx,sx⟩ := h.reads x k
  obtain ⟨_,_,_,_,_,_,_,_,gy,gk',hc',hd',uy,vy,sy⟩ := h.reads y k
  obtain ⟨rfl,rfl⟩ := p.point_labels r gk gk'
  obtain rfl := r.functional p.grid r.origin p.make hc hc'
  obtain rfl := r.functional p.grid r.origin p.make hd hd'
  obtain ⟨_,_,_,_,_,_,kx,ky,a',b',gz⟩ := g.sum x y
  obtain ⟨rfl,rfl⟩ := p.point_labels r gx kx
  obtain ⟨rfl,rfl⟩ := p.point_labels r gy ky
  obtain ⟨_,u⟩ := p.product_exists r s a'.1 hc.2.1
  obtain ⟨_,v⟩ := p.product_exists r s b'.1 hd.2.1
  obtain ⟨_,q⟩ := p.sum_exists g.zero (product_axis u) (product_axis v)
  exact (h.equal ⟨_,_,_,_,_,_,_,_,gz,gk,hc,hd,u,v,q⟩).trans (h.add_four sx sy
    (p.right_dist r s B a' ux uy u) (p.right_dist r s B b' vx vy v) q).symm

theorem plus_right (x y k : X) : P x (G.add y k)=G.add (P x y) (P x k) := by
  obtain ⟨_,_,_,_,_,_,_,_,gx,gy,hc,hd,ux,vx,sx⟩ := h.reads x y
  obtain ⟨_,_,_,_,_,_,_,_,gx',gk,hc',hd',uy,vy,sy⟩ := h.reads x k
  obtain ⟨rfl,rfl⟩ := p.point_labels r gx gx'
  obtain ⟨_,_,_,_,_,_,ky,kk,a',b',gz⟩ := g.sum y k
  obtain ⟨rfl,rfl⟩ := p.point_labels r gy ky
  obtain ⟨rfl,rfl⟩ := p.point_labels r gk kk
  obtain ⟨_,ca⟩ := p.conjugate_exists r a'.1
  obtain ⟨_,cb⟩ := p.conjugate_exists r b'.1
  obtain ⟨_,u⟩ := p.product_exists r s gx.1 ca.2.1
  obtain ⟨_,v⟩ := p.product_exists r s gx.2.1 cb.2.1
  obtain ⟨_,q⟩ := p.sum_exists g.zero (product_axis u) (product_axis v)
  exact (h.equal ⟨_,_,_,_,_,_,_,_,gx,gz,ca,cb,u,v,q⟩).trans (h.add_four sx sy
    (p.left_dist r s B ((p.conj_plus r hc hc' ca).mp a') ux uy u)
    (p.left_dist r s B ((p.conj_plus r hd hd' cb).mp b') vx vy v) q).symm

theorem left_scale (x : X) (ht : Radial Q e t) :
    ∃ z, ∀ k, Times Q e f t (P x k) (P z k) := by
  obtain ⟨_,_,gx⟩ := p.grid.cover x
  obtain ⟨_,ta⟩ := p.product_exists r s ht gx.1
  obtain ⟨_,tb⟩ := p.product_exists r s ht gx.2.1
  obtain ⟨z,gz⟩ := p.make _ _ (product_axis ta) (product_axis tb)
  refine ⟨z,fun k => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,kx,gk,hc,hd,ux,vx,sx⟩ := h.reads x k
  obtain ⟨rfl,rfl⟩ := p.point_labels r gx kx
  obtain ⟨_,u⟩ := p.product_exists r s gz.1 hc.2.1
  obtain ⟨_,v⟩ := p.product_exists r s gz.2.1 hd.2.1
  obtain ⟨_,tu⟩ := p.product_exists r s ht (product_axis ux)
  obtain ⟨_,tv⟩ := p.product_exists r s ht (product_axis vx)
  obtain ⟨_,w⟩ := p.product_exists r s ht sx.1
  have q := p.left_dist r s B sx tu tv w
  have eq := h.equal (x:=z) (k:=k) ⟨_,_,_,_,_,_,_,_,gz,gk,hc,hd,
    p.mul_assoc r s B ta ux u tu ▸ u,p.mul_assoc r s B tb vx v tv ▸ v,q⟩
  exact eq.symm ▸ w

theorem right_scale (k : X) (ht : Radial Q e t) :
    ∃ z, ∀ x, Times Q e f (P x k) t (P x z) := by
  obtain ⟨_,_,gk⟩ := p.grid.cover k
  obtain ⟨_,ca⟩ := p.conjugate_exists r gk.1
  obtain ⟨_,cb⟩ := p.conjugate_exists r gk.2.1
  obtain ⟨_,ta⟩ := p.product_exists r s ca.2.1 ht
  obtain ⟨_,tb⟩ := p.product_exists r s cb.2.1 ht
  obtain ⟨_,ua⟩ := p.conjugate_exists r (product_axis ta)
  obtain ⟨_,ub⟩ := p.conjugate_exists r (product_axis tb)
  obtain ⟨z,gz⟩ := p.make _ _ ua.2.1 ub.2.1
  refine ⟨z,fun x => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,gx,kk,hc,hd,ux,vx,sx⟩ := h.reads x k
  obtain ⟨rfl,rfl⟩ := p.point_labels r gk kk
  obtain rfl := r.functional p.grid r.origin p.make ca hc
  obtain rfl := r.functional p.grid r.origin p.make cb hd
  obtain ⟨_,u⟩ := p.product_exists r s gx.1 ua.1
  obtain ⟨_,v⟩ := p.product_exists r s gx.2.1 ub.1
  obtain ⟨_,tu⟩ := p.product_exists r s (product_axis ux) ht
  obtain ⟨_,tv⟩ := p.product_exists r s (product_axis vx) ht
  obtain ⟨_,w⟩ := p.product_exists r s sx.1 ht
  have q := p.right_dist r s B sx tu tv w
  have eq := h.equal (x:=x) (k:=z) ⟨_,_,_,_,_,_,_,_,gx,gz,p.conj_involutive r s B ua,
    p.conj_involutive r s B ub,(p.mul_assoc r s B ux ta tu u).symm ▸ u,
    (p.mul_assoc r s B vx tb tv v).symm ▸ v,q⟩
  exact eq.symm ▸ w

#print axioms plus_left
#print axioms plus_right
#print axioms left_scale
#print axioms right_scale
end PolarEvaluation
end Concise.NativeIncidenceDiagram
