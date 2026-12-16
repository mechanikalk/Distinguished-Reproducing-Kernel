import NativeProjectiveBalanceRules

/-! A single correspondence reverses every move on the active axis.
Its values are forced by the moves out of the unit. In particular
single-valuedness follows already from the reversal law. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open PencilMoves (product_axis cancel_factor)
variable {X : Type} {K : X → X → X → Prop} {e f o x y u v : X} {R : X → X → Prop}

def Reverses (K : X → X → X → Prop) (e o : X) (R : X → X → Prop) :=
  let A := Active (KernelEdges K) e
  R e e ∧ (∀ x, A x → ∃ u, A u ∧ R x u) ∧
    ∀ a x y u v, A x → A y → A u → A v → R x u → R y v →
      Move K e o a x y → Move K e o a v u

def Reversal (K : X → X → X → Prop) (e o : X) :=
  let A := Active (KernelEdges K) e
  ∃ R, Reverses K e o R ∧ ∀ x u v, A x → A u → A v → R x u → R x v → u=v

variable (d : Frame K e f o)
include d

theorem Reverses.graph (r : Reverses K e o R)
    (hx : Active (KernelEdges K) e x) (hu : Active (KernelEdges K) e u) :
    R x u ↔ Move K e o x u e := by
  have he : Active (KernelEdges K) e e := ⟨.inl rfl,d.unit⟩
  have g := (d.times hx he.1).mpr (d.spine.unit_right hx.1)
  have back {w} (hw : Active (KernelEdges K) e w) (a : R x w) :=
    r.2.2 x e x e w he hx he hw r.1 a g
  refine ⟨back hu,fun h => ?_⟩
  obtain ⟨w,hw,rw⟩ := r.2.1 x hx
  have eq := cancel_factor d.spine.incidence.rays hx.2
    ((d.times hx hw.1).mp (back hw rw)) ((d.times hx hu.1).mp h)
  exact eq ▸ rw

theorem Reverses.single (r : Reverses K e o R)
    (hx : Active (KernelEdges K) e x) (hu : Active (KernelEdges K) e u)
    (hv : Active (KernelEdges K) e v) (a : R x u) (b : R x v) : u=v :=
  cancel_factor d.spine.incidence.rays hx.2
    ((d.times hx hu.1).mp ((r.graph d hx hu).mp a))
    ((d.times hx hv.1).mp ((r.graph d hx hv).mp b))

theorem Reverses.abelian (r : Reverses K e o R) : Abelian (KernelEdges K) e f := by
  have p := d.spine
  intro a x y ax
  obtain ⟨ra,rx⟩ := product_axes ax
  rcases p.split ra with za|na
  · obtain rfl := p.pin za
    obtain rfl := p.incidence.rays.single ax (p.times_zero_left rx)
    exact p.times_zero_right rx
  rcases p.split rx with zx|nx
  · obtain rfl := p.pin zx
    obtain rfl := p.incidence.rays.single ax (p.times_zero_right ra)
    exact p.times_zero_left ra
  have ha : Active (KernelEdges K) e a := ⟨ra,na⟩
  have hx : Active (KernelEdges K) e x := ⟨rx,nx⟩
  have hy : Active (KernelEdges K) e y := ⟨product_axis ax,p.product_nonzero na nx ax⟩
  obtain ⟨u,hu,ru⟩ := r.2.1 x hx
  obtain ⟨v,hv,rv⟩ := r.2.1 y hy
  have xu := (d.times hx hu.1).mp ((r.graph d hx hu).mp ru)
  have yv := (d.times hy hv.1).mp ((r.graph d hy hv).mp rv)
  have av := (d.times ha hv.1).mp
    (r.2.2 a x y u v hx hy hu hv ru rv ((d.times ha rx).mpr ax))
  obtain ⟨_,xa⟩ := p.product rx ra
  exact p.cancel_right hv.2 (p.associate xa av xu) yv ▸ xa

theorem reversal_iff : Reversal K e o ↔ Abelian (KernelEdges K) e f := by
  refine ⟨fun ⟨_,r,_⟩ => r.abelian d,fun comm => ?_⟩
  let R := fun x u => Move K e o x u e
  suffices r : Reverses K e o R from ⟨R,r,fun _ _ _ => r.single d⟩
  refine ⟨stay K e o e,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,xu,_⟩ := d.reciprocal hx
    exact ⟨u,hu,(d.times hx hu.1).mpr (d.apply_iff.mp xu)⟩
  · intro a x y u v hx hy hu hv ru rv m
    have ha := d.active m
    have xu := (d.times hx hu.1).mp ru
    have yv := (d.times hy hv.1).mp rv
    have yu := d.spine.inverse_undo_right xu ((d.times ha hx.1).mp m)
    exact (d.times ha hv.1).mpr (comm (d.spine.inverse_undo (comm yv) yu))

#print axioms Reverses
#print axioms Reversal
#print axioms Reverses.graph
#print axioms Reverses.single
#print axioms Reverses.abelian
#print axioms reversal_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
