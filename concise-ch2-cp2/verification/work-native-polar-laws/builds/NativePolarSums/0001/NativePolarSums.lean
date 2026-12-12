import NativeLocalSolution

/-! Scale an arbitrary addition step to the unit step. Stability of
equality on the radial lets each proof derive the nonzero divisor
from a proposed failure of the result. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i a b c d x y z u v w : X}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
variable (hb : ∀ {x y z a b c d : X}, Times Q e f x y a → Times Q e f y z b →
    Times Q e f a z c → Times Q e f x b d → c=d)
include p r pr hb

/-- For a nonzero second summand write a = b·t. The shear sends
b·t to b·(t+1), and does the same for (x·b)·t. -/
theorem left_dist (hs : Plus Q e f a b c) (ha : Times Q e f x a u)
    (hb' : Times Q e f x b v) (hc : Times Q e f x c w) : Plus Q e f u v w := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨k,hk⟩ := p.sum_exists ho (product_axis ha) (product_axis hb')
  suffices k=w from this ▸ hk
  apply p.axis_stable r hk.1 (product_axis hc)
  intro diff
  have h := ((p.vertical ho).mpr hs).axes
  have nz : ¬ Origin Q b := by
    intro zero
    have zv : Origin Q v := fun j hit =>
      (p.factors_nonzero r pr hb' (fun hv => hv j hit)).2 zero
    have ca := p.single ho hs (p.plus_zero h.1 zero)
    exact diff ((p.single ho hk (p.plus_zero (product_axis ha) zv)).trans
      ((p.full_rays r pr).single ha (ca ▸ hc)))
  obtain ⟨t,rt,bt,_⟩ := p.divide pr h.2.1 nz h.1
  obtain ⟨j,hj⟩ := p.sum_exists ho rt (.inl rfl)
  obtain ⟨m,hm⟩ := p.product_exists r pr (product_axis hb') rt
  have vt : Times Q e f v t u := (hb hb' bt hm ha) ▸ hm
  have bj := p.transport_ray ho hj (p.commute ho hs) bt
  have vj := p.transport_ray ho hj (p.commute ho hk) vt
  exact diff (hb hb' bj vj hc)

/-- Divide both initial summands by z and use the unit translation
on their sum. Distributivity transports the result back to the axis. -/
theorem add_assoc (hxy : Plus Q e f x y a) (hyz : Plus Q e f y z b)
    (h1 : Plus Q e f a z c) (h2 : Plus Q e f x b d) : c=d := by
  obtain ⟨_,ho⟩ := r.origin
  apply p.axis_stable r h1.1 h2.1
  intro diff
  have h := ((p.vertical ho).mpr hxy).axes
  have nz : ¬ Origin Q z := by
    intro zero
    have by' := p.single ho hyz (p.plus_zero h.2.1 zero)
    exact diff ((p.single ho h1 (p.plus_zero hxy.1 zero)).trans (p.single ho hxy (by' ▸ h2)))
  have rz := ((p.vertical ho).mpr hyz).axes.2.1
  obtain ⟨u,ru,zu,_⟩ := p.divide pr rz nz h.1
  obtain ⟨v,rv,zv,_⟩ := p.divide pr rz nz h.2.1
  obtain ⟨m,hm⟩ := p.sum_exists ho ru rv
  obtain ⟨n,hn⟩ := p.sum_exists ho rv (.inl rfl)
  obtain ⟨k,hk⟩ := p.sum_exists ho hm.1 (.inl rfl)
  obtain ⟨w,hw⟩ := p.product_exists r pr rz hm.1
  have wa := p.single ho (p.left_dist r pr hb hm zu zv hw) hxy
  have zm : Times Q e f z m a := wa ▸ hw
  have zn := p.transport_ray ho hn (p.commute ho hyz) zv
  have zk := p.transport_ray ho hk (p.commute ho h1) zm
  exact diff (p.single ho (p.left_dist r pr hb (p.transport ho hm hn hk) zu zn zk) h2)

#print axioms left_dist
#print axioms add_assoc
end Concise.NativeIncidenceDiagram.PencilMoves
