import NativePolarTransportForm
import NativePolarTransportReciprocal

/-! The first nonzero coordinate normalizes the probe to a unit column. Dilation transports its adjoint reading to a vertical point. The zero column uses the second reading directly. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable (p : Spine Q e f o)
include p

theorem evaluate_column (h : Grid Q e f c d v) (nc : ¬ Origin Q c)
    (cz : Times Q e f c z d) (az : Adjoint Q e f z k) : Same Q v k f := by
  obtain ⟨l,j,gl,gj,r⟩ := cz
  obtain ⟨_,a,ga,same⟩ := az
  have nz := live_nonzero p (p.live_grid h (fun q => nc q.1))
  have na := live_nonzero p (p.live_grid ga (fun q => p.unit q.1))
  have nj := live_nonzero p (p.live_grid gj (fun q => p.unit q.1))
  have sj := (p.aligned_probe na nj ⟨a,.inl rfl,p.labels ga gj⟩ k f).mp same
  exact (p.aligned_probe nj nz ⟨l,r,p.labels gl h⟩ k f).mp sj

theorem evaluate_vertical (h : Grid Q e f c d v) (nc : ¬ Origin Q c)
    (cc : Adjoint Q e f c r) (dd : Adjoint Q e f d s) (n : Times Q e f y s t) :
    ∃ z b, Times Q e f z r t ∧ Grid Q e f o y b ∧ Same Q v z b := by
  obtain ⟨d',rd,cd,_⟩ := p.divide_left h.1 nc h.2.1
  obtain ⟨k,ak⟩ := adjoint_exists p rd
  obtain ⟨_,kr⟩ := p.product ak.1 cc.1
  obtain rfl := adjoint_unique p (cc.product p ak cd kr) dd
  have same := evaluate_column p h nc cd ak
  have nv := live_nonzero p (p.live_grid h (fun q => nc q.1))
  obtain ⟨_,m,me⟩ := p.moves.dilations y (product_axes n).1
  obtain ⟨z,mz⟩ := m.total k
  obtain ⟨b,mb⟩ := m.total f
  have yk := p.incidence.product p.moves m me ak.1 mz
  exact ⟨z,b,p.associate yk kr n,p.incidence.image p.origin m me mb,
    m.compatible nv same mz mb⟩

theorem evaluate_form (g : Grid Q e f x y u) (h : Grid Q e f c d v)
    (cc : Adjoint Q e f c r) (dd : Adjoint Q e f d s) (m : Times Q e f x r l)
    (n : Times Q e f y s t) (sum : Plus Q e f l t w) : Q u v ↔ Q e w := by
  have q := Seed.moves p.incidence p.moves
  have symm {a b : X} : Q a b ↔ Q b a := ⟨p.symmetric,p.symmetric⟩
  rcases p.split h.1 with hc|nc
  · obtain rfl := p.pin hc
    obtain rfl := adjoint_unique p cc (adjoint_zero p)
    obtain rfl := p.incidence.rays.single m (p.times_zero_right g.1)
    obtain rfl := p.incidence.single p.moves sum
      (q.commute p.origin (q.plus_zero (product_axis n) p.origin))
    exact (p.incidence.test p.moves p.origin g h).trans (symm.trans ((dd.reverse p).at_unit p n))
  have nv := live_nonzero p (p.live_grid h (fun t => nc t.1))
  obtain ⟨z,b,zr,gb,same⟩ := evaluate_vertical p h nc cc dd n
  obtain ⟨j,add⟩ := q.sum_exists p.origin g.1 (product_axes zr).1
  obtain ⟨_,jr⟩ := p.product add.1 cc.1
  obtain rfl := p.incidence.single p.moves (p.right_dist add m zr jr) sum
  exact (form_combine p g nv gb same add).trans ((form_hit p h add.1).symm.trans
    (symm.trans ((cc.reverse p).at_unit p jr)))

#print axioms evaluate_column
#print axioms evaluate_vertical
#print axioms evaluate_form
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
