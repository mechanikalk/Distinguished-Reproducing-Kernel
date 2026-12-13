import NativePairedActionsBase
import NativePairedActionsPair

/-! Scale the rows by a nonzero first coordinate and the columns by the adjoint of its inverse. The original pairing and every label are unchanged. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop} {M N : X → X → Prop}

theorem make_action (d : Datum K e f o)
    (m : Generation.Parallel (KernelEdges K) M) (n : Generation.Parallel (KernelEdges K) N)
    (mo : M o o) (no : N o o) (ma : M e a) (nb : N e b)
    (adj : Adjoint (KernelEdges K) e f b k) (ak : Times (KernelEdges K) e f a k e) :
    Action K o M N := by
  obtain ⟨p,_,c,g⟩ := datum_iff.mp d
  refine ⟨m,n,mo,no,?_⟩
  intro x y u v mx ny
  obtain ⟨t,rt,h,_⟩ := pair_value p x y
  obtain ⟨_,at'⟩ := p.product (product_axes ak).1 rt
  have rk := p.associate (c at') ak (p.unit_right rt)
  have j := pair_move p m n mo no ma nb adj mx ny h at' rk
  exact dual_probes p true g x y u v ((probe_equal p h j).mpr rfl)

theorem datum_reach (d : Datum K e f o) : Reach K e o := by
  intro a ra na
  have p := d.spine
  obtain ⟨k,rk,ak,_⟩ := p.divide_left ra na (.inl rfl)
  have nk : ¬ Origin (KernelEdges K) k := by
    intro zero
    obtain rfl := p.pin zero
    exact p.unit ((p.incidence.rays.single (p.times_zero_right ra) ak) ▸ p.origin)
  obtain ⟨b,adj⟩ := adjoint_exists p rk
  obtain ⟨M,_,m,hm,mo,ma⟩ := p.scale a ra na
  obtain ⟨N,_,n,hn,no,nb⟩ := p.scale b adj.1 (adj.live p nk)
  obtain rfl := p.pin hm
  obtain rfl := p.pin hn
  refine ⟨M,N,make_action d m n mo no ma nb (adj.reverse p) ak,ma,?_⟩
  intro z mz
  have za := (m.compare p.unit mz ma).mp ident
  exact (p.local_spine.unique ra na (p.local_spine.image m mo mz) za).symm

#print axioms make_action
#print axioms datum_reach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
