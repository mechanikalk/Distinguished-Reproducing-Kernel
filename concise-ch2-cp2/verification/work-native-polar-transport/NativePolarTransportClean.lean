import NativePolarTransportAdd

/-! Vanishing of the diagonal form would make a live column silent on
its own ray. This excludes cancellation of two nonzero norms before
imposing commutativity, reflection, or a normalized edge. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Same)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x y u v r s z : X}

theorem first_zero (p : Spine Q e f o) (hx : Adjoint Q e f x u) (hy : Adjoint Q e f y v)
    (m : Times Q e f x u r) (n : Times Q e f y v s) (sum : Plus Q e f r s o) :
    Origin Q x := by
  intro b hit
  have nx : ¬ Origin Q x := fun h => h _ hit
  obtain ⟨k,gk⟩ := p.incidence.make p.moves hx.radial hy.radial
  have live := p.live_grid gk (fun h => nx h.1)
  apply p.own_probe (live_nonzero p live)
  intro t rt
  refine ⟨fun h => (p.origin _ h).elim,fun kt => ?_⟩
  obtain ⟨_,_,gt⟩ := p.cover t
  obtain ⟨l,rl,lx,_⟩ := p.divide_right hx.radial nx gt.1
  obtain ⟨_,d,dl⟩ := p.moves.dilations l rl
  obtain ⟨w,dw⟩ := d.total k
  obtain ⟨_,_,gw⟩ := p.cover w
  obtain ⟨lx',ly⟩ := p.incidence.products p.moves d dl dw gk gw
  obtain rfl := p.incidence.rays.single lx lx'
  have rows := p.slice_unique live (fun _ => Iff.rfl) rt (d.ray dw)
    (link (flip gt.2.2.1) gw.2.2.1)
  obtain ⟨_,lr⟩ := p.product rl (product_axis m)
  obtain ⟨_,ls⟩ := p.product rl (product_axis n)
  have eq := evaluate_form p gw gk hx hy (p.associate lx' m lr) (p.associate ly n ls)
    (p.left_dist sum lr ls (p.times_zero_right rl))
  exact (p.origin e (p.symmetric (eq.mp ((rows k).mp (p.symmetric kt))))).elim

theorem anisotropic (p : Spine Q e f o) (hx : Adjoint Q e f x u) (hy : Adjoint Q e f y v)
    (m : Times Q e f x u r) (n : Times Q e f y v s) (sum : Plus Q e f r s z)
    (zero : Origin Q z) : Origin Q x ∧ Origin Q y := by
  obtain rfl := p.pin zero
  have rev := (Seed.moves p.incidence p.moves).commute p.origin sum
  exact ⟨first_zero p hx hy m n sum,first_zero p hy hx n m rev⟩

theorem clean (p : Spine Q e f o) (a : Generation.Anchor Q e) (x : X) : ¬ Q x x := by
  intro hit
  obtain ⟨_,y,g,xy,ry⟩ := p.orbits.transitive x
  obtain ⟨_,hy⟩ := adjoint_exists p ry
  obtain ⟨_,n,_,hz,sum⟩ := ((adjoint_conjugate p a hy).2.2 _ ry).mp ((g.edge xy xy).mp hit)
  exact p.unit (anisotropic p (adjoint_unit p) hy (p.unit_left (.inl rfl)) n sum hz).1

#print axioms first_zero
#print axioms anisotropic
#print axioms clean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
