import NativeProjectiveBalanceDual

/-! An inhabited unit row singles out a level of the pairing on its axis.
Choose the second motion to return this level to itself in the order
of the two factors, without assuming a normalized level. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open NativeIncidencePlane (Origin Radial)
open PencilMoves (product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f o a : X}
variable (p : Spine Q e f o)
include p

theorem unit_level (edge : ∃ x, Q e x) :
    ∃ w, Radial Q e w ∧ ¬ Origin Q w ∧ ∀ t, Radial Q e t → (Q e t ↔ t=w) := by
  obtain ⟨x,h⟩ := edge
  obtain ⟨w,r,s⟩ := p.read x
  have we := (s e (.inl rfl)).mpr (p.symmetric h)
  have n : ¬ Origin Q w := fun g => g e we
  refine ⟨w,r,n,fun t rt => ⟨fun hit => ?_,fun eq => eq.symm ▸ p.symmetric we⟩⟩
  exact ((p.pencil r n t).mpr rt).elim Eq.symm
    (fun g => (g ⟨e,we,p.symmetric hit⟩).elim)

theorem scale_pair (edge : ∃ x, Q e x) (ra : Radial Q e a) (na : ¬ Origin Q a) :
    ∃ M N, Generation.Parallel Q M ∧ Generation.Parallel Q N ∧
      M o o ∧ N o o ∧ M e a ∧ ∀ x y u v, M x u → N y v → (Q x y ↔ Q u v) := by
  obtain ⟨w,rw,nw,level⟩ := unit_level p edge
  obtain ⟨l,aw⟩ := p.product ra rw
  obtain ⟨k,rk,lk,_⟩ := p.divide_left (product_axis aw) (p.product_nonzero na nw aw) rw
  have nk : ¬ Origin Q k := by
    intro h
    obtain rfl := p.pin h
    exact nw (p.incidence.rays.single (p.times_zero_right (product_axis aw)) lk ▸ p.origin)
  obtain ⟨b,adj⟩ := adjoint_exists p rk
  obtain ⟨M,_,m,xo,fix,ma⟩ := p.scale a ra na
  obtain ⟨N,_,n,yo,stay,nb⟩ := p.scale b adj.1 (adj.live p nk)
  have mo : M o o := p.pin xo ▸ fix
  have no : N o o := p.pin yo ▸ stay
  refine ⟨M,N,m,n,mo,no,ma,?_⟩
  intro x y u v mx ny
  obtain ⟨t,rt,g,_⟩ := pair_value p x y
  obtain ⟨r,at'⟩ := p.product ra rt
  obtain ⟨z,rz⟩ := p.product (product_axis at') rk
  have j := pair_move p m n mo no ma nb (adj.reverse p) mx ny g at' rz
  apply ((pair_hit p g).trans (level t rt)).trans
  apply Iff.trans _ ((pair_hit p j).trans (level z j.1)).symm
  constructor
  · intro eq
    have rl := p.incidence.rays.single (eq ▸ at') aw
    exact p.incidence.rays.single (rl ▸ rz) lk
  · intro eq
    have rl := p.cancel_right nk (eq ▸ rz) lk
    exact cancel_factor p.incidence.rays na (rl ▸ at') aw

theorem scale_pair_weak (ra : Radial Q e a) (na : ¬ Origin Q a) :
    ¬ ¬ ∃ M N, Generation.Parallel Q M ∧ Generation.Parallel Q N ∧
      M o o ∧ N o o ∧ M e a ∧ ∀ x y u v, M x u → N y v → (Q x y ↔ Q u v) :=
  fun miss => p.unit (fun x h => miss (scale_pair p ⟨x,h⟩ ra na))

#print axioms unit_level
#print axioms scale_pair
#print axioms scale_pair_weak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
