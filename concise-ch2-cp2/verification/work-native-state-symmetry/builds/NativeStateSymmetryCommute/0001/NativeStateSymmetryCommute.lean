import NativeStateSymmetryAxial
import NativeStateSymmetryMovement

/-! Commutation of parallel motions fixing the origin is an unmarked
incidence condition. The conclusion compares rows, so it passes through
bridges with many representatives of the same row. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q P D : X → X → Prop} {e f o : X}

def Commute (Q : X → X → Prop) :=
  ∀ o, Origin Q o → ∀ M N, Generation.Parallel Q M → Generation.Parallel Q N →
    M o o → N o o → ∀ x a b u v, M x a → N x b → M b u → N a v → SameRow Q u v

theorem commute_iff (p : Spine Q e f o) : Commute Q ↔ Polar.Central Q e o := by
  constructor
  · intro h M N m n mo no a b u v ma nb mu nv
    have rv := p.parallel_axis n no (p.parallel_axis m mo (.inl rfl) ma) nv
    exact p.axis rv (h o p.origin M N m n mo no e a b u v ma nb mu nv)
  · intro c t ht M N m n mo no x a b u v ma nb mu nv
    obtain rfl := p.pin ht
    obtain ⟨_,k,d,dx,rk⟩ := p.orbits.transitive x
    have pt := p.bridge_pin d
    obtain ⟨i,da⟩ := d.left a
    obtain ⟨j,db⟩ := d.left b
    obtain ⟨y,du⟩ := d.left u
    obtain ⟨z,dv⟩ := d.left v
    have eq := axial_central p c rk _ _ (transport_parallel d m) (transport_parallel d n)
      ⟨_,_,pt,mo,pt⟩ ⟨_,_,pt,no,pt⟩ i j y z
      ⟨x,a,dx,ma,da⟩ ⟨x,b,dx,nb,db⟩ ⟨b,u,db,mu,du⟩ ⟨a,v,da,nv,dv⟩
    exact d.flip.same_row (x:=z) (eq ▸ du) dv

theorem commute_abelian (p : Spine Q e f o) : Commute Q ↔ Abelian Q e f :=
  (commute_iff p).trans (central_iff p)

theorem commute_presents (p : Spine Q e f o) : Presents Q e f o ↔ Anchor Q e ∧ Commute Q :=
  presentation_iff.trans ⟨fun h => ⟨h.2.1,(commute_iff p).mpr h.2.2⟩,
    fun h => ⟨p,h.1,(commute_iff p).mp h.2⟩⟩

theorem Commute.push (h : Commute Q) (d : Bridge Q P D) : Commute P := by
  intro t ht M N m n mo no x a b u v ma nb mu nv
  obtain ⟨j,dj⟩ := d.right t
  obtain ⟨k,dx⟩ := d.right x
  obtain ⟨l,da⟩ := d.right a
  obtain ⟨r,db⟩ := d.right b
  obtain ⟨y,du⟩ := d.right u
  obtain ⟨z,dv⟩ := d.right v
  have row := h j ((d.origin dj).mpr ht) _ _ (transport_parallel d.flip m) (transport_parallel d.flip n)
    ⟨t,t,dj,mo,dj⟩ ⟨t,t,dj,no,dj⟩ k l r y z
    ⟨x,a,dx,ma,da⟩ ⟨x,b,dx,nb,db⟩ ⟨b,u,db,mu,du⟩ ⟨a,v,da,nv,dv⟩
  intro w
  obtain ⟨s,ds⟩ := d.right w
  exact (d.edge du ds).symm.trans ((row s).trans (d.edge dv ds))

theorem commute_bridge (d : Bridge Q P D) : Commute Q ↔ Commute P :=
  ⟨fun h => h.push d,fun h => h.push d.flip⟩

#print axioms Commute
#print axioms commute_iff
#print axioms commute_abelian
#print axioms commute_presents
#print axioms Commute.push
#print axioms commute_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
