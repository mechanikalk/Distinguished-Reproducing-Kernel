import ReturnDirectionBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}

theorem dr_origin (p : dr_pair K M N) (mx : M x u) :
    Origin (Links K) x ↔ Origin (Links K) u := by
  constructor
  · intro hx v hit
    obtain ⟨y,ny⟩ := p.2.1.2 v
    exact hx _ ((dr_edge p mx ny).mpr hit)
  intro hu y h
  obtain ⟨_,ny⟩ := p.2.1.1 y
  exact hu _ ((dr_edge p mx ny).mp h)

/-- A direction can be transported even before assuming the table
    returns. One chooses the name relative to the existing base. -/
theorem dr_lift (p : dr_pair K M N) (mx : M x u) (h : Radial (Links K) x y) :
    ∃ v, M y v ∧ Radial (Links K) u v := by
  rcases h with rfl|no
  · exact ⟨_,mx,.inl rfl⟩
  obtain ⟨v,my⟩ := p.1.1 y
  refine ⟨v,my,.inr ?_⟩
  rintro ⟨w,uw,vw⟩
  obtain ⟨z,nz⟩ := p.2.1.2 w
  exact no ⟨z,(dr_edge p mx nz).mpr uw,(dr_edge p my nz).mpr vw⟩

theorem dr_same (p : dr_pair K M N) (nk : N k l) (mx : M x u) (my : M y v)
    (h : Same (Links K) k x y) : Same (Links K) l u v := by
  intro w hw
  obtain ⟨z,nz,rz⟩ := dr_lift (dr_reverse (dr_inv p)) nk hw
  exact (dr_edge p mx nz).symm.trans ((h _ rz).trans (dr_edge p my nz))

/-- The two legs have different roles. Projections of points
    carried by M are compared on axes carried by N. -/
theorem dr_probe (p : dr_pair K M N) (h : ProbeSum (Links K) L) :
    ProbeSum (Links K) (fun u v w => ∃ x y z, M x u ∧ M y v ∧ M z w ∧ L x y z) := by
  constructor
  · intro u v
    obtain ⟨x,dx⟩ := p.1.2 u
    obtain ⟨y,dy⟩ := p.1.2 v
    obtain ⟨z,k⟩ := h.total x y
    obtain ⟨w,dz⟩ := p.1.1 z
    exact ⟨w,x,y,z,dx,dy,dz,k⟩
  · intro a ha u
    obtain ⟨o,m⟩ := p.1.2 a
    obtain ⟨x,k⟩ := p.1.2 u
    obtain ⟨l,r⟩ := h.zero ((dr_origin p m).mpr ha) x
    exact ⟨⟨o,x,x,m,k,k,l⟩,x,o,x,k,m,k,r⟩
  · rintro k _ _ _ _ _ _ nk s t ⟨_,_,_,dx,dy,dz,l⟩ ⟨_,_,_,du,dv,dw,r⟩
    obtain ⟨_,a⟩ := p.2.1.2 k
    exact dr_same p a dz dw (h.compatible (fun ho => nk ((dr_origin (dr_reverse p) a).mp ho))
      (dr_same (dr_inv p) a dx du s) (dr_same (dr_inv p) a dy dv t) l r)

theorem dr_add (p : dr_pair K M N) (mx : M x u) (my : M y v) (mz : M z w)
    (h : IntrinsicSum (Links K) x y z) : IntrinsicSum (Links K) u v w := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,dr_probe p a,x,y,z,mx,my,mz,b⟩

#print axioms dr_origin
#print axioms dr_lift
#print axioms dr_same
#print axioms dr_probe
#print axioms dr_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
