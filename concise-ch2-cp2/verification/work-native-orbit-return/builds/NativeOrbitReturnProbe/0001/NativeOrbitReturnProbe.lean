import NativeOrbitReturnActions

/-! A simultaneous change can be tested against all paired changes of the second argument. The tests recover incidence, propagate fixed rows and preserve joint entries. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Radial)

variable {X : Type} {K : X → X → X → Prop}
variable {e f o x y t u v a z k j : X}
variable {M N D : X → X → Prop}

def Coupled (K : X → X → X → Prop) (D : X → X → Prop) :=
  (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
    ∀ {x y u v}, D x u → D y v → ∀ M N, LinkedPair K M N →
      (ProbeHit (Links K) M x y ↔ ProbeHit (Links K) M u v)

def RawSwap (K : X → X → X → Prop) (e f : X) :=
  ∃ D, Coupled K D ∧ D e f ∧ D f e

theorem Coupled.bridge (c : Coupled K D) : Bridge (Links K) (Links K) D := by
  have l : LineMotion (Links K) Eq :=
    ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  have m : LinkedPair K Eq Eq :=
    ⟨l,l,by rintro _ _ _ _ rfl rfl _; exact ⟨Iff.rfl,Iff.rfl⟩⟩
  have read (x y : X) : ProbeHit (Links K) Eq x y ↔ Links K x y :=
    ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩
  exact ⟨c.1,c.2.1,fun xu yv =>
    (read _ _).symm.trans ((c.2.2 xu yv _ _ m).trans (read _ _))⟩

theorem LinkedPair.probe_row (m : LinkedPair K M N) (yt : M y t) (row : SameRow (Links K) y z) :
    ProbeHit (Links K) M x z ↔ Links K x t := by
  obtain ⟨k,kx⟩ := m.2.1.2.1 x
  have eq : Links K k y ↔ Links K k z :=
    ⟨fun h => links_swap ((row k).mp (links_swap h)),fun h => links_swap ((row k).mpr (links_swap h))⟩
  constructor
  · rintro ⟨_,zw,h⟩
    exact (m.swap.link kx yt).mp (eq.mpr ((m.swap.link kx zw).mpr h))
  intro h
  obtain ⟨_,zw⟩ := m.1.1 z
  exact ⟨_,zw,(m.swap.link kx zw).mp (eq.mp ((m.swap.link kx yt).mpr h))⟩

theorem Coupled.stable (c : Coupled K D) (kj : D k j) (row : SameRow (Links K) k j)
    (p : Partner K k x) (xy : D x y) : SameRow (Links K) x y := by
  obtain ⟨M,N,m,kx⟩ := p
  intro v
  obtain ⟨u,uv⟩ := c.2.1 v
  have read : Links K u x ↔ Links K v x :=
    (m.probe_row kx (z:=k) (fun _ => Iff.rfl)).symm.trans
      ((c.2.2 uv kj M N m).trans (m.probe_row kx row))
  apply Iff.trans _ (c.bridge.edge xy uv)
  exact ⟨fun h => links_swap (read.mpr (links_swap h)),fun h => links_swap (read.mp (links_swap h))⟩

theorem Coupled.pairing (c : Coupled K D) (xu : D x u) (yv : D y v) :
    SymmetryPairing K e x y a ↔ SymmetryPairing K e u v a := by
  have read {M N : X → X → Prop} {b d : X} (m : LinkedPair K M N) (yb : M y b) (vd : M v d) :
      Links K x b ↔ Links K u d :=
    (m.probe_row yb (z:=y) (fun _ => Iff.rfl)).symm.trans
      ((c.2.2 xu yv M N m).trans (m.probe_row vd (z:=v) (fun _ => Iff.rfl)))
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h M N t d m et vd
    obtain ⟨_,yb⟩ := m.1.1 y
    exact (read m yb vd).symm.trans (h M N t _ m et yb)
  intro h M N t b m et yb
  obtain ⟨_,vd⟩ := m.1.1 v
  exact (read m yb vd).trans (h M N t _ m et vd)

theorem Coupled.entry (c : Coupled K D) (xu : D x u) (yv : D y v) :
    JointEntry K e f o x y z ↔ JointEntry K e f o u v z :=
  exists_congr fun _ => exists_congr fun _ => and_congr (c.pairing xu yv) Iff.rfl

theorem LinkedPair.probe_dilate (m : LinkedPair K M N) :
    ProbeHit (Links K) M x y ↔
      ProbeHit (Links K) (fun a b => Radial (Links K) a b ∧ SaturateRows (Links K) M a b) x y := by
  constructor
  · rintro ⟨t,yt,h⟩
    obtain ⟨_,r,row⟩ := m.1.aligned yt
    exact ⟨_,⟨r,t,yt,fun w => (row w).symm⟩,links_swap ((row x).mpr (links_swap h))⟩
  rintro ⟨_,⟨_,t,yt,row⟩,h⟩
  exact ⟨t,yt,links_swap ((row x).mpr (links_swap h))⟩

theorem ProbeSymmetry.coupled (p : ProbeSymmetry (Links K) D) : Coupled K D := by
  refine ⟨p.1,p.2.1,?_⟩
  intro x y u v xu yv M N m
  exact m.probe_dilate.trans ((p.2.2 xu yv _ m.dilate).trans m.probe_dilate.symm)

theorem ReturnsAt.rawSwap (r : ReturnsAt K e f o) : RawSwap K e f := by
  obtain ⟨D,p,ef,fe⟩ := probe_exchange r.spine
  exact ⟨D,p.coupled,ef,fe⟩

#print axioms Coupled
#print axioms RawSwap
#print axioms Coupled.bridge
#print axioms LinkedPair.probe_row
#print axioms Coupled.stable
#print axioms Coupled.pairing
#print axioms Coupled.entry
#print axioms LinkedPair.probe_dilate
#print axioms ProbeSymmetry.coupled
#print axioms ReturnsAt.rawSwap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
