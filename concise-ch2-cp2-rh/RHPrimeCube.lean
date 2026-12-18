import RHPrimeVia

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i p q r a b z : X}
variable {K L : X → X → X → Prop} {S : X → Prop}

/-- Record all three steps from the unit through p and pq to pqr,
    with the amplitude and flux at each successive mark. -/
def CubePath (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (z p q r b y k : X) : Prop :=
  ∃ a u h v j, am_mul Q e o p q a ∧ am_mul Q e o a r b ∧
    PacketStep Q e o S K L z e e e p u h ∧ PacketStep Q e o S K L z p u h a v j ∧
    PacketStep Q e o S K L z a v j b y k

theorem cube_path (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (hp : PrimeEquation Q e o i p)
    (hq : PrimeEquation Q e o i q) (hr : PrimeEquation Q e o i r)
    (pq : am_mul Q e o p q a) (ar : am_mul Q e o a r b) :
    ∃ y k, CubePath Q e o S K L z p q r b y k := by
  have start : Packet Q e o S K L z e e e e := fun _ init _ => init
  have he := (unit_one w hi).1
  have ha := gaussian_mul w hi hp.1 hq.1 pq
  have na : ¬ SameRow Q a o := fun h => ((am_zero w pq).mp h).elim hp.2.1 hq.2.1
  have ep := (cover_iff w pin hi eq he (am_one_live w)).mpr
    ⟨p,hp,am_one_right w (gaussian_axis w hp.1)⟩
  have pa := (cover_iff w pin hi eq hp.1 hp.2.1).mpr ⟨q,hq,aq_comm w pq (gaussian_axis w hq.1)⟩
  have ab := (cover_iff w pin hi eq ha na).mpr ⟨r,hr,aq_comm w ar (gaussian_axis w hr.1)⟩
  obtain ⟨u,h,fst,one⟩ := packet_extend w pin hi eq k' l' rz start ((eq e).mpr he) ep
  obtain ⟨v,j,snd,two⟩ := packet_extend w pin hi eq k' l' rz one ((eq p).mpr hp.1) pa
  obtain ⟨y,k,third,_⟩ := packet_extend w pin hi eq k' l' rz two ((eq a).mpr ha) ab
  exact ⟨y,k,a,u,h,v,j,pq,ar,fst,snd,third⟩

/-- All six orders reach the very same mark. The amplitudes and
    fluxes remain specific to the individual paths. -/
theorem cube_orders (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (hp : PrimeEquation Q e o i p)
    (hq : PrimeEquation Q e o i q) (hr : PrimeEquation Q e o i r) :
    ∃ b, (∃ y k, CubePath Q e o S K L z p q r b y k) ∧
      (∃ y k, CubePath Q e o S K L z p r q b y k) ∧
      (∃ y k, CubePath Q e o S K L z q p r b y k) ∧
      (∃ y k, CubePath Q e o S K L z q r p b y k) ∧
      (∃ y k, CubePath Q e o S K L z r p q b y k) ∧
      (∃ y k, CubePath Q e o S K L z r q p b y k) := by
  have rp := gaussian_axis w hp.1
  have rq := gaussian_axis w hq.1
  have rr := gaussian_axis w hr.1
  obtain ⟨a,pq,_⟩ := am_total w rp q
  obtain ⟨b,ar,_⟩ := am_total w (am_closed w pq rq) r
  obtain ⟨_,rp',_⟩ := am_total w rr p
  obtain ⟨_,rq',_⟩ := am_total w rr q
  have qp := aq_comm w pq rq
  have ra := aq_comm w ar rr
  have cq := am_compose w rp' pq ra
  have dp := am_compose w rq' qp ra
  exact ⟨b,cube_path w pin hi eq k' l' rz hp hq hr pq ar,
    cube_path w pin hi eq k' l' rz hp hr hq (aq_comm w rp' rp) cq,
    cube_path w pin hi eq k' l' rz hq hp hr qp ar,
    cube_path w pin hi eq k' l' rz hq hr hp (aq_comm w rq' rq) dp,
    cube_path w pin hi eq k' l' rz hr hp hq rp' cq,
    cube_path w pin hi eq k' l' rz hr hq hp rq' dp⟩

#print axioms cube_path
#print axioms cube_orders
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
