import RHPrimeOrder
import RHPrimeDistinct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {S : X → Prop} {h : X}

/-- A witness that records both actual steps, including the intermediate mark. -/
def Via (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (z p b y j : X) : Prop :=
  ∃ u h, PacketStep Q e o S K L z e e e p u h ∧ PacketStep Q e o S K L z p u h b y j

theorem ordered_path (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {A B : X} (rz : Aligned Q e z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (qp : am_mul Q e o q p b)
    (nz : IntrinsicSum Q n z A) (mz : IntrinsicSum Q m z B)
    (ba : am_mul Q e o B A c) (ez : IntrinsicSum Q e z d) :
    ∃ y j Y g, Via Q e o S K L z p b y j ∧ Packet Q e o S K L z e b y j ∧
      am_mul Q e o b y Y ∧ IntrinsicSum Q c B g ∧ IntrinsicSum Q g d Y := by
  have start : Packet Q e o S K L z e e e e := fun _ init _ => init
  obtain ⟨u,h,U,H,fst,path,pu,ph,one⟩ :=
    scaled_advance w pin hi eq k' l' rz (unit_one w hi).1 (am_one_live w) hp pn
      (am_one_right w (gaussian_axis w hp.1)) start am_one_left am_one_left
  obtain ⟨y,j,Y,J,snd,full,by',_,two⟩ :=
    scaled_advance w pin hi eq k' l' rz hp.1 hp.2.1 hq qm qp path pu ph
  obtain ⟨g,cb,gd⟩ := two_formula w nz mz ba ez one two
  exact ⟨y,j,Y,g,⟨u,h,fst,snd⟩,full,by',cb,gd⟩

/-- Path dependence is visible in the unscaled amplitude at the same
    final mark, for every scalar shift. -/
def PathDependence (Q : X → X → Prop) (e o i : X) (S : X → Prop)
    (K L : X → X → X → Prop) : Prop :=
  ∃ p q n m b, PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
    NormAt Q e o p n ∧ NormAt Q e o q m ∧ (¬ SameRow Q n m) ∧
    am_mul Q e o p q b ∧ am_mul Q e o q p b ∧
    ∀ z, Aligned Q e z → ∃ x h y j,
      Via Q e o S K L z p b x h ∧ Via Q e o S K L z q b y j ∧
      Packet Q e o S K L z e b x h ∧ Packet Q e o S K L z e b y j ∧ ¬ SameRow Q x y

theorem path_dependence (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) {H : X → X → Prop} (motion : RootMotion Q e H)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    PathDependence Q e o i (Walk M H o) K L := by
  have eq := (number_layers w pin hi motion).2.2.1
  obtain ⟨p,q,n,m,hp,hq,pn,qm,ne⟩ := distinct_primes w pin hi
  obtain ⟨b,pq,_⟩ := am_total w (gaussian_axis w hp.1) q
  have qp := aq_comm w pq (gaussian_axis w hq.1)
  refine ⟨p,q,n,m,b,hp,hq,pn,qm,ne,pq,qp,?_⟩
  intro z rz
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  obtain ⟨A,nz⟩ := plus n z
  obtain ⟨B,mz⟩ := plus m z
  obtain ⟨d,ez⟩ := plus e z
  obtain ⟨t,pt,prod⟩ := pn
  obtain ⟨r,qr,mult⟩ := qm
  have rn := am_closed w prod (am_star_axis w (am_star_rev w pt))
  have rm := am_closed w mult (am_star_axis w (am_star_rev w qr))
  have ra := an_sum_axis w rn rz nz
  have rb := an_sum_axis w rm rz mz
  obtain ⟨c,ba,_⟩ := am_total w rb A
  obtain ⟨x,h,X',g,via1,first,bx,cb,gd⟩ :=
    ordered_path w pin hi eq k' l' rz hp hq ⟨t,pt,prod⟩ ⟨r,qr,mult⟩ qp nz mz ba ez
  obtain ⟨y,j,Y',l,via2,second,by',ca,ld⟩ :=
    ordered_path w pin hi eq k' l' rz hq hp ⟨r,qr,mult⟩ ⟨t,pt,prod⟩ pq mz nz (aq_comm w ba ra) ez
  refine ⟨x,h,y,j,via1,via2,first,second,?_⟩
  intro same
  have gl := group.cancel (an_swap w gd) (an_swap w ld) (am_congr w bx by' am_refl same)
  have ab := group.cancel ca cb (am_rev gl)
  exact ne (group.cancel (an_swap w nz) (an_swap w mz) ab)

#print axioms ordered_path
#print axioms path_dependence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
