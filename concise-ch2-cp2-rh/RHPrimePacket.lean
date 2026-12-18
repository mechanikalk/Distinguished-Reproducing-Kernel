import RHPrimeRoot
import RHPrimeCells
import RHAdjoint
import RHWeyl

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

/-- A proposed transfer on an immediate inclusion. The two multipliers
    must be read from the same four entries of the selected tables. -/
def PacketStep (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (z q u h b y j : X) : Prop :=
  ∃ t r a d v, CellStep Q e o S K L q b t r ∧ am_mul Q e o z u a ∧
    IntrinsicSum Q h a d ∧ am_mul Q e o r d j ∧ am_mul Q e o t u v ∧ IntrinsicSum Q v j y

/-- Finite paths, with unit starting amplitude and unit starting flux.
    Different paths between two marks need not give the same result. -/
def Packet (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (z q b y j : X) : Prop :=
  ∀ A : X → X → X → Prop, A q e e →
    (∀ l u h m v k, A l u h → PacketStep Q e o S K L z l u h m v k → A m v k) → A b y j

def PacketRoot (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (q b s : X) : Prop :=
  ∃ c z y j, Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
    Packet Q e o S K L z q b y j ∧ SameRow Q y o

theorem packet_extend (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (path : Packet Q e o S K L z q m u h)
    (sm : S m) (cover : CoverStep Q e S m b) :
    ∃ y j, PacketStep Q e o S K L z m u h b y j ∧ Packet Q e o S K L z q b y j := by
  obtain ⟨t,r,edge⟩ := cell_step w pin hi eq k' l' sm cover
  obtain ⟨p,_,_,pt,pr⟩ := cell_multipliers w pin hi eq k' l' edge
  obtain ⟨a,zu,_⟩ := am_total w rz u
  obtain ⟨d,ha⟩ := (an_group w).reversible.toProbeSum.total h a
  obtain ⟨j,rd,_⟩ := am_total w (ad_axis w (am_reverse w pr)) d
  obtain ⟨v,tu,_⟩ := am_total w (am_star_axis w (am_star_rev w pt)) u
  obtain ⟨y,vj⟩ := (an_group w).reversible.toProbeSum.total v j
  have step : PacketStep Q e o S K L z m u h b y j := ⟨t,r,a,d,v,edge,zu,ha,rd,tu,vj⟩
  exact ⟨y,j,step,fun A init next => next m u h b y j (path A init next) step⟩

/-- Multiplication by the prime undoes the reciprocal flux update.
    Move it across the pairing to match the other cell multiplier. -/
theorem packet_gain (w : rw_marked Q e o f M D P)
    (pt : am_star Q e o p t) (pr : am_mul Q e o p r e)
    (zu : am_mul Q e o z u a) (ha : IntrinsicSum Q h a d)
    (rd : am_mul Q e o r d j) (tu : am_mul Q e o t u v)
    (vj : IntrinsicSum Q v j y) (prev : ap_value Q e o h u b) :
    ∃ m l x g k, ro_real_square Q e o m ∧ ro_real_square Q e o l ∧
      am_mul Q e o z m x ∧ IntrinsicSum Q b x g ∧ IntrinsicSum Q g l k ∧
      ap_value Q e o j y k := by
  obtain ⟨_,pj,_⟩ := am_total w (ad_axis w pr) j
  have eq := am_congr w (am_compose w pr rd pj) am_one_left am_refl am_refl
  have ph := am_move w pj am_refl am_refl eq
  obtain ⟨m,uu,_⟩ := ap_total w u u
  obtain ⟨l,jj,_⟩ := ap_total w j j
  obtain ⟨x,zm,_⟩ := am_total w (ad_axis w zu) m
  obtain ⟨g,bx⟩ := (an_group w).reversible.toProbeSum.total b x
  obtain ⟨k,gl⟩ := (an_group w).reversible.toProbeSum.total g l
  have du := ap_add w prev (ap_linear w uu zu zm) ha bx
  have jv := (adjoint_pairing w pt ph tu).mp du
  exact ⟨m,l,x,g,k,ro_diag w uu,ro_diag w jj,zm,bx,gl,ah_add_right w jv jj vj gl⟩

theorem packet_energy (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (path : Packet Q e o S K L z q b y j) :
    Energy Q e o z y j := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine path (fun _ u h => Energy Q e o z u h)
    ⟨o,e,o,e,ro_zero,ro_unit w,am_zero_right w rz,(zero e).2,ap_scalar w am_unit⟩ ?_
  rintro m u h n y j bal ⟨t,r,a,d,v,edge,zu,ha,rd,tu,vj⟩
  obtain ⟨p,_,_,pt,pr⟩ := cell_multipliers w pin hi eq k' l' edge
  exact energy_add w rz bal (fun _ => packet_gain w pt pr zu ha rd tu vj)

theorem packet_line (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (root : PacketRoot Q e o S K L q b s) :
    Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s := by
  obtain ⟨c,z,y,j,hc,shift,path,closed⟩ := root
  obtain ⟨t,q,u,v,st,prod,neg,twice,four⟩ := hc
  obtain ⟨d,diff⟩ := (an_group w).reversible.onto t s
  have dd := shift_square w st prod neg twice four shift diff
  have rz := am_closed w dd (ad_axis w dd)
  have bal := packet_energy w pin hi eq k' l' rz path
  exact ⟨ad_axis w prod,(shift_iff w pin
    ⟨t,q,u,v,st,prod,neg,twice,four⟩ shift).mp (energy_close w rz bal closed)⟩

theorem packet_swap (w : rw_marked Q e o f M D P) (st : IntrinsicSum Q s t e) :
    PacketRoot Q e o S K L q b s ↔ PacketRoot Q e o S K L q b t := by
  constructor
  · rintro ⟨c,z,y,j,cs,shift,path,closed⟩
    exact ⟨c,z,y,j,casimir_swap w st cs,shift,path,closed⟩
  rintro ⟨c,z,y,j,ct,shift,path,closed⟩
  exact ⟨c,z,y,j,casimir_swap w (an_swap w st) ct,shift,path,closed⟩

/-- With the unit initial data the terminal equation on one edge is
    n + (1 + z) = 0, where n is the norm of its prime. -/
theorem unit_packet (w : rw_marked Q e o f M D P)
    (edge : CellStep Q e o S K L q b t r)
    (pt : am_star Q e o p t) (pr : am_mul Q e o p r e) (pn : NormAt Q e o p n) :
    ∃ s c z d, Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧ IntrinsicSum Q e z d ∧
      IntrinsicSum Q n d o ∧ PacketRoot Q e o S K L q b s := by
  obtain ⟨s,c,z,d,j,hc,shift,ez,rd,tj,nd⟩ := prime_root w pt pr pn
  obtain ⟨a,k,l,m,sa,prod,neg,twice,four⟩ := hc
  obtain ⟨x,diff⟩ := (an_group w).reversible.onto a s
  have sq := shift_square w sa prod neg twice four shift diff
  have rz := am_closed w sq (ad_axis w sq)
  have rt := am_star_axis w (am_star_rev w pt)
  have step : PacketStep Q e o S K L z q e e b o j :=
    ⟨t,r,z,d,t,edge,am_one_right w rz,ez,rd,am_one_right w rt,tj⟩
  have cs : Casimir Q e o s c := ⟨a,k,l,m,sa,prod,neg,twice,four⟩
  exact ⟨s,c,z,d,cs,shift,ez,nd,c,z,o,j,cs,shift,
    fun _ init next => next q e e b o j init step,am_refl⟩

theorem first_packet (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ p n b t r s c z d, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ am_mul Q e o p p b ∧
      CellStep Q e o S K L p b t r ∧ am_mul Q e o n r t ∧ (¬ SameRow Q t r) ∧
      Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧ IntrinsicSum Q e z d ∧
      IntrinsicSum Q n d o ∧ PacketRoot Q e o S K L p b s := by
  obtain ⟨p,n,b,t,r,_,ei,ee,pn,hp,pp,edge,pt,pr,_,_,nr,ne⟩ :=
    first_cell_step w pin hi eq k' l'
  obtain ⟨s,c,z,d,cs,shift,ez,nd,root⟩ := unit_packet w edge pt pr pn
  exact ⟨p,n,b,t,r,s,c,z,d,ei,ee,hp,pn,pp,edge,nr,ne,cs,shift,ez,nd,root⟩

def PacketLaws (Q : X → X → Prop) (e o i : X) (S : X → Prop)
    (K L : X → X → X → Prop) : Prop :=
  (∀ q b, S q → CoverStep Q e S q b →
    ∃ t r, CellStep Q e o S K L q b t r ∧
      (∀ u v, CellStep Q e o S K L q b u v → t=u ∧ r=v) ∧
      ∃ p n, PrimeEquation Q e o i p ∧ am_mul Q e o p q b ∧ NormAt Q e o p n ∧
        am_star Q e o p t ∧ am_mul Q e o p r e ∧
        ∃ s c z d, Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧ IntrinsicSum Q e z d ∧
          IntrinsicSum Q n d o ∧ PacketRoot Q e o S K L q b s) ∧
  (∀ z q m u h b, Aligned Q e z → Packet Q e o S K L z q m u h →
    S m → CoverStep Q e S m b →
    ∃ y j, PacketStep Q e o S K L z m u h b y j ∧ Packet Q e o S K L z q b y j) ∧
  (∀ q b s, PacketRoot Q e o S K L q b s →
    Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s) ∧
  (∀ q b s t, IntrinsicSum Q s t e →
    (PacketRoot Q e o S K L q b s ↔ PacketRoot Q e o S K L q b t)) ∧
  ∃ p n b t r s c z d, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
    PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ am_mul Q e o p p b ∧
    CellStep Q e o S K L p b t r ∧ am_mul Q e o n r t ∧ (¬ SameRow Q t r) ∧
    Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧ IntrinsicSum Q e z d ∧
    IntrinsicSum Q n d o ∧ PacketRoot Q e o S K L p b s

theorem packet_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) {H : X → X → Prop} (motion : RootMotion Q e H)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    PacketLaws Q e o i (Walk M H o) K L := by
  have eq := (number_layers w pin hi motion).2.2.1
  refine ⟨?_,fun _ _ _ _ _ _ => packet_extend w pin hi eq k' l',
    fun _ _ _ => packet_line w pin hi eq k' l',fun _ _ _ _ => packet_swap w,
    first_packet w pin hi eq k' l'⟩
  intro q b sq cover
  obtain ⟨t,r,edge⟩ := cell_step w pin hi eq k' l' sq cover
  obtain ⟨p,hp,pq,pt,pr⟩ := cell_multipliers w pin hi eq k' l' edge
  obtain ⟨n,pn,_⟩ := am_total w (ad_axis w pr) t
  exact ⟨t,r,edge,fun _ _ => cell_unique w pin hi eq k' l' edge,
    p,n,hp,pq,⟨t,pt,pn⟩,pt,pr,unit_packet w edge pt pr ⟨t,pt,pn⟩⟩

#print axioms packet_extend
#print axioms packet_gain
#print axioms packet_energy
#print axioms packet_line
#print axioms packet_swap
#print axioms unit_packet
#print axioms first_packet
#print axioms packet_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
