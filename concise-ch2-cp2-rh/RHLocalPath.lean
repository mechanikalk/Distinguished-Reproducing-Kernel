import RHDiamond

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i j m n p q t y z A B J : X}
variable {K L : X → X → X → Prop} {S : X → Prop}

/-- Two steps on the same tables. The second shift may differ from
    the first, while the intermediate amplitude and flux pass unchanged. -/
def LocalVia (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (z t p b y j : X) : Prop :=
  ∃ u h, PacketStep Q e o S K L z e e e p u h ∧ PacketStep Q e o S K L t p u h b y j

theorem local_via_iff :
    LocalVia Q e o S K L z z p b y j ↔ Via Q e o S K L z p b y j := Iff.rfl

/-- Every pair of scalar shifts is realizable along the given prime covers. -/
theorem local_path (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (qp : am_mul Q e o q p b) (rz : Aligned Q e z) (rt : Aligned Q e t) :
    ∃ y j, LocalVia Q e o S K L z t p b y j := by
  have start : Packet Q e o S K L z e e e e := fun _ init _ => init
  have ge := (unit_one w hi).1
  have ep : CoverStep Q e S e p := (cover_iff w pin hi eq ge (am_one_live w)).mpr
    ⟨p,hp,am_one_right w (gaussian_axis w hp.1)⟩
  obtain ⟨u,h,first,_⟩ := packet_extend w pin hi eq k' l' rz start ((eq e).mpr ge) ep
  have pb := (cover_iff w pin hi eq hp.1 hp.2.1).mpr ⟨q,hq,qp⟩
  obtain ⟨s,r,edge⟩ := cell_step w pin hi eq k' l' ((eq p).mpr hp.1) pb
  obtain ⟨_,_,_,ps,pr⟩ := cell_multipliers w pin hi eq k' l' edge
  obtain ⟨a,tu,_⟩ := am_total w rt u
  obtain ⟨d,ha⟩ := (an_group w).reversible.toProbeSum.total h a
  obtain ⟨j,rd,_⟩ := am_total w (ad_axis w (am_reverse w pr)) d
  obtain ⟨v,su,_⟩ := am_total w (am_star_axis w (am_star_rev w ps)) u
  obtain ⟨y,vj⟩ := (an_group w).reversible.toProbeSum.total v j
  exact ⟨y,j,u,h,first,s,r,a,d,v,edge,tu,ha,rd,su,vj⟩

/-- If A = n + z + 1 and B = m + t + 1, every realization satisfies
    b y + n = B A. The correction still uses the first norm. -/
theorem local_value (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (qp : am_mul Q e o q p b)
    (nz : IntrinsicSum Q n z a) (ae : IntrinsicSum Q a e A)
    (mt : IntrinsicSum Q m t c) (ce : IntrinsicSum Q c e B)
    (BA : am_mul Q e o B A J) (path : LocalVia Q e o S K L z t p b y j) :
    ∃ Y, am_mul Q e o b y Y ∧ IntrinsicSum Q Y n J := by
  obtain ⟨_,_,fst,snd⟩ := path
  obtain ⟨_,_,pu,ph,one⟩ := packet_normalize w pin hi eq k' l' hp pn
    (am_one_right w (gaussian_axis w hp.1)) am_one_left am_one_left fst
  obtain ⟨Y,_,by',_,two⟩ := packet_normalize w pin hi eq k' l' hq qm qp pu ph snd
  have first := am_rev (continuant_first w one nz ae)
  obtain ⟨_,_,_,_,ne,dj⟩ := one
  have dn := am_congr w ne (am_one_right w (ad_axis w ne)) am_refl am_refl
  exact ⟨Y,by',continuant_step w mt ce ((ag_rows w dn am_refl am_refl).mp dj)
    two (am_move w BA am_refl first am_refl)⟩

#print axioms LocalVia
#print axioms local_via_iff
#print axioms local_path
#print axioms local_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
