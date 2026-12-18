import RHProjection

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

/-- Association by a lattice unit, without quotienting the carrier. -/
def Associate (Q : X → X → Prop) (e o i x y : X) : Prop :=
  ∃ u, LatticeUnit Q e o i u ∧ am_mul Q e o u x y

theorem unit_one (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    LatticeUnit Q e o i e :=
  (four_units w hi e).mpr (.inl am_refl)

theorem associate_self (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) (x : X) :
    Associate Q e o i x x := ⟨e,unit_one w hi,am_one_left⟩

theorem unit_product (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : LatticeUnit Q e o i x) (hy : LatticeUnit Q e o i y)
    (xy : am_mul Q e o x y z) : LatticeUnit Q e o i z := by
  have hz := gaussian_mul w hi hx.1 hy.1 xy
  obtain ⟨n,zn,_⟩ := gaussian_norm w hi hz
  have ee := norm_mul w (unit_norm w hi hx) (unit_norm w hi hy) xy zn
  obtain ⟨t,zt,m⟩ := zn
  exact (unit_iff_norm w hi hz).mpr
    ⟨t,zt,am_move w m am_refl am_refl (am_congr w ee am_one_left am_refl am_refl)⟩

theorem associate_back (w : rw_marked Q e o f M D P)
    (xy : Associate Q e o i x y) : Associate Q e o i y x := by
  obtain ⟨u,⟨hu,v,hv,uv⟩,ux⟩ := xy
  have vu := am_reverse w uv
  obtain ⟨p,vy,_⟩ := am_total w (ad_axis w vu) y
  exact ⟨v,⟨hv,u,hu,vu⟩,am_move w vy am_refl am_refl
    (am_rev (am_assoc w vu ux am_one_left vy))⟩

theorem associate_trans (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (xy : Associate Q e o i x y) (yz : Associate Q e o i y z) :
    Associate Q e o i x z := by
  obtain ⟨u,hu,ux⟩ := xy
  obtain ⟨v,hv,vy⟩ := yz
  obtain ⟨p,vu,_⟩ := am_total w (ad_axis w vy) u
  exact ⟨p,unit_product w hi hv hu vu,am_compose w vu ux vy⟩

theorem associate_unit (w : rw_marked Q e o f M D P) :
    Associate Q e o i e x ↔ LatticeUnit Q e o i x := by
  constructor
  · rintro ⟨u,hu,ue⟩
    exact unit_move w hu (am_congr w (am_one_right w (ad_axis w ue)) ue am_refl am_refl)
  exact fun hx => ⟨x,hx,am_one_right w (gaussian_axis w hx.1)⟩

theorem atom_associate (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hq : Atom Q e o i q) (qp : Associate Q e o i q p) : Atom Q e o i p := by
  obtain ⟨v,hv,vp⟩ := associate_back w qp
  obtain ⟨u,hu,uq⟩ := qp
  refine ⟨gaussian_mul w hi hu.1 hq.1 uq,?_,?_,?_⟩
  · exact fun po => hq.2.1 ((am_zero w vp).mpr (.inr po))
  · exact fun hp => hq.2.2.1 (unit_product w hi hv hp vp)
  intro a b ha hb ab
  obtain ⟨d,va,_⟩ := am_total w (ad_axis w vp) a
  have hd := gaussian_mul w hi hv.1 ha va
  have db := am_compose w va ab vp
  rcases hq.2.2.2 d b hd hb db with unit|unit
  · have ed := (associate_unit w).mpr unit
    exact .inl ((associate_unit w).mp (associate_trans w hi ed
      (associate_back w ⟨v,hv,va⟩)))
  exact .inr unit

/-- The two ordered factor classes are ([1],[q]) and ([q],[1]).
    The nonunit condition keeps the classes distinct. -/
def PrimeEquation (Q : X → X → Prop) (e o i q : X) : Prop :=
  Gaussian Q e o i q ∧ (¬ SameRow Q q o) ∧ (¬ Associate Q e o i e q) ∧
  ∀ x y z, Gaussian Q e o i x → Gaussian Q e o i y →
    am_mul Q e o x y z → Associate Q e o i q z →
      (Associate Q e o i e x ∧ Associate Q e o i q y) ∨
      (Associate Q e o i q x ∧ Associate Q e o i e y)

theorem prime_iff_atom (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    PrimeEquation Q e o i q ↔ Atom Q e o i q := by
  constructor
  · rintro ⟨hq,nq,nu,factors⟩
    refine ⟨hq,nq,fun h => nu ((associate_unit w).mpr h),?_⟩
    intro x y hx hy xy
    rcases factors x y q hx hy xy (associate_self w hi q) with a|b
    · exact .inl ((associate_unit w).mp a.1)
    exact .inr ((associate_unit w).mp b.2)
  intro h
  refine ⟨h.1,h.2.1,fun u => h.2.2.1 ((associate_unit w).mp u),?_⟩
  intro x y z hx hy xy qz
  rcases (atom_associate w hi h qz).2.2.2 x y hx hy xy with a|b
  · exact .inl ⟨(associate_unit w).mpr a,
      associate_trans w hi qz (associate_back w ⟨x,a,xy⟩)⟩
  exact .inr ⟨associate_trans w hi qz
    (associate_back w ⟨y,b,aq_comm w xy (gaussian_axis w hy)⟩),(associate_unit w).mpr b⟩

theorem prime_independent (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (h : Node Q e o f i x p q) (k : Node Q e o f i x r s) :
    PrimeEquation Q e o i q ↔ PrimeEquation Q e o i s := by
  obtain ⟨u,hu,uq,_⟩ := denominator_class w hi h k
  have qs : Associate Q e o i q s := ⟨u,hu,uq⟩
  exact ⟨fun a => (prime_iff_atom w hi).mpr (atom_associate w hi
           ((prime_iff_atom w hi).mp a) qs),
    fun b => (prime_iff_atom w hi).mpr (atom_associate w hi
           ((prime_iff_atom w hi).mp b) (associate_back w qs))⟩

#print axioms unit_one
#print axioms associate_self
#print axioms unit_product
#print axioms associate_back
#print axioms associate_trans
#print axioms associate_unit
#print axioms atom_associate
#print axioms prime_iff_atom
#print axioms prime_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
