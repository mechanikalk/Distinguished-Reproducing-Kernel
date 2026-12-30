import BYReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j k n p q r t v x y T B : X}
variable {K L : X → X → X → Prop}

/-- Two distinct rational abscissas sharing the trace quotient have
    distance product equal to the anchor trace. Positivity of the two
    readings supplies both nonvanishing tests. -/
theorem bz_product (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (xr : IntrinsicSum Q x n r) (yt : IntrinsicSum Q y n t)
    (ne : ¬ SameRow Q x y) (av : Aligned Q e v)
    (left : BPTrace Q e o K L i p x T) (right : BPTrace Q e o K L i p y B)
    (rv : am_mul Q e o r v T) (tv : am_mul Q e o t v B) : am_mul Q e o r t k := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have total := grp.reversible.toProbeSum.total
  have col : ∀ x r T, ZRational Q e o x → IntrinsicSum Q x n r →
      BPTrace Q e o K L i p x T → am_mul Q e o r v T →
      ∃ b, IntrinsicSum Q e b x ∧ IntrinsicSum Q q b r ∧
        BPColumn Q e o q v o b r o ∧ ¬ SameRow Q r o := by
    rintro X' R U rat dist ⟨b,eb,trace⟩ prod
    have rb := zr_sub w rat (zr_whole w (.inl (count_one w))) eb
    obtain ⟨z,bb,_⟩ := am_total w (zr_axis w rb) b
    have qU := (hj_trace w kc lc hi hp pn bb en).mp trace
    have qb := defect_assoc w (an_swap w en) eb (an_swap w dist)
    have live := (bsd_rational w kc lc hi rb trace).2
    exact ⟨b,eb,qb,⟨z,U,U,U,qb,bb,qU,aq_comm w prod av,(zero U).2,(zero U).2⟩,
      fun ro => live ((am_zero w prod).mpr (.inl ro))⟩
  obtain ⟨b,eb,qb,first,nr⟩ := col x r T rx xr left rv
  obtain ⟨c,ec,qc,second,nt⟩ := col y t B ry yt right tv
  obtain ⟨h,bc⟩ := total b c
  obtain ⟨d,hd⟩ := grp.reversible.onto h v
  have diff : ¬ SameRow Q b c := fun eq =>
    ne (grp.single ((ag_rows w am_refl eq am_refl).mp eb) ec)
  have ar := ad_axis w rv
  have at' := ad_axis w tv
  have td := ((bp_root w first second bc hd at' (am_zero_right w ar)).mp
    (am_zero_right w at')).resolve_left diff
  have blank := ((am_zero w td).mp am_refl).resolve_left nt
  obtain ⟨a,qa⟩ := grp.reversible.onto q o
  have anchor := bp_anchor_column w two en nn qj qa av
  obtain ⟨l,ba⟩ := total b a
  have lt := bp_rotate w bc ((ag_rows w am_refl blank am_refl).mp hd) qc qa ba
  have apart : ¬ SameRow Q a b := fun eq =>
    nr (grp.single qb ((ag_rows w am_refl eq am_refl).mp qa))
  exact ((bp_root w anchor first (an_swap w ba) lt ar am_zero_left).mp
    (am_zero_right w ar)).resolve_left apart

#print axioms bz_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
