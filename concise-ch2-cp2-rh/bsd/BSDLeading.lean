import BSDGram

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
variable {K L : X → X → X → Prop}


variable {h g : X}

/-- Change the signed argument from h to u, writing u+b=h. Compare
    the trace with b times the complementary factor. On the diagonal
    the same factor gives the Gram reading after multiplication by h. -/
def BSDLeading (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p r h : X) : Prop :=
  ∃ s, IntrinsicSum Q h h s ∧ ¬ SameRow Q s o ∧
    (∀ U m, HORep Q e o r U h e → HTPair Q e o (HOSum Q o) U U m →
      am_mul Q e o h s m ∧ ∀ t, am_mul Q e o h t m → SameRow Q t s) ∧
    ∀ u d b l, Aligned Q e u → am_mul Q e o i u d →
      IntrinsicSum Q u b h → IntrinsicSum Q u h l →
        (∀ c, ProbeTrace Q e o K L i d p c ↔ am_mul Q e o b l c) ∧
        (SameRow Q u h → SameRow Q l s)

theorem bsd_leading (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n)
    (en : IntrinsicSum Q e n q) (hh : am_mul Q e o h h q) :
    BSDLeading Q e o K L i p r h := by
  have rh := ad_axis w hh
  have nh : ¬ SameRow Q h o := fun ho =>
    (ho_positive w pr pn en).2 ((am_zero w hh).mpr (.inl ho))
  obtain ⟨s,hs⟩ := (an_group w).reversible.toProbeSum.total h h
  obtain ⟨Y,Z,ev⟩ := (ho_live w kc lc pr pn en).mpr hh
  have star := ht_real w (ho_idx w) ((ho_full w kc lc pr pn en).mp ev).2
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  refine ⟨s,hs,fun so => nh (ri_half_unique w hs oo so),?_,?_⟩
  · intro U m rep mass
    obtain ⟨_,_,_,ha,eb,qb,add⟩ := ho_metric w pr pn en rep rep mass
    have aq := ap_unique w ha (aq_second w (ap_scalar w rh) star (am_one_right w rh) hh)
    have cq := am_congr w qb (am_one_right w (ad_axis w qb)) am_refl
      (ap_unique w eb (ap_scalar w am_unit))
    obtain ⟨v,hv,_⟩ := am_total w rh s
    have vm := (an_group w).single (ag_distrib w hs hh hh hv) ((ag_rows w aq cq am_refl).mp add)
    have hit := am_move w hv am_refl am_refl vm
    exact ⟨hit,fun _ ht => (am_cancel w nh ht hit).mpr am_refl⟩
  intro u d b l ru iu ub ul
  have rb := az_diff_axis w ru rh ub
  obtain ⟨v,uu,_⟩ := am_total w ru u
  obtain ⟨t,uh,_⟩ := am_total w ru h
  obtain ⟨_,bu,_⟩ := am_total w rb u
  obtain ⟨_,bh,_⟩ := am_total w rb h
  obtain ⟨m,bl,_⟩ := am_total w rb l
  have left := ad_right w (an_group w) ub uu bu (aq_comm w uh rh)
  have right := ad_right w (an_group w) ub uh bh hh
  have gap := az_rotate w left (ag_distrib w ul bu bh bl) right
  refine ⟨?_,fun eq => (an_group w).single ((ag_rows w eq am_refl am_refl).mp ul) hs⟩
  intro c
  refine ((hj_compare w kc lc hi hp pr pn en iu uu).1 c).trans ⟨?_,?_⟩
  · exact fun vc => am_move w bl am_refl am_refl ((an_group w).cancel gap vc am_refl)
  exact fun bc => (ag_rows w am_refl (am_congr w bl bc am_refl am_refl) am_refl).mp gap

#print axioms BSDLeading
#print axioms bsd_leading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
