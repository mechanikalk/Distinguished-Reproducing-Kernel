import BPGap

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


variable {g h A B R S U V : X}

/-- Starting from one intersection, remove its factor without dividing
    by a possibly zero distance from the anchor. -/
theorem bp_root (w : rw_marked Q e o f M D P)
    (left : BPColumn Q e o q u j a r A) (right : BPColumn Q e o q u j b s B)
    (ab : IntrinsicSum Q a b h) (ht : IntrinsicSum Q h t u)
    (rs : Aligned Q e s) (hit : am_mul Q e o r A k) :
    am_mul Q e o s B k ↔ SameRow Q a b ∨ am_mul Q e o s t A := by
  have grp := an_group w
  obtain ⟨d,ad⟩ := grp.reversible.onto a b
  obtain ⟨_,_,_,_,qa,aa,_⟩ := id left
  obtain ⟨_,_,_,_,qb,bb,_⟩ := id right
  have rd := az_diff_axis w (ad_axis w aa) (ad_axis w bb) ad
  obtain ⟨g,dt,_⟩ := am_total w rd t
  have gap := bp_gap w left right ab ht ad dt
  have add := bp_sum w qa qb ad
  obtain ⟨_,ds,_⟩ := am_total w rd s
  obtain ⟨_,sg,_⟩ := am_total w rs g
  obtain ⟨_,st,_⟩ := am_total w rs t
  obtain ⟨_,sa,_⟩ := am_total w rs A
  have prod := az_exchange w (aq_comm w ds rs) ds dt st sg
  have zero := (grp.reversible.toProbeSum.zero (ra_origin w) a).2
  constructor
  · intro other
    rcases hs_row_cases w d o with blank|live
    · exact .inl (grp.single zero ((ag_rows w am_refl blank am_refl).mp ad))
    obtain ⟨_,da,_⟩ := am_total w rd A
    have eq := grp.cancel (ag_distrib w gap other sg sa) (ad_right w grp add hit da sa) am_refl
    exact .inr (am_move w st am_refl am_refl ((am_cancel w live prod da).mpr eq))
  intro cases'
  have wanted : ∃ l, am_mul Q e o d A l ∧ am_mul Q e o s g l := by
    rcases cases' with eq|val
    · have blank := grp.cancel ad zero (am_rev eq)
      exact ⟨_,am_move w am_zero_left (am_rev blank) am_refl
        (am_rev ((am_zero w prod).mpr (.inl blank))),sg⟩
    exact ⟨_,am_move w prod am_refl (am_congr w st val am_refl am_refl) am_refl,sg⟩
  obtain ⟨_,da,sg'⟩ := wanted
  obtain ⟨_,sb,_⟩ := am_total w rs B
  have eq := grp.cancel (an_swap w (ag_distrib w gap sb sg' sa))
    (an_swap w (ad_right w grp add hit da sa)) am_refl
  exact am_move w sb am_refl am_refl eq

/-- Replacing the second displacement b by c interchanges their
    distances from the anchor in the slope equation. -/
theorem bp_rotate (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b h) (ht : IntrinsicSum Q h t u)
    (qb : IntrinsicSum Q q b s) (qc : IntrinsicSum Q q c t)
    (ac : IntrinsicSum Q a c v) : IntrinsicSum Q v s u := by
  obtain ⟨_,hc⟩ := (an_group w).reversible.toProbeSum.total h c
  have vB := bp_swap w ab hc ac
  have eq := defect_assoc w hc (an_swap w qc) ht
  exact az_rotate w vB (an_swap w qb) eq

/-- With the sum and product fixed, the two rows are forced up to
    interchange. No square-root choice is used. -/
theorem bp_pair (w : rw_marked Q e o f M D P)
    (rs : am_mul Q e o r s k) (uv : am_mul Q e o u v k)
    (rD : IntrinsicSum Q r d u) (vD : IntrinsicSum Q v d s) : SameRow Q r u ∨ SameRow Q s u := by
  have rr := ad_axis w rs
  have rd := az_diff_axis w rr (ad_axis w uv) rD
  have grp := an_group w
  rcases hs_row_cases w d o with blank|live
  · exact .inl (am_rev (grp.single ((ag_rows w am_refl blank am_refl).mp rD)
       (grp.reversible.toProbeSum.zero (ra_origin w) r).2))
  obtain ⟨_,rV,_⟩ := am_total w rr v
  obtain ⟨_,Dr,_⟩ := am_total w rd r
  obtain ⟨_,Dv,_⟩ := am_total w rd v
  have eq := grp.cancel (ag_distrib w vD rV (aq_comm w Dr rr) rs)
    (ad_right w grp rD rV Dv uv) am_refl
  have vr := am_rev ((am_cancel w live Dr Dv).mpr eq)
  exact .inr (grp.single ((ag_rows w vr am_refl am_refl).mp vD) rD)

#print axioms bp_root
#print axioms bp_rotate
#print axioms bp_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
