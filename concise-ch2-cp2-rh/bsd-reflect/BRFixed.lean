import BRMember

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X}
variable {K L : X → X → X → Prop}

/-- On the same realization the finite order is the same for
    both parameters. The test retaining the slope differs. -/
def BRFixed (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BZResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q c j k l W u v, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧
      IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
      IntrinsicSum Q e n q ∧ hs_cube Q e o n c ∧ am_mul Q e o n n j ∧
      am_mul Q e o q j k ∧ IntrinsicSum Q q q l ∧ IntrinsicSum Q W n o ∧
      am_mul Q e o u n e ∧ IntrinsicSum Q v e o ∧
      (∀ d, ZRational Q e o d → ¬ SameRow Q d o →
        (∃ b V h F A J, hs_cube Q e o d b ∧ IntrinsicSum Q V d o ∧ am_mul Q e o h n d ∧
          IntrinsicSum Q d d F ∧ am_mul Q e o q d A ∧ am_mul Q e o A d J) ∧
        ∀ b V h F A J, hs_cube Q e o d b → IntrinsicSum Q V d o → am_mul Q e o h n d →
          IntrinsicSum Q d d F → am_mul Q e o q d A → am_mul Q e o A d J →
          BRMember Q e o i p n q j d b V h F A J ∧
          (rc_count Q e o d → BYFamily Q e o K L i p n q k d b h ∧ BZLaw Q e o n q d b h A J)) ∧
      BRMember Q e o i p n q j e e v u n q q ∧
      BRMember Q e o i p n q j n c W e j l k ∧
      (¬ ∃ Y, BJPoint Q e o e e Y) ∧ (¬ ∃ B, BZDual Q e o q q v B) ∧
      BHOne Q e o n j c W ∧ BZDual Q e o l k W c ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C → BDLaw Q e o K L i p c j C ∧
        ∃ s, IntrinsicSum Q q s o ∧ BSDOrderOne Q o C s ∧
          ∀ a b, Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → ¬ SameRow Q b o →
            BMFit Q e o C s a b n e j q e ∧ BRRead Q e o n q j e C s a b e ∧
            ¬ ∃ r, BRRead Q e o n q j u C s a b r

theorem br_fixed (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BRFixed Q e o K L := by
  have prior := bz_result w kc lc
  refine ⟨prior,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,old,curve,nn,qj,Wn,gen,_,reach,existsC,laws⟩ :=
    prior.1.1.1.2 i hi
  have grp := an_group w
  have one := count_one w
  have re := zr_whole w (.inl one)
  have rn := zr_whole w (.inl prime.1)
  have rq := zr_add w re rn en
  have loop := br_loop w kc lc hi hp pn two en curve
  obtain ⟨_,_,_,_,_,_,pt,_⟩ := bsd_points w kc lc hi hp pn two en curve
  have first : BJPoint Q e o c e q := ⟨re,rq,pt⟩
  obtain ⟨l,qq⟩ := grp.reversible.toProbeSum.total q q
  obtain ⟨v,ev⟩ := grp.reversible.onto e o
  obtain ⟨u,_,_,_,_,un,_⟩ := am_inverse w (ad_axis w nn) prime.2.1
  have ve := an_swap w ev
  have qe := am_one_right w (zr_axis w rq)
  have qn := aq_comm w ((ri_double w two).mpr qq) (zr_axis w rq)
  have ln := am_compose w qn nn qj
  have small := br_member w kc lc hi hp pn two en nn prime old Wn first loop gen reach
    re (am_one_live w) (show hs_cube Q e o e e from ⟨e,am_one_left,am_one_left⟩)
    ve un two qe qe
  have large := br_member w kc lc hi hp pn two en nn prime old Wn first loop gen reach
    rn prime.2.1 old Wn am_one_left ((ri_double w two).mp nn) qn ln
  have empty := fun hit => br_half w prime un (small.1.1.mp hit)
  have extra := (bz_extra w two en nn qj qq old Wn).2.1
  refine ⟨n,p,q,c,j,k,l,W,u,v,two,prime,ei,hp,pn,en,old,nn,qj,qq,Wn,un,ve,?_,
    small,large,empty,fun yes => empty (small.1.2.1.mpr yes),gen,extra,existsC,?_⟩
  · intro d hd nd
    refine ⟨br_parameters w prime en hd,?_⟩
    intro b V h F A J cube Vd hn dd qd Ad
    refine ⟨br_member w kc lc hi hp pn two en nn prime old Wn first loop gen reach hd nd cube Vd hn dd qd Ad,?_⟩
    intro count
    have family := by_family w kc lc hi hp pn two en prime nn qj count nd cube hn
    exact ⟨family,bz_law w kc lc hi hp pn two en nn qj qq cube family.2.1 family.2.2.1
      hn qd Ad prime count⟩
  intro C seq
  obtain ⟨law,_,_,s,_,qs,order,_⟩ := laws C seq
  have rs := az_diff_axis w (zr_axis w rq) (am_null w) qs
  refine ⟨law,s,qs,order,?_⟩
  intro a b ra na rb nb
  have read := (br_read (r:=e) w kc lc hi hp pn two en nn prime old gen.2.1 first
    am_unit seq rs ra na rb nb).mpr ⟨order,re,am_one_left⟩
  have fit := (br_fit (v:=e) w kc lc hi hp pn two en nn prime old gen.2.1 first
    seq rs ra na rb nb).mpr ⟨order,am_one_left⟩
  refine ⟨fit,read,?_⟩
  intro yes
  obtain ⟨_,Y,result⟩ := (small.2.2 C seq s a b rs ra na rb nb).mp yes
  exact empty ⟨Y,result.2.1⟩

#print axioms BRFixed
#print axioms br_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
