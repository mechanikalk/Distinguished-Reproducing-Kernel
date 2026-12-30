import BPCut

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


variable {h A B R S U V W : X}

/-- A value at the first intersection and the residual product at
    the second determine every intersection, including repetitions. -/
theorem bp_all (w : rw_marked Q e o f M D P)
    (left : BPColumn Q e o q u j a r A) (right : BPColumn Q e o q u j x v B)
    (ab : IntrinsicSum Q a b h) (ht : IntrinsicSum Q h t u)
    (qb : IntrinsicSum Q q b s) (qc : IntrinsicSum Q q c t)
    (rv : Aligned Q e v) (rt : Aligned Q e t)
    (hit : am_mul Q e o r A k) (st : am_mul Q e o s t A) :
    am_mul Q e o v B k ↔ SameRow Q x a ∨ SameRow Q x b ∨ SameRow Q x c := by
  have grp := an_group w
  obtain ⟨_,_,_,_,qx,_⟩ := id right
  obtain ⟨l,ax⟩ := grp.reversible.toProbeSum.total a x
  obtain ⟨z,lz⟩ := grp.reversible.onto l u
  obtain ⟨d,bd⟩ := grp.reversible.onto b x
  have sd := bp_sum w qb qx bd
  have zd := az_difference w lz ht (bp_sum w ab ax bd)
  refine (bp_root w left right ax lz rv hit).trans ⟨?_,?_⟩
  · rintro (eq|prod)
    · exact .inl (am_rev eq)
    rcases bp_pair w st prod sd zd with sv|tv
    · exact .inr (.inl (grp.cancel qx qb (am_rev sv)))
    exact .inr (.inr (grp.cancel qx qc (am_rev tv)))
  rintro (xa|xb|xc)
  · exact .inl (am_rev xa)
  · have vs := grp.single ((ag_rows w am_refl xb am_refl).mp qx) qb
    have lh := grp.single ((ag_rows w am_refl xb am_refl).mp ax) ab
    have zt := grp.cancel ((ag_rows w lh am_refl am_refl).mp lz) ht am_refl
    exact .inr (am_move w st (am_rev vs) (am_rev zt) am_refl)
  have vt := grp.single ((ag_rows w am_refl xc am_refl).mp qx) qc
  have ls := bp_rotate w ab ht qb qc ((ag_rows w am_refl xc am_refl).mp ax)
  have zs := grp.cancel lz ls am_refl
  exact .inr (am_move w (aq_comm w st rt) (am_rev vt) (am_rev zs) am_refl)

/-- Convert from the two displacements and the third distance back
    to the original three abscissas. -/
theorem bp_total (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (ea : IntrinsicSum Q e a x)
    (eb : IntrinsicSum Q e b y) (zn : IntrinsicSum Q z n t)
    (ab : IntrinsicSum Q a b h) (ht : IntrinsicSum Q h t u) :
    ∃ l, IntrinsicSum Q x y l ∧ IntrinsicSum Q l z u := by
  have grp := an_group w
  obtain ⟨l,hn⟩ := grp.reversible.toProbeSum.total h n
  obtain ⟨g,bn⟩ := grp.reversible.toProbeSum.total b n
  have ey := an_swap w (defect_assoc w (an_swap w eb) two bn)
  exact ⟨l,defect_assoc w (an_swap w ea) ey (az_rotate w ab bn hn),
    defect_assoc w hn (an_swap w zn) ht⟩

#print axioms bp_all
#print axioms bp_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
