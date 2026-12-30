import BPoCrowdScan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F : X → X → Prop}
variable {e o f r s d a A B : X}

/-- Shift a signed row to a count by a multiple of r. The complement
    of its remainder belongs to the positive scan through r, including
    the label r itself when the remainder vanishes. -/
theorem bpo_crowd_label (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (ha : Whole Q e o a) :
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ Within Q e o t r ∧
      ∃ b, IntrinsicSum Q a t b ∧ BPEven Q e o r b := by
  have grp := an_group w
  have shift : ∃ k u, BPEven Q e o r k ∧ rc_count Q e o u ∧ IntrinsicSum Q a k u := by
    rcases ha with h|⟨m,hm,ma⟩
    · exact ⟨o,a,bhc_signed (cd_zero w hr am_refl),h,(rc_add_zero w am_refl).mpr am_refl⟩
    obtain ⟨l,hl,lr⟩ := (rc_cases hr).resolve_left nr
    obtain ⟨u,hu,lm⟩ := cd_mul w hl hm
    obtain ⟨k,_,rm⟩ := cd_mul w hr hm
    have um := ad_right w grp lr lm am_one_left rm
    exact ⟨k,u,⟨m,.inl hm,rm⟩,hu,an_swap w (ro_back w um ma)⟩
  obtain ⟨k,u,ek,hu,ak⟩ := shift
  obtain ⟨q,i,hq,hi,⟨t,ht,nt,it⟩,z,rq,zi⟩ := residue_exists w hu hr nr
  obtain ⟨c,zr⟩ := grp.reversible.toProbeSum.total z r
  obtain ⟨b,at'⟩ := grp.reversible.toProbeSum.total a t
  have ec := bp_even_add w ⟨q,.inl hq,rq⟩ (bhc_signed (cd_self w hr)) zr
  have bk := bp_swap w ak (defect_assoc w zi it zr) at'
  exact ⟨t,ht,nt,⟨i,hi,an_swap w it⟩,b,at',bp_even_diff w ec ek bk⟩

/-- Among r+1 distinct marked abscissae with a common clearing, two
    have a difference whose clearing is a signed multiple of r. -/
theorem bpo_crowd (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (rs : IntrinsicSum Q r e s)
    (list : BVList Q e o A B s F) (hd : Whole Q e o d)
    (clear : ∀ x y, F x y → ∃ a, am_mul Q e o d x a ∧ Whole Q e o a) :
    ∃ x y u v g a, F x y ∧ F u v ∧ ¬ SameRow Q x u ∧ IntrinsicSum Q x g u ∧
      am_mul Q e o d g a ∧ BPEven Q e o r a := by
  let label := fun x t => ∃ a b, am_mul Q e o d x a ∧ IntrinsicSum Q a t b ∧ BPEven Q e o r b
  have pick : ∀ x y, F x y → ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
      Within Q e o t r ∧ label x t := by
    intro x y xy
    obtain ⟨a,dx,ha⟩ := clear x y xy
    obtain ⟨t,ht,nt,tr,b,at',eb⟩ := bpo_crowd_label w hr nr ha
    exact ⟨t,ht,nt,tr,a,b,dx,at',eb⟩
  obtain ⟨x,y,u,v,t,k,xy,uv,ne,tk,⟨h,b,dx,ht,eb⟩,j,c,du,jk,ec⟩ :=
    bpo_crowd_scan w hr rs list pick
  obtain ⟨g,xg⟩ := (an_group w).reversible.onto x u
  obtain ⟨a,dg,_⟩ := am_total w (am_star_axis w (whole_real w hd)) g
  have jt := (ag_rows w am_refl tk am_refl).mpr jk
  have ba := bp_swap w (ag_distrib w xg dx dg du) jt ht
  exact ⟨x,y,u,v,g,a,xy,uv,ne,xg,dg,bp_even_diff w ec eb (an_swap w ba)⟩

#print axioms bpo_crowd_label
#print axioms bpo_crowd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
