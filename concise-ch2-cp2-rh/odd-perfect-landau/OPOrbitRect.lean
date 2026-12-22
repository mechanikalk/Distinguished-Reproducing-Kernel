import OPOrbitSize

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Division by N gives a pair of coordinates for every count below KN.
    If x is smaller than KN, two distinct pairs have the same remainder
    on dividing Li + j by x. -/
theorem op_orbit_rect {L K N W : X} (w : rw_marked Q e o f M D P)
    (hL : rc_count Q e o L) (hk : rc_count Q e o K) (hn : rc_count Q e o N)
    (nx : ¬ SameRow Q x o) (hx : rc_count Q e o x) (nk : ¬ SameRow Q N o)
    (kn : am_mul Q e o K N W) (xw : Smaller Q e o x W) :
    ∃ i j a b u v s t,
      rc_count Q e o i ∧ Smaller Q e o i K ∧ rc_count Q e o j ∧ Smaller Q e o j N ∧
      rc_count Q e o a ∧ Smaller Q e o a K ∧ rc_count Q e o b ∧ Smaller Q e o b N ∧
      (¬ (SameRow Q i a ∧ SameRow Q j b)) ∧
      am_mul Q e o L i u ∧ IntrinsicSum Q u j s ∧ am_mul Q e o L a v ∧
      IntrinsicSum Q v b t ∧ CongruentCount Q e o x s t := by
  let F : X → X → Prop := fun z c => ∃ i j u s q,
    CountDivision Q e o N z i j ∧ Smaller Q e o i K ∧
    am_mul Q e o L i u ∧ IntrinsicSum Q u j s ∧ CountDivision Q e o x s q c
  have all : ∀ z, rc_count Q e o z → Smaller Q e o z W →
      ∃ c, rc_count Q e o c ∧ Smaller Q e o c x ∧ F z c := by
    intro z hz zw
    obtain ⟨i,j,div⟩ := residue_exists w hz hn nk
    obtain ⟨p,ni,pj⟩ := div.2.2.2
    have ik := (op_bound w hk div.1).resolve_left (fun ki =>
      read_no_back w zw (within_trans w
        (op_within_mul w hn ki (aq_comm w kn (cd_axis w hn)) ni) ⟨j,div.2.1,pj⟩))
    obtain ⟨u,hu,li⟩ := cd_mul w hL div.1
    obtain ⟨s,uj⟩ := (an_group w).reversible.toProbeSum.total u j
    obtain ⟨q,c,scan⟩ := residue_exists w (count_add w hu div.2.1 uj) hx nx
    exact ⟨c,scan.2.1,scan.2.2.1,i,j,u,s,q,div,ik,li,uj,scan⟩
  obtain ⟨y,z,c,d,_,_,_,_,ne,left,right,cd'⟩ :=
    op_box_collision w (count_mul w hk hn kn) hx xw F all
  obtain ⟨i,j,u,s,q,first,ik,li,uj,sc⟩ := left
  obtain ⟨a,b,v,t,r,second,ak,la,vb,td⟩ := right
  refine ⟨i,j,a,b,u,v,s,t,first.1,ik,first.2.1,first.2.2.1,
    second.1,ak,second.2.1,second.2.2.1,?_,li,uj,la,vb,q,r,d,residue_move w sc cd',td⟩
  rintro ⟨ia,jb⟩
  obtain ⟨p,ni,pj⟩ := first.2.2.2
  obtain ⟨m,na,mb⟩ := second.2.2.2
  exact ne ((an_group w).single ((ag_rows w (am_congr w ni na am_refl ia) jb am_refl).mp pj) mb)

#print axioms op_orbit_rect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
