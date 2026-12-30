import BUProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop}
variable {e o f p x y : X}

/-- Bring the complete power of a prescribed divisor to the front.
    When two names denote one prime, read the new name and compare the
    two outputs. No closure of L under a change of name is needed. -/
theorem bu_strip (w : rw_marked Q e o f M D P) (law : BULaw Q e o L)
    (prod : BUProduct Q e o L x y) (hp : CountPrime Q e o p) (px : CountDvd Q e o p x) :
    ∃ k d a u v, BXBlock Q e o p k d a x ∧ L p k u ∧
      BUProduct Q e o L a v ∧ am_mul Q e o u v y := by
  refine bu_induct prod (fun x y => CountDvd Q e o p x →
    ∃ k d a u v, BXBlock Q e o p k d a x ∧ L p k u ∧
      BUProduct Q e o L a v ∧ am_mul Q e o u v y) ?_ ?_ px
  · rintro _ _ xe _ ⟨_,ha,pa⟩
    exact (hp.2.2.1 (factor_one w hp.1 ha (am_move w pa am_refl am_refl xe)).1).elim
  intro q j b a x r s y block loc prev ih rs div
  have hb := (bx_block_info w block).1
  obtain ⟨hq,nj,qj,ha,qa,ba⟩ := block
  rcases hs_row_cases w q p with qp|ne
  · have hj := rpow_count qj
    obtain ⟨u,entry⟩ := (law p j hp hj).1
    have ru := (law q j hq hj).2.2 p j r u qp am_refl loc entry
    exact ⟨j,b,a,u,s,⟨hp,nj,rpow_base w qj qp,ha,
      fun pa => qa (cd_move w pa (am_rev qp) am_refl),ba⟩,
      entry,prev,am_move w rs ru am_refl am_refl⟩
  have pb : ¬ CountDvd Q e o p b := fun hit =>
    (multiplicity_support w hp ((multiplicity_power w hq qj p).2 ne)).mp hit am_refl
  obtain ⟨k,d,i,u,v,power,localP,tail,uv⟩ :=
    ih ((count_euclid w hp hb ha ba div).resolve_left pb)
  have hd := (bx_block_info w power).1
  obtain ⟨_,nk,pk,hi,pi,di⟩ := power
  have qi : ¬ CountDvd Q e o q i := fun hit =>
    qa (cd_trans w hit ⟨d,hd,aq_comm w di (cd_axis w hi)⟩)
  obtain ⟨l,hl,bi⟩ := cd_mul w hb hi
  have pl : ¬ CountDvd Q e o p l := fun hit =>
    pi ((count_euclid w hp hb hi bi hit).resolve_left pb)
  obtain ⟨t,rv,_⟩ := am_total w (ad_axis w rs) v
  exact ⟨k,d,l,u,t,⟨hp,nk,pk,hl,pl,packet_commute w bi di ba⟩,localP,
    bu_push ⟨hq,nj,qj,hi,qi,bi⟩ loc tail rv,packet_commute w rv uv rs⟩

#print axioms bu_strip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
