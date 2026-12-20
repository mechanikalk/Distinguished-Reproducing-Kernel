import AbcSmooth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s H W J U V : X}

/-- Pack both codes below W² and append the predecessor of each
    positive label at radix J. Equal packed rows recover all three entries. -/
theorem abc_smooth_list (w : rw_marked Q e o f M D P) {S : X → X → X → Prop}
    (hW : rc_count Q e o W) (hJ : rc_count Q e o J)
    (codes : AbcSmoothCodes Q e o W (fun x => AbcSmooth Q e o s x ∧ Within Q e o x H))
    (WW : am_mul Q e o W W U) (JU : am_mul Q e o J U V)
    (test : ∀ a b j, S a b j → (AbcSmooth Q e o s a ∧ Within Q e o a H) ∧
      (AbcSmooth Q e o s b ∧ Within Q e o b H) ∧ rc_count Q e o j ∧
      (¬ SameRow Q j o) ∧ Within Q e o j J) : AbcAtMost Q e o V S := by
  obtain ⟨R,cover,decode⟩ := codes
  intro n T hn all sep
  refine abc_pigeon w (R := fun x y => ∃ a b j u v i r, T x a b j ∧ R a u ∧ R b v ∧
    IntrinsicSum Q r e j ∧ CountDivision Q e o W i u v ∧ CountDivision Q e o J y i r)
    hn (count_mul w hJ (count_mul w hW hW WW) JU) ?_ ?_
  · intro x hx xn
    obtain ⟨a,b,j,tx,hit⟩ := all x hx xn
    obtain ⟨sa,sb,hj,nj,⟨g,hg,jg⟩⟩ := test a b j hit
    obtain ⟨u,hu,uW,au⟩ := cover a sa
    obtain ⟨v,hv,vW,bv⟩ := cover b sb
    obtain ⟨r,hr,re⟩ := (rc_cases hj).resolve_left nj
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨d,ge⟩ := plus g e
    have rJ : Smaller Q e o r J :=
      ⟨d,rc_succ hg ge,roc_live w hg ge,az_rotate w re (an_swap w ge) jg⟩
    obtain ⟨t,ht,Wu⟩ := cd_mul w hW hu
    obtain ⟨i,tv⟩ := plus t v
    have hi := count_add w ht hv tv
    have iU := abc_smooth_pack w hu uW hv vW hW WW Wu tv
    obtain ⟨l,hl,Ji⟩ := cd_mul w hJ hi
    obtain ⟨y,lr⟩ := plus l r
    have yV := abc_smooth_pack w hi iU hr rJ hJ JU Ji lr
    exact ⟨y,count_add w hl hr lr,yV,a,b,j,u,v,i,r,tx,au,bv,re,
      ⟨hu,hv,vW,t,Wu,tv⟩,hi,hr,rJ,l,Ji,lr⟩
  rintro x y p q ⟨a,b,j,u,v,i,r,tx,au,bv,re,⟨hu,hv,vW,t,Wu,tv⟩,hi,hr,rJ,l,Ji,lr⟩
    ⟨A,B,K,U',V',I,F,ty,aU,bV,Fe,⟨hU,hV,VW,T',WU,TV⟩,hI,hF,FJ,L,JI,LF⟩ pq
  obtain ⟨iI,rF⟩ := abc_smooth_unpack w hi hr rJ hI hF FJ Ji lr JI LF pq
  obtain ⟨uU,vV⟩ := abc_smooth_unpack w hu hv vW hU hV VW Wu tv WU TV iI
  have jK := (an_group w).single ((ag_rows w rF am_refl am_refl).mp re) Fe
  exact sep x y a b j A B K tx ty (decode a A u U' au aU uU) (decode b B v V' bv bV vV) jK

#print axioms abc_smooth_list
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
