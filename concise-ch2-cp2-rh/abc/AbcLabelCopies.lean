import AbcCensusLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f B l F H W D' U : X}

/-- Append the predecessor of the positive copy index at radix D'.
    Equal outputs recover the index and the label of the original sum,
    so the comparison holds for every listing of distinct copies. -/
theorem abc_label_copies (w : rw_marked Q e o f M D P) {S : X → X → X → Prop}
    (two : IntrinsicSum Q e e F) (hB : rc_count Q e o B)
    (cover : AbcCoverage Q e o B l F H H W)
    (hW : rc_count Q e o W) (hD : rc_count Q e o D') (dw : am_mul Q e o D' W U)
    (test : ∀ a b j, S a b j → rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
      Within Q e o j D' ∧ ∃ c, AbcRange Q e o H H a b c) : AbcAtMost Q e o U S := by
  intro n T hn all sep
  refine abc_pigeon w (R := fun x y => ∃ a b c j i p, T x a b j ∧ IntrinsicSum Q i e j ∧
    AbcLabel Q e o B l F a b c p ∧ CountDivision Q e o D' y p i)
    hn (count_mul w hD hW dw) ?_ ?_
  · intro x hx xn
    obtain ⟨a,b,j,tx,hit⟩ := all x hx xn
    obtain ⟨hj,nj,⟨g,hg,jg⟩,c,range⟩ := test a b j hit
    obtain ⟨p,hp,pW,label⟩ := cover.1 a b c range
    obtain ⟨i,hi,ie⟩ := (rc_cases hj).resolve_left nj
    obtain ⟨t,ge⟩ := (an_group w).reversible.toProbeSum.total g e
    have iD : Smaller Q e o i D' :=
      ⟨t,rc_succ hg ge,roc_live w hg ge,az_rotate w ie (an_swap w ge) jg⟩
    obtain ⟨y,hy,code,yU⟩ := abc_append w hD hp hi pW iD dw
    exact ⟨y,hy,yU,a,b,c,j,i,p,tx,ie,label,code⟩
  rintro x y u v ⟨a,b,c,j,i,p,tx,ie,left,first⟩ ⟨A,E,C,J,I,k,ty,Ie,right,last⟩ uv
  obtain ⟨pk,iI⟩ := abc_decode w hD first last uv
  obtain ⟨aA,bE,_⟩ := abc_label_decode w hB two left right pk
  have jJ := (an_group w).single ((ag_rows w iI am_refl am_refl).mp ie) Ie
  exact sep x y a b j A E J tx ty aA bE jJ

#print axioms abc_label_copies
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
