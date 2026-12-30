import BZaValueRows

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At coefficients 1, 0, A, B the complete evaluation labels
    exactly the ordinate scan of the original short equation. -/
theorem bza_column (w : rw_marked Q e o f M D P) (hi : rc_count Q e o i)
    (eval : BZaEval Q e o e o A B i t) (col : BYzCol Q e o A p B i c) :
    BYzRoot Q e o p o t c := by
  have grp := an_group w
  obtain ⟨_,_,_,_,_,ei,lo,mi,nA,ui,sB⟩ := eval
  obtain ⟨r,⟨_,_,⟨_,ii,ix⟩,Ai,rs⟩,C,j,row,scan⟩ := col
  have im := am_trans (am_congr w am_one_left ei am_refl am_refl) ((rc_add_zero w am_refl).mp lo)
  have nx := am_congr w mi ii (am_rev im) am_refl
  have xi := aq_comm w ix (cd_axis w (count_mul w hi hi ii))
  have sr := grp.single (ad_right w grp ((ag_rows w nx am_refl am_refl).mp nA) xi Ai ui) rs
  have rb := (ag_rows w sr am_refl am_refl).mp sB
  have ot := (grp.reversible.toProbeSum.zero (ra_origin w) t).1
  refine ⟨C,j,?_,scan⟩
  intro l y hy yp yl
  have old := row l y hy yp yl
  constructor
  · intro hit
    obtain ⟨s,rs,ys⟩ := old.mp hit
    exact ⟨s,(ag_rows w am_refl am_refl (grp.single rb rs)).mp ot,ys⟩
  rintro ⟨s,os,ys⟩
  exact old.mpr ⟨s,(ag_rows w am_refl am_refl (grp.single ot os)).mp rb,ys⟩

/-- Add the signed values to the original affine columns. Each
    abscissa contributes one, so the total completes the count to p. -/
theorem bza_trace (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (trace : BYzTrace Q e o A p B a) (read : BYzSum Q e o p (BZaCell Q e o p e o A B) v) :
    SameRow Q a v := by
  obtain ⟨c,columns,ca⟩ := trace
  have he : Whole Q e o e := .inl (count_one w)
  have cells := bza_cells w hp he (.inl (rc_null am_refl)) hA hB
  have fixed := byz_const w he
  obtain ⟨s,units⟩ := byz_exist w fixed hp.1
  have sp := am_congr w (byz_constant w he hp.1 units) am_one_left am_refl am_refl
  have cv : IntrinsicSum Q c v s := by
    refine byz_add w cells fixed ?_ columns read units
    rintro _ _ _ _ hi col ⟨_,eval,r,root,rv⟩ ue
    have rc := byz_root_same w hp am_refl am_refl root (bza_column w hi eval col)
    exact (ag_rows w rc am_refl (am_rev ue)).mp rv
  exact (an_group w).cancel ca cv (am_rev sp)

#print axioms bza_column
#print axioms bza_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
