import RHContactProduct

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}

variable {R R' : X → X → Prop}

/-- Let uv=N(p), au=p and b v*=p. Then b* a=1 without assuming
    any reality condition on either root. -/
theorem reflected_product (w : rw_marked Q e o f M D P)
    (np : ¬ SameRow Q p o) (pn : NormAt Q e o p n)
    (au : am_mul Q e o a u p) (uv : am_mul Q e o u v n)
    (vj : am_star Q e o v j) (bj : am_mul Q e o b j p)
    (bd : am_star Q e o b d) : am_mul Q e o d a e := by
  obtain ⟨r,pr,pp⟩ := pn
  have dv := mul_star w bj bd (am_star_rev w vj) pr
  obtain ⟨z,ad,_⟩ := am_total w (ad_axis w au) d
  have zn := aq_quad w au dv ad uv pp
  have rn := am_closed w pp (am_star_axis w (am_star_rev w pr))
  have nn := fun h => np ((norm_zero w ⟨r,pr,pp⟩).mp h)
  have ze := (am_cancel w nn (aq_comm w zn rn) (am_one_right w rn)).mpr am_refl
  exact am_reverse w (am_move w ad am_refl am_refl ze)

/-- Each nonzero scalar has an actual deletion coefficient at any live
    prime and reference. This includes scalars that are not isometries. -/
theorem realize_deletion (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rp : Aligned Q e p) (np : ¬ SameRow Q p o) (rA : Aligned Q e A) (nA : ¬ SameRow Q A o)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o) :
    ∃ B, Aligned Q e B ∧ ¬ SameRow Q B A ∧
      ∀ x y, DeletionAction Q e o p A B x y ↔ am_mul Q e o a x y := by
  obtain ⟨u,ua⟩ := ap_divide w ra rp na
  have nu := fun h => np ((am_zero w ua).mpr (.inl h))
  obtain ⟨B,r,rB,br,ur,_⟩ := deletion_data w pin rA (ad_axis w ua) nu
  refine ⟨B,rB,?_,read_action w rA nA br ur (aq_comm w ua ra)⟩
  intro ba
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact nA ((am_zero w ur).mpr (.inr ((an_group w).cancel br (zero B).2 (am_rev ba))))

/-- A common live scalar multiplier at the unit identifies the deleted
    coefficient, even if the other candidate is the original reference. -/
theorem deletion_injective (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (np : ¬ SameRow Q p o) (rC : Aligned Q e C)
    (xb : DeletionAction Q e o p A B e a) (xc : DeletionAction Q e o p A C e a) : B=C := by
  obtain ⟨i,t,m,bi,pi,ma,me⟩ := xb
  obtain ⟨j,s,l,cj,pj,la,le⟩ := xc
  have ml := am_congr w (am_one_right w (ad_axis w me)) me am_refl am_refl
  have ll := am_congr w (am_one_right w (ad_axis w le)) le am_refl am_refl
  have ts := am_congr w ma la (am_trans ml (am_rev ll)) am_refl
  have ij := (am_cancel w np pi pj).mpr ts
  exact pin (rw_exact pin rC) ((an_group w).cancel (an_swap w ((ag_rows w am_refl ij am_refl).mp bi))
    (an_swap w cj) am_refl)

/-- A reflected coefficient is specified only by the survival of one contact. -/
def Reflects (Q : X → X → Prop) (e o p A B C : X) : Prop :=
  Survives Q (DeletionAction Q e o p A B) (DeletionAction Q e o p A C)

theorem reflects_swap (w : rw_marked Q e o f M D P)
    (h : Reflects Q e o p A B C) : Reflects Q e o p A C B := by
  obtain ⟨x,y,u,v,xy,xu,yv,uv⟩ := h
  exact ⟨y,x,v,u,w.1 _ _ xy,yv,xu,w.1 _ _ uv⟩

theorem reflected_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rp : Aligned Q e p) (np : ¬ SameRow Q p o) (rA : Aligned Q e A) (nA : ¬ SameRow Q A o)
    (rB : Aligned Q e B) (rC : Aligned Q e C) (rE : Aligned Q e E)
    (bc : Reflects Q e o p A B C) (be : Reflects Q e o p A B E) : C=E := by
  obtain ⟨_,_,a,_,_,aA,_,l,_⟩ := deletion_total w pin rp rA rB nA
  obtain ⟨_,_,b,_,_,bA,_,r,_⟩ := deletion_total w pin rp rA rC nA
  obtain ⟨_,_,c,_,_,cA,_,s,_⟩ := deletion_total w pin rp rA rE nA
  obtain ⟨d,_,ad,_⟩ := am_star_total w (ad_axis w aA)
  obtain ⟨_,_,_,_,xy,xu,yv,uv⟩ := reflects_swap w bc
  have db := contact_force w pin ad ((r _ _).mp xu) ((l _ _).mp yv) xy uv
  obtain ⟨_,_,_,_,xy,xu,yv,uv⟩ := reflects_swap w be
  have dc := contact_force w pin ad ((s _ _).mp xu) ((l _ _).mp yv) xy uv
  have cb := (am_cancel w (reciprocal_live w dc) dc db).mpr am_refl
  exact deletion_injective w pin np rE ((r _ _).mpr (am_one_right w (ad_axis w bA)))
    ((s _ _).mpr (am_move w (am_one_right w (ad_axis w cA)) am_refl am_refl cb))

#print axioms reflected_product
#print axioms realize_deletion
#print axioms deletion_injective
#print axioms reflects_swap
#print axioms reflected_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
