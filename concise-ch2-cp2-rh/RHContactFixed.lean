import RHContactMirror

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

/-- The unique reflected coefficient, specified by incidence alone.
    Its root is the adjoint of the complementary root. The last tests
    distinguish transport of the two slots from a simultaneous return. -/
def ReflectionLaws (Q : X → X → Prop) (e o p n A B : X) (K L : X → X → X → Prop) : Prop :=
  ∃ C u v j r t, Aligned Q e C ∧ ¬ SameRow Q C A ∧
    IntrinsicSum Q B r A ∧ am_mul Q e o u r A ∧ am_mul Q e o u v n ∧
    am_star Q e o v j ∧ IntrinsicSum Q C t A ∧ am_mul Q e o j t A ∧
    Reflects Q e o p A B C ∧ Reflects Q e o p A C B ∧
    (∀ E, Aligned Q e E → (Reflects Q e o p A B E ↔ E=C)) ∧
    (∀ E, Aligned Q e E → (Reflects Q e o p A C E ↔ E=B)) ∧
    MixedTransport Q (DeletionAction Q e o p A B) (DeletionAction Q e o p A C) K L ∧
    (B=C ↔ am_star Q e o u v) ∧
    (B=C ↔ Reflects Q e o p A B B) ∧
    (B=C ↔ pmv_pair Q (DeletionAction Q e o p A B) (DeletionAction Q e o p A B)) ∧
    (B=C ↔ hs_central K (DeletionAction Q e o p A B) ∧ hs_central L (DeletionAction Q e o p A B))

theorem reflection_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (np : ¬ SameRow Q p o) (pn : NormAt Q e o p n)
    (rA : Aligned Q e A) (nA : ¬ SameRow Q A o) (rB : Aligned Q e B) (diff : ¬ SameRow Q B A) :
    ReflectionLaws Q e o p n A B K L := by
  have rp : Aligned Q e p := by
    obtain ⟨_,h,_⟩ := pn
    exact am_star_axis w h
  obtain ⟨u,ru,nu,one⟩ := recover_removed w pin rA nA rB diff
  obtain ⟨B',r,_,br,ur,_⟩ := deletion_data w pin rA ru nu
  have eq := one B' r br ur
  subst B'
  obtain ⟨a,au⟩ := ap_divide w ru rp nu
  obtain ⟨v,vu⟩ := ap_divide w ru (norm_pair_axis w pn).1 nu
  have uv := aq_comm w vu ru
  obtain ⟨j,rj,vj,jv,_⟩ := am_star_total w (ad_axis w vu)
  have nn := fun h => np ((norm_zero w pn).mp h)
  have nj := fun h => nn ((am_zero w vu).mpr (.inl (am_star_congr w jv am_star_zero h)))
  obtain ⟨b,bj⟩ := ap_divide w rj rp nj
  obtain ⟨C,t,rC,ct,jt,_⟩ := deletion_data w pin rA rj nj
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have diff' : ¬ SameRow Q C A := fun ca =>
    nA ((am_zero w jt).mpr (.inr ((an_group w).cancel ct (zero C).2 (am_rev ca))))
  obtain ⟨d,_,bd,_⟩ := am_star_total w (ad_axis w bj)
  have left := read_action w rA nA br ur au
  have right := read_action w rA nA ct jt bj
  have da := reflected_product w np pn au uv vj bj bd
  obtain ⟨pair,all⟩ := contact_mixed w pin k' l' bd left right
  have bc : Reflects Q e o p A B C := pair.mpr da
  have cb := reflects_swap w bc
  have fixed : B=C ↔ Reflects Q e o p A B B :=
    ⟨fun eq => eq.symm ▸ bc,fun bb => reflected_unique w pin rp np rA nA rB rB rC bb bc⟩
  obtain ⟨motion,center⟩ := contact_diagonal w pin k' l' (ad_axis w au) left
  refine ⟨C,u,v,j,r,t,rC,diff',br,ur,uv,vj,ct,jt,bc,cb,?_,?_,all.mp bc,?_,
    fixed,fixed.trans motion,fixed.trans center⟩
  · intro E rE
    exact ⟨fun be => reflected_unique w pin rp np rA nA rB rE rC be bc,fun eq => eq.symm ▸ bc⟩
  · intro E rE
    exact ⟨fun ce => reflected_unique w pin rp np rA nA rC rE rB ce cb,fun eq => eq.symm ▸ cb⟩
  apply Iff.trans _ (quotient_norm w np pn au uv)
  have action := (fixed.trans center).trans (graph_center w k' l' (ad_axis w au) left).symm
  obtain ⟨m,_,am',_⟩ := am_star_total w (ad_axis w au)
  exact ⟨fun eq => ⟨m,am',(unit_central_both w k' l' am').mpr (action.mp eq)⟩,
    fun norm => action.mpr ((norm_is_center w k' l' norm).mp am_refl)⟩

#print axioms reflection_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
