import HYChoose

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
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {U V : X × (α → X)}

/-- Add the weighted entries at the tested positions. A single table
    with unit weight then adds the readings against every valid test. -/
theorem hy_read (w : rw_marked Q e o f M D P)
    (idx : IndexSum Q o I F) (choose : HYChoose I X)
    (ru : Aligned Q e U.1) (rv : Aligned Q e V.1) :
    ∃ A : X × (α → X), Aligned Q e A.1 ∧
      ∀ B : X × (α → X), Aligned Q e B.1 → ∀ x y z,
        HTRead Q e o F U B x → HTRead Q e o F V B y → HTRead Q e o F A B z →
        IntrinsicSum Q x y z := by
  let T := fun (j : α) (t : X) => ∃ u v, am_mul Q e o U.1 (U.2 j) u ∧
    am_mul Q e o V.1 (V.2 j) v ∧ IntrinsicSum Q u v t
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨φ,entries⟩ := choose T (by
    intro j _
    obtain ⟨u,hu,_⟩ := am_total w ru (U.2 j)
    obtain ⟨v,hv,_⟩ := am_total w rv (V.2 j)
    obtain ⟨t,uv⟩ := plus u v
    exact ⟨t,u,v,hu,hv,uv⟩)
  refine ⟨(e,φ),am_unit,?_⟩
  intro B rb
  refine idx (fun J G => (∀ j, J j → T j (φ j)) → ∀ x y z,
    HTRead Q e o G U B x → HTRead Q e o G V B y → HTRead Q e o G (e,φ) B z →
    IntrinsicSum Q x y z) ?_ ?_ entries
  · intro _ _ _ _ left right both
    exact (ag_rows w (hk_empty w left) (hk_empty w right) (hk_empty w both)).mpr
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  intro J G j ih _ all x y z left right both
  obtain ⟨_,p,oldU,lastU,up⟩ := hk_split w left
  obtain ⟨_,q,oldV,lastV,vq⟩ := hk_split w right
  obtain ⟨_,_,oldA,lastA,ar⟩ := hk_split w both
  have prev := ih (fun i hi => all i (.inl hi)) _ _ _ oldU oldV oldA
  obtain ⟨u,v,hu,hv,uv⟩ := all j (.inr rfl)
  obtain ⟨b,hb,_⟩ := am_total w rb (B.2 j)
  obtain ⟨_,pq⟩ := plus p q
  have same := ap_unique w (ap_add w (lastU u b hu hb) (lastV v b hv hb) uv pq)
    (lastA (φ j) b am_one_left hb)
  exact raq_medial w prev ((ag_rows w am_refl am_refl same).mp pq) up vq ar

#print axioms hy_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
