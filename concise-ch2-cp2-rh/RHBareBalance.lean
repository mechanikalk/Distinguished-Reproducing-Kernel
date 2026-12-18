import RHBareProbes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- The two minors have a common probe factor. Consequently
    the change of area is independent of all four arguments.
    The statement remains true when both minors vanish. -/
theorem bare_scale (w : rw_marked Q e o f M D P) (loop : Q e e)
    (base : hs_pair Q e o true e x e y d) (cube : hs_cube Q e o d c)
    (ui : ContactColumn Q x y u i) (vj : ContactColumn Q x y v j) (k l : X) :
    ∃ a b, Aligned Q e a ∧ am_mul Q e o c a b ∧
      (∀ p z, ContactMinor Q u v k l p z ↔ am_mul Q e o a p z) ∧
      (∀ p z, ContactMinor Q i j k l p z ↔ am_mul Q e o b p z) := by
  obtain ⟨n,rn,test⟩ := bare_probes w loop k l
  obtain ⟨m,uv⟩ := wa_total w u v
  have axis := (cube_input w cube).2
  obtain ⟨t,ct,_⟩ := am_total w axis m
  have ij := back_area w base uv ((bare_column w loop).mp ui) ((bare_column w loop).mp vj) cube ct
  obtain ⟨a,ma,_⟩ := am_total w (wa_aligned w uv) n
  obtain ⟨b,tb,_⟩ := am_total w (wa_aligned w ij) n
  obtain ⟨q,cq,_⟩ := am_total w axis a
  have bq := am_assoc w ct ma tb cq
  exact ⟨a,b,am_closed w ma rn,am_move w cq am_refl am_refl (am_rev bq),
    test u v m a uv ma,test i j t b ij tb⟩

/-- Any one successful comparison forces the same answer. -/
theorem bare_cancel (w : rw_marked Q e o f M D P) (loop : Q e e)
    (base : hs_pair Q e o true e x e y d) (cube : hs_cube Q e o d c) (hit : ContactArea Q x y p z) :
    am_mul Q e o c p z := by
  obtain ⟨u,v,k,l,i,j,r,s,ui,vj,rs,⟨a,sa⟩,t,zt,pt⟩ := hit
  obtain ⟨a,b,ra,ca,left,right⟩ := bare_scale w loop base cube ui vj k l
  have na : ¬ SameRow Q a o :=
    fun h => (am_is_zero w).mpr ((am_zero w ((left r s).mp rs)).mpr (.inl h)) _ sa
  obtain ⟨q,cq,_⟩ := am_total w (ad_axis w ca) p
  obtain ⟨h,ah,_⟩ := am_total w ra q
  have th := am_assoc w (aq_comm w ca ra) cq ((right p t).mp pt) ah
  have zq := (am_cancel w na ((left z t).mp zt) ah).mpr th
  exact am_move w cq am_refl am_refl (am_rev zq)

/-- The answer also passes every comparison, including tests
    with repeated or dependent columns and silent probes. -/
theorem bare_all (w : rw_marked Q e o f M D P) (loop : Q e e)
    (base : hs_pair Q e o true e x e y d) (cube : hs_cube Q e o d c) (cp : am_mul Q e o c p z) :
    ∀ u v k l i j, ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t := by
  intro u v k l i j ui vj
  obtain ⟨a,b,ra,ca,left,right⟩ := bare_scale w loop base cube ui vj k l
  obtain ⟨t,az,_⟩ := am_total w ra z
  have bp := am_compose w (aq_comm w ca ra) cp az
  exact ⟨t,(left z t).mpr az,(right p t).mpr bp⟩

#print axioms bare_scale
#print axioms bare_cancel
#print axioms bare_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
