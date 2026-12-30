import RHCutUniqueValue

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {U₁ U₂ V₁ V₂ W₁ W₂ : X → Prop} {k' j' : X}

/-- The complementary factors u=1/n and v=1−1/n give two
    contributions at the next orders whose sum is the old term. -/
theorem cut_split_term (w : rw_marked Q e o f M D P) (sk : IntrinsicSum Q k e k') (sj : IntrinsicSum Q j e j')
    (term : CutWeight Q e o K k j c t) :
    ∃ x y, CutWeight Q e o K k' j c x ∧ CutWeight Q e o K k j' c y ∧
      IntrinsicSum Q x y t := by
  obtain ⟨n,u,v,a,b,g,h,pn,read,nu,uv,uk,vj,ab,uu,hg⟩ := term
  have ru := ad_axis w uu
  have rv := az_diff_axis w ru am_unit uv
  obtain ⟨A,ua,_⟩ := am_total w ru a
  obtain ⟨B,vb,_⟩ := am_total w rv b
  obtain ⟨p,ug,_⟩ := am_total w ru g
  obtain ⟨q,vg,_⟩ := am_total w rv g
  obtain ⟨x,hp,_⟩ := am_total w (ad_axis w hg) p
  obtain ⟨y,hq,_⟩ := am_total w (ad_axis w hg) q
  have Ab := am_compose w ua ab ug
  have aB := aq_comm w (am_compose w vb (aq_comm w ab (rpow_axis w vj)) vg) (ad_axis w ab)
  have pq := ad_right w (an_group w) uv ug vg am_one_left
  exact ⟨x,y,⟨n,u,v,A,b,p,h,pn,read,nu,uv,rpow_succ uk sk ua,vj,Ab,uu,hp⟩,
    ⟨n,u,v,a,B,q,h,pn,read,nu,uv,uk,rpow_succ vj sj vb,aB,uu,hq⟩,
    ag_distrib w pq hp hq hg⟩

/-- The two observations use the same diagonal at every step. -/
theorem cut_split_sum (w : rw_marked Q e o f M D P) (sk : IntrinsicSum Q k e k') (sj : IntrinsicSum Q j e j')
    (sum : CutSum Q e o K k j n s) :
    ∃ x y, CutSum Q e o K k' j n x ∧ CutSum Q e o K k j' n y ∧ IntrinsicSum Q x y s := by
  refine cut_induct sum (fun n s => ∃ x y, CutSum Q e o K k' j n x ∧
    CutSum Q e o K k j' n y ∧ IntrinsicSum Q x y s) ?_ ?_
  · intro n s no so
    exact ⟨s,o,⟨fun a => SameRow Q a o,fun _ init _ => init n no,so⟩,
      ⟨fun a => SameRow Q a o,fun _ init _ => init n no,am_refl⟩,
      (an_group w).reversible.toProbeSum.zero (ra_origin w) s |>.2⟩
  rintro _ _ _ _ _ _ _ _ ⟨x,y,px,py,xy⟩ step read term add
  obtain ⟨p,q,tp,tq,pq⟩ := cut_split_term w sk sj term
  obtain ⟨u,xp⟩ := (an_group w).reversible.toProbeSum.total x p
  obtain ⟨v,yq⟩ := (an_group w).reversible.toProbeSum.total y q
  exact ⟨u,v,cut_next px step read tp xp,cut_next py step read tq yq,
    raq_medial w xy pq xp yq add⟩

#print axioms cut_split_term
#print axioms cut_split_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
