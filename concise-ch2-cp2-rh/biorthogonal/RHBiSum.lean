import RHBiUnique


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

theorem bi_relabel (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (hi : I α)
    {R S : ι → X → Prop} (h : H R x)
    (map : ∀ i t, I i → R i t → S i t) (xy : SameRow Q x y) : H S y := by
  have step := index_map sum h map
  refine sum (fun J F => J α → F S x → F S y) (fun h => h.elim) ?_ hi step
  rintro J F i _ _ _ ⟨u,v,p,q,r⟩
  exact ⟨u,v,p,q,(ag_rows w am_refl am_refl xy).mp r⟩

/-- Reassociation of a nonempty sum accepts any representative of the
    result. During the induction the empty sum retains its literal output. -/
theorem bi_sum_scale (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (hi : I α)
    {R S : ι → X → Prop} (h : H R x) (ax : am_mul Q e o a x y)
    (step : ∀ i b c, I i → R i b → am_mul Q e o a b c → S i c) : H S y := by
  have ra := ad_axis w ax
  have gen : ∃ z, H S z ∧ am_mul Q e o a x z := by
    refine sum (fun J F => (∀ i b c, J i → R i b → am_mul Q e o a b c → S i c) →
      ∀ x, F R x → ∃ z, F S z ∧ am_mul Q e o a x z) ?_ ?_ step x h
    · intro _ x hx
      cases hx
      exact ⟨o,rfl,am_zero_right w ra⟩
    rintro J F i ih _ all x ⟨b,c,p,q,bc⟩
    obtain ⟨u,s,m⟩ := ih (fun j d t hj => all j d t (.inl hj)) b p
    obtain ⟨v,n,_⟩ := am_total w ra c
    obtain ⟨z,g,_⟩ := am_total w ra x
    exact ⟨z,⟨u,v,s,all i c v (.inr rfl) q n,ag_distrib w bc m n g⟩,g⟩
  obtain ⟨z,k,p⟩ := gen
  exact bi_relabel w sum hi k (fun _ _ _ v => v) (am_congr w p ax am_refl am_refl)

theorem bi_sum_add (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (hi : I α)
    {R S : ι → X → Prop} (left : H R a) (right : H S b)
    (add : IntrinsicSum Q a b t) :
    H (fun i z => ∃ x y, R i x ∧ S i y ∧ IntrinsicSum Q x y z) t := by
  let L := fun i z => ∃ x y, R i x ∧ S i y ∧ IntrinsicSum Q x y z
  have gen : ∃ c, H L c ∧ IntrinsicSum Q a b c := by
    refine sum (fun _ F => ∀ a b, F R a → F S b → ∃ c, F L c ∧ IntrinsicSum Q a b c)
      ?_ ?_ a b left right
    · intro a b ha hb
      cases ha
      cases hb
      exact ⟨o,rfl,((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩
    rintro _ _ i ih _ u v ⟨p,q,hp,hq,pq⟩ ⟨r,s,hr,hs,rs⟩
    obtain ⟨k,f,pr⟩ := ih p r hp hr
    obtain ⟨l,qs⟩ := (an_group w).reversible.toProbeSum.total q s
    obtain ⟨c,uv⟩ := (an_group w).reversible.toProbeSum.total u v
    exact ⟨c,⟨k,l,f,⟨q,s,hq,hs,qs⟩,raq_medial w pq rs pr qs uv⟩,uv⟩
  obtain ⟨z,h,s⟩ := gen
  exact bi_relabel w sum hi h (fun _ _ _ v => v) ((an_group w).single s add)

#print axioms bi_relabel
#print axioms bi_sum_scale
#print axioms bi_sum_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
