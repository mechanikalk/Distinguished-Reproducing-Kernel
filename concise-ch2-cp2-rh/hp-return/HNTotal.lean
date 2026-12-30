import HNObserve
import HNAdvance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c s : X}
variable {α : Type} {I J : α → Prop} {j : α}
variable {F G : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ : α → X}
variable {N : (X × (α → X)) × (X × (α → X))}
variable {Δ : ((X × (α → X)) × (X × (α → X))) →
    ((X × (α → X)) × (X × (α → X))) → Prop}
variable {𝒞 : ((((X × (α → X)) × (X × (α → X))) →
    ((X × (α → X)) × (X × (α → X))) → Prop) → X → Prop) → Prop}

theorem hn_total_has (w : rw_marked Q e o f M D P) (idx : IndexSum Q o J G) :
    HNHas (HNView Q e o I F R N) (HNRead Q e o G φ) := by
  intro Δ view
  obtain ⟨U,V,uv⟩ := view.1
  have blind := view.2.1 U V uv
  obtain ⟨a,ua⟩ := ht_read_total (A:=U.1) (B:=(e,φ)) w idx (ho_valid blind.1).1 am_unit
  obtain ⟨b,vb⟩ := ht_read_total (A:=V.1) (B:=(e,φ)) w idx (ho_valid blind.2.1).1 am_unit
  obtain ⟨c,bc⟩ := (an_group w).reversible.onto b a
  exact ⟨c,U,V,a,b,uv,ua,vb,bc⟩

/-- The earlier total, the new coordinate and the combined total may each
    use different observers from the same family. Their weighted rows agree.
    The second argument of the pairing contributes the conjugate weight. -/
theorem hn_total_step (w : rw_marked Q e o f M D P) (idx : IndexSum Q o J G)
    (sub : ∀ i, J i → I i) (hj : I j) (star : am_star Q e o (φ j) s)
    (view : HNView Q e o I F R N Δ) (prev : HNRead Q e o G φ Δ a)
    (last : HNTimes Q e o s (HNInput Q e o j) Δ b)
    (both : HNRead Q e o (SumNext Q G j) φ Δ c) : IntrinsicSum Q a b c := by
  obtain ⟨A,B,m,n,ab,ma,nb,na⟩ := prev
  obtain ⟨d,⟨Y,Z,x,y,yz,yx,zy,u,v,xu,yv,vd⟩,sd⟩ := last
  obtain ⟨U,V,p,q,uv,up,vq,qc⟩ := both
  obtain ⟨p₀,p₁,oldU,newU,pp⟩ := hk_split w up
  obtain ⟨q₀,q₁,oldV,newV,qq⟩ := hk_split w vq
  obtain ⟨au,bv⟩ := view.2.2 A B U V ab uv
  have mp := hk_read_change w idx (fun i hi => au.1 i (sub i hi)) ma oldU
  have nq := hk_read_change w idx (fun i hi => bv.1 i (sub i hi)) nb oldV
  have qa := (ag_rows w nq am_refl mp).mp na
  obtain ⟨yu,zv⟩ := view.2.2 Y Z U V yz uv
  obtain ⟨x',ux,_⟩ := am_total w (hk_weights w up).1 (U.1.2 j)
  obtain ⟨y',vy,_⟩ := am_total w (hk_weights w vq).1 (V.1.2 j)
  obtain ⟨r,su,_⟩ := am_total w (ad_axis w sd) u
  obtain ⟨t,sv,_⟩ := am_total w (ad_axis w sd) v
  have unit := am_one_right w (am_star_axis w star)
  have rp := ap_unique w (ap_compat w (aq_second w xu star unit su)
    (yu.1 j hj x x' yx ux) am_refl am_refl) (newU x' (φ j) ux am_one_left)
  have tq := ap_unique w (ap_compat w (aq_second w yv star unit sv)
    (zv.1 j hj y y' zy vy) am_refl am_refl) (newV y' (φ j) vy am_one_left)
  have qb := (ag_rows w tq am_refl rp).mp (ag_distrib w vd sv sd su)
  have grp := an_group w
  obtain ⟨k,ak⟩ := grp.reversible.toProbeSum.total a b
  have kc := grp.cancel (raq_medial w qa qb qq ak pp) qc am_refl
  exact (ag_rows w am_refl am_refl kc).mp ak

/-- Closure of the individual input readings implies closure of the
    pairing against any scalar table on a subfamily of the places. -/
theorem hn_total (w : rw_marked Q e o f M D P) (idx : IndexSum Q o J G)
    (sub : ∀ j, J j → I j) (axis : HKAxis Q e J φ)
    (closed : HNClosed Q e o (HNView Q e o I F R N) (HNTwice Q e o F R) 𝒞)
    (pos : ∀ j, J j → 𝒞 (HNInput Q e o j)) : 𝒞 (HNRead Q e o G φ) := by
  refine (idx (fun S H => IndexSum Q o S H ∧
    ((∀ j, S j → I j) → HKAxis Q e S φ → (∀ j, S j → 𝒞 (HNInput Q e o j)) →
      𝒞 (HNRead Q e o H φ))) ?_ ?_).2 sub axis pos
  · refine ⟨index_empty,?_⟩
    intro _ _ _
    refine closed.1 _ ?_
    rintro _ _ c ⟨U,V,a,b,_,ua,vb,bc⟩
    have grp := an_group w
    exact grp.cancel bc (grp.reversible.toProbeSum.zero (ra_origin w) b).2
      (am_trans (hk_empty w ua) (am_rev (hk_empty w vb)))
  rintro S H j ⟨old,ih⟩ out
  refine ⟨index_next old out,?_⟩
  intro below along all
  have earlier : ∀ i, S i → I i := fun i hi => below i (.inl hi)
  have prev := ih earlier (fun i hi => along i (.inl hi)) (fun i hi => all i (.inl hi))
  have hj := below j (.inr rfl)
  obtain ⟨s,rs,star,_⟩ := am_star_total w (along j (.inr rfl))
  have has : HNHas (HNView Q e o I F R N) (HNInput Q e o j) := by
    intro Δ view
    obtain ⟨U,V,uv⟩ := view.1
    have blind := view.2.1 U V uv
    obtain ⟨x,ux,_⟩ := am_total w (ho_valid blind.1).1 (U.1.2 j)
    obtain ⟨y,vy,_⟩ := am_total w (ho_valid blind.2.1).1 (V.1.2 j)
    obtain ⟨a,gap⟩ := hn_gap w x y
    exact ⟨a,U,V,x,y,uv,ux,vy,gap⟩
  have rows : HNEq Q (HNView Q e o I F R N) (HNInput Q e o j) (HNInput Q e o j) := by
    rintro Δ view a b ⟨U,V,x,y,uv,ux,vy,one⟩ ⟨Y,Z,r,t,yz,yr,zt,two⟩
    obtain ⟨uy,vz⟩ := view.2.2 U V Y Z uv yz
    exact hn_gap_same w one two (uy.1 j hj _ _ ux yr) (vz.1 j hj _ _ vy zt)
  have last := hn_advance_weight w closed rs (all j (.inr rfl)) has rows
  refine closed.2.1 _ _ _ prev last (hn_total_has w old) (hn_times w rs has) ?_
  intro Δ view a b c first single both
  exact hn_total_step w old earlier hj star view first single both

#print axioms hn_total_has
#print axioms hn_total_step
#print axioms hn_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
