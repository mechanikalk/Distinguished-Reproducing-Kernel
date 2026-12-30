import BMvReturn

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

/-- At a positive cut the unit already gives a positive contribution.
    The loss is nonzero exactly when the same prefix has a negative entry. -/
theorem bng_cut (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (loss : BClLoss Q e o G m a x c) :
    ¬ SameRow Q c o ↔ ∃ d y, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      Within Q e o d m ∧ G d y ∧ Smaller Q e o y o := by
  refine ⟨bmd_extract_cut w data hm nm loss,?_⟩
  rintro ⟨d,y,hd,nd,dm,dy,z,hz,nz,yz⟩ co
  have charged : ∀ (H : X → X → Prop) i b r, BOData Q e o H →
      rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i m →
      rc_count Q e o b → ¬ SameRow Q b o → H i b →
      BOTotal Q e o (fun j v => BNpPart Q e o H j j v) m r →
      ¬ IntrinsicSum Q r r o := by
    intro H i b r src hi ni im hb nb hit total rr
    have part := bmag_part_data w src
    obtain ⟨t,scan⟩ := (bo_sum_data w part).1 m hm nm
    have bt := bnp_sum_hit w part (fun _ _ _ _ => bnp_count w) hm scan hi ni im
      (show BNpPart Q e o H i i b from
        .inr ⟨e,b,count_one w,am_one_right w (cd_axis w hi),hit,.inl ⟨hb,am_one_left⟩⟩)
    have tr := bnp_sum_hit w (bo_sum_data w part)
      (fun _ _ _ _ earlier => (biv_seen w earlier (fun _ _ _ _ _ => bnp_count w)).1)
      hm total hm nm (bo_inside w) scan
    obtain ⟨k,hk,bk⟩ := within_trans w bt tr
    have pos := roc_nonnegative w (count_add w hb hk bk)
    have ro := (ro_proper w pos pos rr).1
    exact nb (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hk)
      ((ag_rows w am_refl am_refl ro).mp bk)).1
  obtain ⟨u,left⟩ := (bo_sum_data w (bo_sum_data w (bmag_part_data w data))).1 m hm nm
  obtain ⟨v,right⟩ :=
    (bo_sum_data w (bo_sum_data w (bmag_part_data w (bnp_flip w data)))).1 m hm nm
  obtain ⟨cost,⟨_,s,read,sign⟩,_,xc⟩ := loss
  obtain ⟨uv,signed⟩ := bcl_parts w data left right cost
  have sv := signed s read
  have grp := an_group w
  rcases sign with sx|xs
  · obtain ⟨l,vv⟩ := grp.reversible.toProbeSum.total v v
    have lc := grp.cancel ((ag_rows w sx am_refl am_refl).mp (az_rotate w sv vv uv)) xc am_refl
    exact charged _ d z v (bnp_flip w data) hd nd dm hz nz ⟨y,dy,yz⟩ right
      ((ag_rows w am_refl am_refl (am_trans lc co)).mp vv)
  obtain ⟨l,uu⟩ := grp.reversible.toProbeSum.total u u
  have xu := az_rotate w xs sv (grp.reversible.toProbeSum.zero (ra_origin w) v).1
  have lc := grp.cancel (az_rotate w xu uu (an_swap w uv)) xc am_refl
  exact charged _ e e u data (count_one w) (am_one_live w) (be_pos w hm nm)
    (count_one w) (am_one_live w) unit left ((ag_rows w am_refl am_refl (am_trans lc co)).mp uu)

#print axioms bng_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
