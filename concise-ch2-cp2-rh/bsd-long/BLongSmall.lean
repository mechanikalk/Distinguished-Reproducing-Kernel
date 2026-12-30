import BLongPrice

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

/-- The discrepancy divided by l r⁴ tends to zero at every
    depth of the actual curve. The cutoff precedes the clearing. -/
theorem blong_small (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧
      ∀ a r n l t E s v u, rc_count Q e o a → IntrinsicSum Q a e r → Within Q e o b r →
        am_mul Q e o r r n → am_mul Q e o n r t → rc_count Q e o l → BACovers Q e o r l →
        BLongError Q e o G a r n l t E → am_mul Q e o n n s →
        am_mul Q e o k E v → am_mul Q e o l s u → Box Q e o v u := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have plus := (an_group w).reversible.toProbeSum.total
  intro k hk nk
  obtain ⟨m,kk⟩ := plus k k
  have hm := count_add w hk hk kk
  have nm : ¬ SameRow Q m o := by
    intro mo
    exact nk (ro_proper w (roc_nonnegative w hk) (roc_nonnegative w hk)
      ((ag_rows w am_refl am_refl mo).mp kk)).1
  obtain ⟨b,hb,small⟩ := bmag_small w hA hB mask nh path m hm nm
  refine ⟨b,hb,?_⟩
  intro a r n l t E s v u ha ar br rr nt hl cover err nn ke ls
  have hr := rc_succ ha ar
  have hn := count_mul w hr hr rr
  obtain ⟨y,size⟩ := bo_exists w (bmag_size_data w data) (rc_null am_refl) hr
  have hy := (biv_seen w size (fun _ _ _ _ _ term => term.1)).1
  obtain ⟨d,hd,my⟩ := cd_mul w hm hy
  have dn := bk_upper w (small r y d n hr (roc_live w ha ar) br size my rr)
  obtain ⟨c,ll⟩ := plus l l
  obtain ⟨p,hp,nl⟩ := cd_mul w hn hl
  obtain ⟨g,hg,nc⟩ := cd_mul w hn (count_add w hl hl ll)
  obtain ⟨f',_,gy⟩ := cd_mul w hg hy
  have box := blong_price w data ha ar rr nt hl cover err size ll nc gy
  have pp := ag_distrib w ll nl nl nc
  obtain ⟨j,hj,pk⟩ := cd_mul w hp hk
  obtain ⟨z,hz,pm⟩ := cd_mul w hp hm
  have jj := ag_distrib w kk pk pk pm
  obtain ⟨b',_,kg⟩ := cd_mul w hk hg
  have kp := aq_comm w pk (cd_axis w hk)
  have kg' := am_move w kg am_refl am_refl ((an_group w).single (ag_distrib w pp kp kp kg) jj)
  obtain ⟨q,_,pd⟩ := cd_mul w hp hd
  have kf := bhc_assoc w kg' gy (am_compose w pm my pd)
  have pn := am_compose w (aq_comm w nl (cd_axis w hl)) nn ls
  exact be_extent w (be_mono w hp dn pd pn)
    (bq_box_mul w ⟨k,hk,bo_inside w,.inl am_refl⟩ box ke kf)

#print axioms blong_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
