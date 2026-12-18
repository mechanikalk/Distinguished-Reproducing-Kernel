import RHGapColumns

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
variable {A B C E F G H I J U V W Y Z : X}

/-- Alignment of the input and output rows is preserved without
    identifying any names. The trace lies on the same axis. -/
theorem gap_axes (w : rw_marked Q e o f M D P)
    (path : Columns Q e o S K L z x u h v g) (diag : Diagonal Q u v g t) :
    Aligned Q e u ∧ Aligned Q e v ∧ Aligned Q e t := by
  have axes : (Aligned Q e u ∧ Aligned Q e h) ∧ (Aligned Q e v ∧ Aligned Q e g) := by
    refine path (fun _ a b c d => (Aligned Q e a ∧ Aligned Q e b) ∧ (Aligned Q e c ∧ Aligned Q e d))
      ⟨⟨am_unit,am_unit⟩,am_null w,am_unit⟩ ?_
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨⟨ra,rb⟩,rc,rd⟩ _ one two
    exact ⟨norm_step_axes w ra rb one,norm_step_axes w rc rd two⟩
  obtain ⟨⟨ru,_⟩,rv,rg⟩ := axes
  obtain ⟨_,dg,td⟩ := diag
  exact ⟨ru,rv,az_diff_axis w (az_diff_axis w rg rv (an_swap w dg)) ru (an_swap w td)⟩

/-- Start the same path at (v,g−t), using the combination (v,−u).
    The terminal column is (0,−l), where l is the area and endpoint
    norm. Its final squared flux l² supplies l units of initial work.
    Thus t v* = (1+l) + z N(v) + C. -/
theorem gap_pair (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (col : Columns Q e o S K L z x u h v g)
    (diag : Diagonal Q u v g t) :
    (x=e ∧ u=e ∧ h=e ∧ v=o ∧ g=e ∧ IntrinsicSum Q e e t) ∨
    ∃ l k b m p a c, NormAt Q e o x l ∧ ro_positive Q e o l ∧ Area Q e o u h v g l ∧
      IntrinsicSum Q e l k ∧ ap_value Q e o t v b ∧ ap_value Q e o v v m ∧
      am_mul Q e o z m p ∧ IntrinsicSum Q k p a ∧ IntrinsicSum Q a c b ∧ WorkCone Q e o z c := by
  obtain ⟨_,lg,tl⟩ := diag
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  rcases gap_columns w hi eq k' l' rz col with
    ⟨xe,ue,he,vo,ge⟩|⟨l,nl,pl,area,⟨ru,_⟩,⟨rv,_⟩,⟨B,f',gv,ef,hf⟩,back⟩
  · subst x u h v g
    exact .inl ⟨rfl,rfl,rfl,rfl,rfl,ro_back w tl lg⟩
  obtain ⟨d,ud,_⟩ := group.inverse u
  have rd := az_diff_axis w ru (am_null w) ud
  obtain ⟨y,vd⟩ := total v d
  obtain ⟨j,ug⟩ := total u g
  have tv' := az_rotate w tl lg ug
  have ty := az_rotate w tv' vd (ro_back w (an_swap w ug) ud)
  obtain ⟨r,s,cu,ch,ih⟩ := back v d y rv rd vd
  obtain ⟨ro,ls⟩ := double_column w rv ud area cu ch
  have sr := ap_compat w (ap_null w (ra_origin w) s) am_refl (am_rev ro) am_refl
  have sl := ro_self w pl.1
  have rl := am_star_axis w sl
  obtain ⟨V,ll,_⟩ := am_total w rl l
  have neg : hs_sign Q o false l s := ls
  have ss := hs_pair_product w (ro_difference w sl am_star_zero ls)
    (signed_product_cancel w rl rl ll neg neg)
  obtain ⟨Y,m,p,A,U,E,yv,vv,zm,yp,al,ue,pe⟩ :=
    ih l V o V V o ll sr ss (zero V).1 (zero V).2 (gap_work w rz ro_zero)
  obtain ⟨b,tv,_⟩ := ap_total w t v
  obtain ⟨_,by'⟩ := total b Y
  have byB := (ag_rows w am_refl am_refl (ap_unique w (ap_add w tv yv ty by') gv)).mp by'
  obtain ⟨i,lp⟩ := total l p
  have yi := az_rotate w yp (an_swap w lp) al
  obtain ⟨q,ie⟩ := total i E
  have bq := ro_back w byB (az_rotate w yi ie ue)
  obtain ⟨k,el⟩ := total e l
  obtain ⟨a,kp⟩ := total k p
  obtain ⟨c,fe⟩ := total f' E
  exact .inr ⟨l,k,b,m,p,a,c,nl,pl,area,el,tv,vv,zm,kp,
    raq_medial w ef ie (az_rotate w el lp kp) fe bq,gap_add w hf pe fe⟩

#print axioms gap_axes
#print axioms gap_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
