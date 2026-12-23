import ArrowMeasurements

/-! Retained rows, simultaneous occurrence and the matched output operation. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Read the compact table, the partner on its matched open rows,
    and the partner on actual contacts of the inputs. Every member
    must be a cell output. No old member is included by fiat. -/
def CellOutputs (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (U' : X → Prop) (z : X) : Prop :=
  (∃ x y, U' x ∧ U' y ∧ K x y z) ∨
  (∃ u v, MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v z) ∨
  ∃ x y, U' x ∧ U' y ∧ Q x y ∧ L x y z

/-- Iterate starting with one unit row. No inclusion of a collection
    in its next observation is specified here. -/
def OutputAfter (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (n : X) (V' : X → Prop) : Prop :=
  ∀ F : X → (X → Prop) → Prop,
    (∀ i, SameRow Q i o → F i (SameRow Q e)) →
    (∀ i j W', F i W' → IntrinsicSum Q i e j →
      F j (CellOutputs Q e o K L W')) → F n V'

theorem thermal_output_map (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    {U' V' : X → Prop} (sub : ∀ z, U' z → V' z) :
    ∀ z, CellOutputs Q e o K L U' z → CellOutputs Q e o K L V' z := by
  have send : ∀ z, MatchedRows Q e o K L U' z → MatchedRows Q e o K L V' z := by
    rintro z ⟨ball,x,i,ux,xi,zi⟩
    exact ⟨ball,x,i,sub x ux,xi,zi⟩
  rintro z (⟨x,y,ux,uy,hit⟩|⟨x,y,ux,uy,hit⟩|⟨x,y,ux,uy,xy,hit⟩)
  · exact .inl ⟨x,y,sub x ux,sub y uy,hit⟩
  · exact .inr (.inl ⟨x,y,send x ux,send y uy,hit⟩)
  exact .inr (.inr ⟨x,y,sub x ux,sub y uy,xy,hit⟩)

/-- Work in a frame based at an arbitrary nonzero point. The
    coefficient on its perpendicular sets the excess squared radius. -/
theorem thermal_frame_offset (w : rw_marked Q e o f M D P) (ee : Q e e)
    (fr : PlaneFrame Q e o m d v) (pm : ro_positive Q e o m)
    (mp : am_mul Q e o m p e) (ab : am_star Q e o b b)
    (bb : am_mul Q e o b b a) (ma : am_mul Q e o m a g)
    (pg : IntrinsicSum Q p g t) :
    ∃ z j, Q d z ∧ ap_value Q e o z z t ∧ ap_value Q e o z v j ∧ am_mul Q e o m b j := by
  have rb := ad_axis w bb
  have inv := am_reverse w mp
  obtain ⟨j,mj,_⟩ := am_total w (ad_axis w mp) b
  obtain ⟨z,form⟩ := frame_sum_total w (ad_axis w inv) rb d v
  obtain ⟨zd,zv⟩ := frame_sum_read w fr form inv (aq_comm w mj rb)
  obtain ⟨_,_,pd,bv,add⟩ := form
  have zp := ah_right w zd (ro_self w (inverse_positive w pm mp).1) pd am_one_left
  have zg := ah_right w zv ab bv (am_compose w mj bb ma)
  exact ⟨z,j,w.1 _ _ ((thermal_contact_one w ee).mpr zd),ah_add_right w zp zg add pg,zv,mj⟩

/-- Every shell strictly above the inverse radius has two different
    contacts with d. The row d need not be scalar or self-adjoint. -/
theorem thermal_frame_split (w : rw_marked Q e o f M D P) (ee : Q e e)
    (two : IntrinsicSum Q e e r) (dd : ap_value Q e o d d m)
    (pm : ro_positive Q e o m) (mp : am_mul Q e o m p e) (pt : ro_less Q e o p t) :
    ∃ y z, Q d y ∧ Q d z ∧ ap_value Q e o y y t ∧ ap_value Q e o z z t ∧
      ¬ SameRow Q y z := by
  obtain ⟨v,fr,_⟩ := frame_complete w dd pm.2
  obtain ⟨g,pg,sum⟩ := pt
  obtain ⟨a,⟨⟨b,ab,bb⟩,na⟩,ma,_⟩ := thermal_divide w pm pg
  obtain ⟨c,bc⟩ := (an_group w).reversible.onto b o
  have neg : hs_sign Q o false b c := bc
  have ac := hs_sign_star w ab neg neg
  have cc := signed_product_cancel w (ad_axis w bb) (ad_axis w bb) bb neg neg
  obtain ⟨y,i,dy,yy,yv,mi⟩ := thermal_frame_offset w ee fr pm mp ab bb ma sum
  obtain ⟨z,j,dz,zz,zv,mj⟩ := thermal_frame_offset w ee fr pm mp ac cc ma sum
  refine ⟨y,z,dy,dz,yy,zz,?_⟩
  intro yz
  have ij := ap_unique w (ap_compat w yv yz am_refl am_refl) zv
  have eq := (am_cancel w pm.2 mi mj).mpr ij
  have bo := thermal_twice w two ((ag_rows w am_refl (am_rev eq) am_refl).mp bc)
  exact na ((am_zero w bb).mpr (.inl (((am_zero w bo).mp am_refl).resolve_left (ri_two_live w two))))

/-- All labels emitted by either face, with no restriction on inputs. -/
def TableLabels (K L : X → X → X → Prop) (z : X) : Prop :=
  ∃ x y, K x y z ∨ L x y z

/-- On a live output row the contact test can itself be an
    output row. In scalar notation the test is the adjoint of the
    inverse. The cube comes from the actual input label. -/
theorem thermal_mate_contact (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : TableLabels K L x) (live : ¬ Origin Q x) :
    ∃ t, TableLabels K L t ∧ Q x t := by
  obtain ⟨c,cx⟩ := repeat_label w kc lp hx
  obtain ⟨b,_,_,_,xb,_⟩ := am_inverse w (cube_input w cx).2
    (fun xo => live ((am_is_zero w).mpr xo))
  obtain ⟨a,ab⟩ := repeat_inverse w cx (.inr xb)
  obtain ⟨p,t,_,kt,bt⟩ := repeat_emit w kc ab
  exact ⟨t,⟨e,p,.inl kt⟩,(thermal_contact_one w ee).mpr (hs_pair_product w bt xb)⟩

/-- A unit diagonal on each input, or a unit compact diagonal
    on the partner output. Neither test names a blank row. -/
def LabelMate (K L : X → X → X → Prop) (e x t : X) : Prop :=
  (K x x e ∧ K t t e) ∨ ∃ b, L x t b ∧ K b b e

/-- Reading the compact diagonal of the returned partner label
    recovers ordinary contact on all points. -/
theorem thermal_mate_pole (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∃ b, L x t b ∧ K b b e) ↔ Q x t := by
  obtain ⟨unit,contact⟩ := thermal_contact_cell w ee kc lp
  constructor
  · rintro ⟨b,lb,kb⟩
    obtain ⟨a,c,r,pair,opp,shift,inv⟩ := (lp x t b).mp lb
    have ro := (ac_recip_zero w inv).mp ((shell_unit (x:=b) w kc lp).1.mp kb)
    exact (contact x t).1.mp ((lp x t o).mpr
      ⟨a,c,r,pair,opp,shift,.inl ⟨ro,am_refl⟩⟩)
  exact fun xt => ⟨o,(contact x t).1.mpr xt,unit⟩

/-- The first test restores exactly the pair of blank rows. -/
theorem thermal_mate_read (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    LabelMate K L e x t ↔ Q x t ∨ (Origin Q x ∧ Origin Q t) := by
  have blank (a : X) := (shell_unit (x:=a) w kc lp).1.trans (am_is_zero w).symm
  constructor
  · rintro (⟨kx,kt⟩|pole)
    · exact .inr ⟨(blank x).mp kx,(blank t).mp kt⟩
    exact .inl ((thermal_mate_pole w ee kc lp).mp pole)
  rintro (hit|⟨ox,ot⟩)
  · exact .inr ((thermal_mate_pole w ee kc lp).mpr hit)
  exact .inl ⟨(blank x).mpr ox,(blank t).mpr ot⟩

/-- The test is total on the emitted labels, including the blank.
    No decision procedure for the input collection is needed. -/
theorem thermal_mate_total (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : TableLabels K L x) : ∃ t, TableLabels K L t ∧ LabelMate K L e x t := by
  rcases ag_classify w x with ox|⟨a,xa⟩
  · exact ⟨x,hx,(thermal_mate_read w ee kc lp).mpr (.inr ⟨ox,ox⟩)⟩
  obtain ⟨t,ht,xt⟩ := thermal_mate_contact w ee kc lp hx (fun ox => ox a xa)
  exact ⟨t,ht,(thermal_mate_read w ee kc lp).mpr (.inl xt)⟩

/-- Even if the test point is arbitrary, two emitted rows
    passing the same test agree at every point. -/
theorem thermal_mate_single (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : TableLabels K L x) (hy : TableLabels K L y)
    (xt : LabelMate K L e x t) (yt : LabelMate K L e y t) : SameRow Q x y := by
  rcases (thermal_mate_read w ee kc lp).mp xt with a|⟨ox,ot⟩
  · rcases (thermal_mate_read w ee kc lp).mp yt with b|⟨_,ot⟩
    · obtain ⟨_,cx⟩ := repeat_label w kc lp hx
      obtain ⟨_,cy⟩ := repeat_label w kc lp hy
      exact (ac_level w (cube_input w cx).2 (cube_input w cy).2 b).mpr a
    exact (ot x (w.1 x t a)).elim
  rcases (thermal_mate_read w ee kc lp).mp yt with b|⟨oy,_⟩
  · exact (ot y (w.1 y t b)).elim
  exact am_trans ((am_is_zero w).mp ox) (am_rev ((am_is_zero w).mp oy))

/-- The first partner diagonal matching the compact unit has
    positive radius. Its perpendicular at the same radius also
    matches. Their mixed cell prints the unit again. -/
theorem thermal_output_frame (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let U' := SameRow Q e
    ∃ d u v m, K e e d ∧ L u u d ∧ L v v d ∧
      MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧
      ro_positive Q e o m ∧ ap_value Q e o u u m ∧ ap_value Q e o v v m ∧
      ap_value Q e o u v o ∧ ¬ SameRow Q u v ∧ L u v e := by
  intro U'
  obtain ⟨d,ed,_⟩ := (compact_entries w kc).2.2 e
  obtain ⟨u,mu,ud⟩ := thermal_matched_row w kc lp (U':=U') (x:=e) am_refl ed
  obtain ⟨m,uu,_⟩ := ap_total w u u
  have nm : ¬ SameRow Q m o := by
    intro zero
    have ue := (shell_unit (x:=u) w kc lp).2.mpr ((ah_anisotropic w uu).mp zero)
    have de := (partner_entries w lp).2.1 u u d e ud ue
    have hit := (kc e e e).mpr ((ac_move w am_refl am_refl de).1 ((kc _ _ _).mp ed))
    exact am_one_live w ((shell_unit (x:=e) w kc lp).1.mp hit)
  obtain ⟨v,⟨_,_,vv,uv⟩,_⟩ := frame_complete w uu nm
  obtain ⟨h,t,sh,ht,td⟩ := (hs_partner w).mp ((lp u u d).mp ud)
  have neg := (shell_equations (p:=e) w vv).2.mpr ((shell_equations (p:=e) w uu).2.mp sh)
  have vd := (lp v v d).mpr ((hs_partner w).mpr ⟨h,t,neg,ht,td⟩)
  have ball := (hs_ball w neg).mpr ((hs_ball w sh).mp mu.1)
  refine ⟨d,u,v,m,ed,ud,vd,mu,⟨ball,e,d,am_refl,ed,vd⟩,⟨ro_diag w uu,nm⟩,uu,vv,uv,?_,
    (lp u v e).mpr (ac_unit w uv).2⟩
  exact fun eq => nm (ap_unique w (ap_compat w uu am_refl eq am_refl) uv)

/-- The unit repeats by an actual transverse reading and the
    unit contact emits all names of the blank. -/
theorem thermal_output_seed (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let U' := SameRow Q e
    (∀ z, SameRow Q e z → CellOutputs Q e o K L U' z) ∧
    (∀ z, SameRow Q o z → CellOutputs Q e o K L U' z) ∧
    ¬ ((∃ x y, U' x ∧ U' y ∧ K x y o) ∨
      ∃ u v, MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v o) := by
  intro U'
  obtain ⟨_,u,v,_,_,_,_,mu,mv,_,_,_,_,_,uv⟩ := thermal_output_frame w kc lp
  have test := (thermal_contact_cell w ee kc lp).2
  refine ⟨fun z ez => .inr (.inl ⟨u,v,mu,mv,
    (lp _ _ _).mpr ((ac_move w am_refl am_refl ez).2 ((lp _ _ _).mp uv))⟩),?_,?_⟩
  · intro z oz
    have pole := (test e e).1.mpr ee
    exact .inr (.inr ⟨e,e,am_refl,am_refl,ee,
      (lp _ _ _).mpr ((ac_move w am_refl am_refl oz).2 ((lp _ _ _).mp pole))⟩)
  rintro (⟨x,y,ex,ey,xy⟩|⟨x,y,mx,my,xy⟩)
  · have eo := (kc e e o).mpr ((ac_move w (am_rev ex) (am_rev ey) am_refl).1 ((kc _ _ _).mp xy))
    obtain ⟨d,ed,pd⟩ := (compact_entries w kc).2.2 e
    exact pd.2 ((compact_entries w kc).2.1 e e d o ed eo)
  exact ((test x y).2 ((test x y).1.mp xy)).1 ⟨mx.1,my.1⟩

/-- Reproduction of the unit and monotonicity of taking cell images
    give inclusion at every depth, before using any retention theorem. -/
theorem thermal_output_keep (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : OutputAfter Q e o K L n U') :
    (∀ z, SameRow Q e z → U' z) ∧ (∀ z, U' z → CellOutputs Q e o K L U' z) := by
  refine run (fun _ V' => (∀ z, SameRow Q e z → V' z) ∧
    ∀ z, V' z → CellOutputs Q e o K L V' z) ?_ ?_
  · exact fun _ _ => ⟨fun _ h => h,(thermal_output_seed w ee kc lp).1⟩
  rintro i j V' ⟨start,keep⟩ _
  exact ⟨fun z hz => keep z (start z hz),thermal_output_map Q e o K L keep⟩

/-- Each largest radius supplies a fresh common diagonal. The old
    rows have no role in bounding the new cells. -/
theorem thermal_output_peak (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (peak : RadiusPeak Q e o U' x r) :
    ∃ d s h, K x x d ∧ (∃ u, MatchedRows Q e o K L U' u ∧ L u u d) ∧
      IntrinsicSum Q e r h ∧ hs_cube Q e o h d ∧ am_mul Q e o d d s ∧
      RadiusPeak Q e o (CellOutputs Q e o K L U') d s ∧ ro_less Q e o r s ∧
      ∀ z, U' z → ¬ SameRow Q d z := by
  obtain ⟨d,xd,pd⟩ := (compact_entries w kc).2.2 x
  obtain ⟨h,hx,c,hh,hc⟩ := (hs_compact w).mp ((kc _ _ _).mp xd)
  have er := (shell_equations (m:=o) w peak.2.1).1.mp hx
  obtain ⟨s,_,ds,rs,_⟩ := thermal_radius_step w peak.2.1 er hh hc
  obtain ⟨p,dp,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) d
  have dd := am_move w dp am_refl am_refl
    (ap_unique w (norm_pair_axis w ⟨d,ro_self w pd.1,dp⟩) ds)
  have cells := thermal_paired_cells w kc lp peak xd pd dd
  refine ⟨d,s,h,xd,thermal_matched_row w kc lp peak.1 xd,er,⟨c,hh,hc⟩,dd,
    ⟨.inl ⟨x,x,peak.1,peak.1,xd⟩,ds,?_⟩,rs,?_⟩
  · rintro a t (⟨u,v,su,sv,hit⟩|⟨u,v,su,sv,hit⟩|⟨u,v,_,_,uv,hit⟩) aa
    · exact (cells u v a t (.inl ⟨su,sv,hit⟩) aa).1
    · exact (cells u v a t (.inr ⟨su,sv,hit⟩) aa).1
    have ao := ((ac_partner_zero w ((lp _ _ _).mp hit)).1 ee).mpr uv
    have to := (ah_anisotropic w aa).mpr ao
    exact thermal_le_trans w (thermal_le_same w to)
      ⟨s,ro_diag w ds,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩
  intro z sz dz
  exact ro_strict w (thermal_le_lt w (peak.2.2 z s sz (ap_compat w ds dz dz am_refl)) rs) am_refl

/-- Reading all compact cells and all matched partner cells does not
    alter the next peak from the diagonal calculation. This remains true
    for any collection with an attained maximum, including infinite ones. -/
theorem thermal_retained_peak (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (peak : RadiusPeak Q e o U' x r) :
    ∃ d s h c, K x x d ∧ (∃ u, MatchedRows Q e o K L U' u ∧ L u u d) ∧
      IntrinsicSum Q e r h ∧ am_mul Q e o h h c ∧ am_mul Q e o h c d ∧
      am_mul Q e o d d s ∧ ro_less Q e o r s ∧ RadialLe Q e o h s ∧
      RadiusPeak Q e o (RetainedRows Q e o K L U') d s ∧
      (∀ z, U' z → ¬ SameRow Q d z) ∧
      (∀ a t, RetainedRows Q e o K L U' a → ap_value Q e o a a t →
        (SameRow Q t s ↔ SameRow Q a d)) ∧
      ∀ u v a, ((U' u ∧ U' v ∧ K u v a) ∨
        (MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v a)) →
        SameRow Q a d → SameRow Q u v := by
  obtain ⟨d,xd,pd⟩ := (compact_entries w k').2.2 x
  obtain ⟨h,hx,c,hh,hc⟩ := (hs_compact w).mp ((k' _ _ _).mp xd)
  have er := (shell_equations (m:=o) w peak.2.1).1.mp hx
  obtain ⟨s,g,ds,rs,hg,ng,_⟩ := thermal_radius_step w peak.2.1 er hh hc
  obtain ⟨p,dp,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) d
  have dd := am_move w dp am_refl am_refl
    (ap_unique w (norm_pair_axis w ⟨d,ro_self w pd.1,dp⟩) ds)
  have cells := thermal_paired_cells w k' l' peak xd pd dd
  have newRow : ∀ z, U' z → ¬ SameRow Q d z := by
    intro z sz dz
    have sr := peak.2.2 z s sz (ap_compat w ds dz dz am_refl)
    exact ro_strict w (thermal_le_lt w sr rs) am_refl
  refine ⟨d,s,h,c,xd,thermal_matched_row w k' l' peak.1 xd,er,hh,hc,dd,rs,⟨g,ng,hg⟩,
    ⟨.inr (.inl ⟨x,x,peak.1,peak.1,xd⟩),ds,?_⟩,newRow,?_,?_⟩
  · rintro a t (sa|⟨u,v,su,sv,hit⟩|⟨u,v,su,sv,hit⟩) aa
    · exact thermal_weak (thermal_le_lt w (peak.2.2 a t sa aa) rs)
    · exact (cells u v a t (.inl ⟨su,sv,hit⟩) aa).1
    exact (cells u v a t (.inr ⟨su,sv,hit⟩) aa).1
  · rintro a t (sa|⟨u,v,su,sv,hit⟩|⟨u,v,su,sv,hit⟩) aa
    · exact ⟨fun ts => False.elim (ro_strict w
        (thermal_le_lt w (peak.2.2 a t sa aa) rs) ts),
        fun ad => False.elim (newRow a sa (am_rev ad))⟩
    · exact (cells u v a t (.inl ⟨su,sv,hit⟩) aa).2.1
    exact (cells u v a t (.inr ⟨su,sv,hit⟩) aa).2.1
  intro u v a hit ad
  obtain ⟨t,aa,_⟩ := ap_total w a a
  have checked := cells u v a t hit aa
  exact checked.2.2 (checked.2.1.mpr ad)

/-- Iterate only the observation above. This relation does not specify
    a physical time or a change of the underlying solution. -/
def RetentionAfter (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (U' : X → Prop) (n : X) (V' : X → Prop) : Prop :=
  ∀ F : X → (X → Prop) → Prop,
    (∀ i, SameRow Q i o → F i U') →
    (∀ i j W', F i W' → IntrinsicSum Q i e j →
      F j (RetainedRows Q e o K L W')) → F n V'

/-- Union for blank-start retention. thermal_pair_union identifies it with the union for unit-start replacement. -/
def ReachedRows (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (z : X) : Prop :=
  ∃ n V', RetentionAfter Q e o K L (SameRow Q o) n V' ∧ V' z

theorem thermal_retention_keep {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') : ∀ z, U' z → V' z :=
  run (fun _ Y' => ∀ z, U' z → Y' z) (fun _ _ _ hit => hit)
    (fun _ _ _ keep _ z hit => .inl (keep z hit))

theorem thermal_retention_step {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') (nj : IntrinsicSum Q n e j) :
    RetentionAfter Q e o K L U' j (RetainedRows Q e o K L V') :=
  fun F start next => next n j V' (run F start next) nj

/-- Any closed collection containing the blank rows contains all
    the reached rows. -/
theorem thermal_reached_least {U' : X → Prop} (start : ∀ z, SameRow Q o z → U' z)
    (step : ∀ z, RetainedRows Q e o K L U' z → U' z) :
    ∀ z, ReachedRows Q e o K L z → U' z := by
  rintro z ⟨n,V',run,hit⟩
  suffices keep : ∀ a, V' a → U' a from keep z hit
  refine run (fun _ Y' => ∀ a, Y' a → U' a) (fun _ _ => start) ?_
  rintro _ _ _ keep _ a (ha|⟨x,y,hx,hy,ka⟩|⟨u,v,⟨bu,x,i,hx,xi,ui⟩,⟨bv,y,j,hy,yj,vj⟩,la⟩)
  · exact keep a ha
  · exact step a (.inr (.inl ⟨x,y,keep x hx,keep y hy,ka⟩))
  exact step a (.inr (.inr ⟨u,v,⟨bu,x,i,keep x hx,xi,ui⟩,⟨bv,y,j,keep y hy,yj,vj⟩,la⟩))

theorem thermal_retention_count {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') : rc_count Q e o n :=
  run (fun i _ => rc_count Q e o i)
    (fun _ iz => rc_null iz) (fun _ _ _ ci ij => rc_succ ci ij)

theorem thermal_retention_exists (K L : X → X → X → Prop) (U' : X → Prop)
    (cn : rc_count Q e o n) : ∃ V', RetentionAfter Q e o K L U' n V' := by
  refine rc_induct cn (fun i => ∃ V', RetentionAfter Q e o K L U' i V') ?_ ?_
  · exact fun i iz => ⟨U',fun _ start _ => start i iz⟩
  rintro i j _ ⟨V',run⟩ ij
  exact ⟨RetainedRows Q e o K L V',fun F start next =>
    next i j V' (run F start next) ij⟩

/-- The last observation is recoverable without a predecessor axiom. -/
theorem thermal_retention_cases {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') :
    (SameRow Q n o ∧ ∀ z, U' z ↔ V' z) ∨
      ∃ i W', RetentionAfter Q e o K L U' i W' ∧ IntrinsicSum Q i e n ∧
        ∀ z, RetainedRows Q e o K L W' z ↔ V' z := by
  let cases := fun j (Z' : X → Prop) => (SameRow Q j o ∧ ∀ z, U' z ↔ Z' z) ∨
    ∃ i W', RetentionAfter Q e o K L U' i W' ∧ IntrinsicSum Q i e j ∧
      ∀ z, RetainedRows Q e o K L W' z ↔ Z' z
  suffices out : RetentionAfter Q e o K L U' n V' ∧ cases n V' from out.2
  refine run (fun i W' => RetentionAfter Q e o K L U' i W' ∧ cases i W') ?_ ?_
  · exact fun i iz => ⟨fun _ start _ => start i iz,.inl ⟨iz,fun _ => Iff.rfl⟩⟩
  rintro i j W' ⟨prior,_⟩ ij
  exact ⟨fun F start next => next i j W' (prior F start next) ij,
    .inr ⟨i,W',prior,ij,fun _ => Iff.rfl⟩⟩

theorem thermal_retention_map {U' V' : X → Prop} (Q : X → X → Prop) (e o : X)
    (K L : X → X → X → Prop) (map : ∀ z, U' z → V' z) :
    ∀ z, RetainedRows Q e o K L U' z → RetainedRows Q e o K L V' z := by
  have send : ∀ z, MatchedRows Q e o K L U' z → MatchedRows Q e o K L V' z := by
    rintro z ⟨ball,x,i,ux,xi,zi⟩
    exact ⟨ball,x,i,map x ux,xi,zi⟩
  rintro z (uz|⟨x,y,ux,uy,hit⟩|⟨x,y,ux,uy,hit⟩)
  · exact .inl (map z uz)
  · exact .inr (.inl ⟨x,y,map x ux,map y uy,hit⟩)
  exact .inr (.inr ⟨x,y,send x ux,send y uy,hit⟩)

/-- Repetition is unique up to agreement on every input, including
    for different representatives of the same count. -/
theorem thermal_retention_unique (w : rw_marked Q e o f M D P) {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') :
    ∀ j W', RetentionAfter Q e o K L U' j W' → SameRow Q n j →
      ∀ z, V' z ↔ W' z := by
  let unique := fun i (Y' : X → Prop) => ∀ j W', RetentionAfter Q e o K L U' j W' →
    SameRow Q i j → ∀ z, Y' z ↔ W' z
  suffices out : rc_count Q e o n ∧ unique n V' from out.2
  refine run (fun i Y' => rc_count Q e o i ∧ unique i Y') ?_ ?_
  · intro i iz
    refine ⟨rc_null iz,?_⟩
    intro j W' other ij
    rcases thermal_retention_cases other with ⟨_,eq⟩|⟨k,_,prev,kj,_⟩
    · exact eq
    exact False.elim (roc_live w (thermal_retention_count prev) kj (am_trans (am_rev ij) iz))
  rintro i k Y' ⟨ci,ih⟩ ik
  refine ⟨rc_succ ci ik,?_⟩
  intro j W' other kj z
  rcases thermal_retention_cases other with ⟨jz,_⟩|⟨l,Z',prev,lj,eq⟩
  · exact False.elim (roc_live w ci ik (am_trans kj jz))
  have same := ih l Z' prev (rc_injective w ik lj kj)
  exact Iff.trans ⟨thermal_retention_map Q e o K L (fun u => (same u).mp) z,
    thermal_retention_map Q e o K L (fun u => (same u).mpr) z⟩ (eq z)

/-- Replacing the count by another name for the same row leaves
    the collection itself unchanged. -/
theorem thermal_retention_move (w : rw_marked Q e o f M D P) {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') :
    ∀ m, SameRow Q n m → RetentionAfter Q e o K L U' m V' := by
  refine run (fun i Y' => ∀ m, SameRow Q i m → RetentionAfter Q e o K L U' m Y') ?_ ?_
  · exact fun i iz m im _ start _ => start m (am_trans (am_rev im) iz)
  intro i j W' earlier ij m jm F start next
  exact next i m W' (earlier i am_refl F start next) ((ag_rows w am_refl am_refl jm).mp ij)

/-- A later sequence really is a continuation of the same evaluations. -/
theorem thermal_retention_add (w : rw_marked Q e o f M D P) {U' V' W' : X → Prop}
    (first : RetentionAfter Q e o K L U' n V')
    (next : RetentionAfter Q e o K L V' j W') :
    ∀ m, IntrinsicSum Q n j m → RetentionAfter Q e o K L U' m W' := by
  refine next (fun i Y' => ∀ m, IntrinsicSum Q n i m → RetentionAfter Q e o K L U' m Y') ?_ ?_
  · exact fun i iz m ni => thermal_retention_move w first m ((rc_add_zero w iz).mp ni)
  intro i j W' earlier ij m nj F start step
  obtain ⟨p,ni⟩ := (an_group w).reversible.toProbeSum.total n i
  exact step p m W' (earlier p ni F start step) ((rc_add_step w ij ni).mp nj)

/-- Bring two observations to one collection by adding their counts
    in the two possible orders. -/
theorem thermal_reached_together (w : rw_marked Q e o f M D P)
    (hx : ReachedRows Q e o K L x) (hy : ReachedRows Q e o K L y) :
    ∃ n V', RetentionAfter Q e o K L (SameRow Q o) n V' ∧ V' x ∧ V' y := by
  obtain ⟨a,U',first,sx⟩ := hx
  obtain ⟨b,W',last,sy⟩ := hy
  obtain ⟨n,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨V',right⟩ := thermal_retention_exists K L U' (thermal_retention_count last)
  obtain ⟨Y',left⟩ := thermal_retention_exists K L W' (thermal_retention_count first)
  have here := thermal_retention_add w first right n ab
  have there := thermal_retention_add w last left n (an_swap w ab)
  exact ⟨n,V',here,thermal_retention_keep right x sx,
    (thermal_retention_unique w here n Y' there am_refl y).mpr (thermal_retention_keep left y sy)⟩

/-- Once all reached rows are included, another complete evaluation
    of both tables adds no label. -/
theorem thermal_reached_fixed (w : rw_marked Q e o f M D P) (K L : X → X → X → Prop) :
    (∀ z, SameRow Q o z → ReachedRows Q e o K L z) ∧
    ∀ z, RetainedRows Q e o K L (ReachedRows Q e o K L) z ↔ ReachedRows Q e o K L z := by
  refine ⟨fun _ oz => ⟨o,SameRow Q o,fun _ start _ => start o am_refl,oz⟩,?_⟩
  intro z
  refine ⟨?_,fun hit => .inl hit⟩
  rintro (hit|⟨x,y,hx,hy,kz⟩|⟨u,v,⟨bu,x,i,hx,xi,ui⟩,⟨bv,y,j,hy,yj,vj⟩,lz⟩)
  · exact hit
  · obtain ⟨n,V',run,sx,sy⟩ := thermal_reached_together w hx hy
    obtain ⟨m,nm⟩ := (an_group w).reversible.toProbeSum.total n e
    exact ⟨m,_,thermal_retention_step run nm,.inr (.inl ⟨x,y,sx,sy,kz⟩)⟩
  obtain ⟨n,V',run,sx,sy⟩ := thermal_reached_together w hx hy
  obtain ⟨m,nm⟩ := (an_group w).reversible.toProbeSum.total n e
  exact ⟨m,_,thermal_retention_step run nm,.inr (.inr
    ⟨u,v,⟨bu,x,i,sx,xi,ui⟩,⟨bv,y,j,sy,yj,vj⟩,lz⟩)⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
