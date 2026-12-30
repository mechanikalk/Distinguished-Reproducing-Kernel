import MatchTest

/-! Deleting a witness row, including all of its names, at each source. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f : X}

/-- The positive multiplier a has square t = 1 / (1 + ρ(x)). -/
def NormalizedDeletion (Q : X → X → Prop) (e o x u : X) : Prop :=
  ¬ SameRow Q x o ∧ ∃ p q t a, ap_value Q e o x x p ∧ IntrinsicSum Q p e q ∧
    am_mul Q e o t q e ∧ ro_positive Q e o a ∧ am_mul Q e o a a t ∧ am_mul Q e o a x u

/-- At most one forbidden nonzero row per source row. Choosing the
blank as the code for a source leaves its matches intact. -/
def OneRowDeletion (Q : X → X → Prop) (o : X) (R : X → X → Prop) : Prop :=
  ∀ x, ∃ u, ∀ y v, SameRow Q x y → (R y v ↔ ¬ SameRow Q u o ∧ SameRow Q u v)

/-- The specific deletion really removes one match at every nonblank
source. For any deletion, preserve each pairing with its ordered sources,
each partner incidence, and the full output on arbitrary inputs. -/
def MatchDeletionLaw (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  let S := fun x => MatchedRows Q e o K L (SameRow Q x)
  OneRowDeletion Q o (NormalizedDeletion Q e o) ∧
  (∀ x, ¬ SameRow Q x o → ∃ u, S x u ∧ NormalizedDeletion Q e o x u) ∧
  ∀ R, OneRowDeletion Q o R →
    let A := fun x u => S x u ∧ ¬ R x u
    (∀ x y u v p, S x u → S y v → ap_value Q e o u v p →
      ∃ a b, A x a ∧ A y b ∧ ap_value Q e o a b p) ∧
    (∀ x y z, (∃ a b, A x a ∧ A y b ∧ L a b z) ↔ (∃ u v, S x u ∧ S y v ∧ L u v z)) ∧
    ∀ U z, ChosenOutputs Q K L A U z ↔ PairedOutputs Q e o K L U z

theorem match_normalized_deletion (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ x, ∃ u, MatchedRows Q e o K L (SameRow Q x) u ∧ (SameRow Q u o ↔ SameRow Q x o) ∧
      ∀ y v, SameRow Q x y → (NormalizedDeletion Q e o y v ↔ ¬ SameRow Q u o ∧ SameRow Q u v) := by
  have root : ∀ {t}, ro_positive Q e o t →
      ∃ a, ro_positive Q e o a ∧ am_mul Q e o a a t := by
    rintro t ⟨⟨a,star,sq⟩,nt⟩
    rcases ro_trichotomy w star with az|pa|⟨b,pb,ab⟩
    · exact False.elim (nt ((am_zero w sq).mpr (.inl az)))
    · exact ⟨a,pa,sq⟩
    have opp : hs_sign Q o false a b := ab
    exact ⟨b,pb,signed_product_cancel w (ad_axis w sq) (ad_axis w sq) sq opp opp⟩
  have strict : ∀ {a b t r}, ro_positive Q e o a → ro_positive Q e o b →
      am_mul Q e o a a t → am_mul Q e o b b r → ro_less Q e o a b → ¬ SameRow Q t r := by
    intro a b t r pa pb aa bb ab
    obtain ⟨c,ac,_⟩ := am_total w (ad_axis w aa) b
    exact ro_strict w (ro_trans w ((ro_dilate w pa aa ac).mp ab)
      ((ro_dilate w pb (aq_comm w ac (ad_axis w bb)) bb).mp ab))
  intro x
  obtain ⟨p,xx,_⟩ := ap_total w x x
  obtain ⟨q,pq⟩ := (an_group w).reversible.toProbeSum.total p e
  obtain ⟨_,m,t,_,mt,pt,tp,sphere⟩ :=
    thermal_pair_sphere (U':=SameRow Q x) w kc lp am_refl xx
  obtain ⟨_,th,_⟩ := am_total w (ad_axis w tp) q
  have tq := am_move w th am_refl am_refl ((an_group w).single
    (ag_distrib w pq tp (am_one_right w (ad_axis w tp)) th) mt)
  obtain ⟨a,pa,aa⟩ := root pt
  obtain ⟨u,ax,_⟩ := am_total w (ad_axis w aa) x
  obtain ⟨c,ac,_⟩ := am_total w (ad_axis w aa) p
  obtain ⟨_,ad,_⟩ := am_total w (ad_axis w aa) c
  have cm := aq_comm w (am_move w ad am_refl am_refl (am_rev (am_assoc w aa ac tp ad)))
    (am_closed w ac xx.1)
  have uu := ah_right w (ap_linear w xx ax ac) (ro_self w pa.1) ax cm
  have zero : SameRow Q u o ↔ SameRow Q x o :=
    ⟨fun z => ((am_zero w ax).mp z).resolve_left pa.2,fun z => (am_zero w ax).mpr (.inr z)⟩
  refine ⟨u,sphere u uu,zero,?_⟩
  intro y v xy
  constructor
  · rintro ⟨ny,r,s,h,b,yy,rs,hs,pb,bb,byv⟩
    have pr := ap_unique w (ap_compat w xx xy xy am_refl) yy
    have qs := (an_group w).single ((ag_rows w pr am_refl am_refl).mp pq) rs
    have qh := am_reverse w (am_move w hs am_refl (am_rev qs) am_refl)
    have eq := (am_cancel w (ro_rise w (ro_diag w xx) (ro_unit w) pq).2
      (am_reverse w tq) qh).mpr am_refl
    have ab : SameRow Q a b := by
      rcases ro_total w (ro_self w pa.1) (ro_self w pb.1) with same|lt|gt
      · exact same
      · exact False.elim (strict pa pb aa bb lt eq)
      exact False.elim (strict pb pa bb aa gt (am_rev eq))
    exact ⟨fun z => ny (am_trans (am_rev xy) (zero.mp z)),am_congr w ax byv ab xy⟩
  rintro ⟨nu,uv⟩
  exact ⟨fun z => nu (zero.mpr (am_trans xy z)),p,q,t,a,ap_compat w xx xy xy am_refl,
    pq,tq,pa,aa,am_move w ax am_refl xy uv⟩

theorem match_deletion_law (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    MatchDeletionLaw Q e o K L := by
  unfold MatchDeletionLaw
  intro S
  have canonical := match_normalized_deletion w kc lp
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨u,_,_,row⟩ := canonical x
    exact ⟨u,row⟩
  · intro x nx
    obtain ⟨u,su,zero,row⟩ := canonical x
    exact ⟨u,su,(row x u am_refl).mpr ⟨fun z => nx (zero.mp z),am_refl⟩⟩
  intro R cut A
  have test : ∀ x u, R x u ∨ ¬ R x u := by
    intro x u
    obtain ⟨d,row⟩ := cut x
    have spec := row x u am_refl
    rcases ro_cases w d with dz|nd
    · exact .inr (fun h => (spec.mp h).1 dz)
    obtain ⟨z,du⟩ := (an_group w).reversible.onto d u
    rcases ro_cases w z with zo|nz
    · exact .inl (spec.mpr ⟨nd,(rc_add_zero w zo).mp du⟩)
    exact .inr (fun h => nz ((an_group w).cancel du
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) d).2 (am_rev (spec.mp h).2)))
  obtain ⟨n,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨i,j,_,_,ii,_,_,_,_,star,_,_,_,ji,_,period⟩ := an_quarter w neg
  have ai := ad_axis w ii
  have ni : ¬ SameRow Q i o := fun z => am_one_live w ((am_zero w ji).mpr (.inr z))
  have rotate : ∀ {a b c d p}, am_mul Q e o i a c → am_mul Q e o i b d →
      ap_value Q e o a b p → ap_value Q e o c d p := by
    intro a b c d p ac bd ab
    obtain ⟨t,it,_⟩ := am_total w ai p
    obtain ⟨_,jt,_⟩ := am_total w (ad_axis w ji) t
    have tj := aq_comm w (am_move w jt am_refl am_refl (am_rev (am_assoc w ji it am_one_left jt)))
      (am_closed w it ab.1)
    exact ah_right w (ap_linear w ab ac it) star bd tj
  have sphere : ∀ {x u v}, S x u → am_mul Q e o i u v → S x v := by
    rintro x u v ⟨⟨m,uu,lt⟩,a,k,xa,ak,uk⟩ uv
    obtain ⟨p,b,c,h,rest⟩ := (lp _ _ _).mp uk
    exact ⟨⟨m,rotate uv uv uu,lt⟩,a,k,xa,ak,(lp _ _ _).mpr ⟨p,b,c,rotate uv uv h,rest⟩⟩
  -- Among u, iu, i²u, at most one can be forbidden at x.
  have avoid : ∀ {x a b c}, am_mul Q e o i a b → am_mul Q e o i b c →
      (R x a → ¬ R x b ∧ ¬ R x c) ∧ (R x b → ¬ R x c) := by
    intro x a b c ab bc
    obtain ⟨d,cd,_⟩ := am_total w ai c
    obtain ⟨t,dt,_⟩ := am_total w ai d
    have sep := (period a b c d t ab bc cd dt).2
    obtain ⟨h,row⟩ := cut x
    have hit : ∀ {z}, R x z → ¬ SameRow Q z o ∧ SameRow Q h z := by
      intro z rz
      obtain ⟨nh,hz⟩ := (row x z am_refl).mp rz
      exact ⟨fun zo => nh (am_trans hz zo),hz⟩
    constructor
    · intro ra
      obtain ⟨na,ha⟩ := hit ra
      exact ⟨fun rb => (sep na).1 (am_trans (am_rev ha) (hit rb).2),
        fun rc => (sep na).2.1 (am_trans (am_rev ha) (hit rc).2)⟩
    intro rb rc
    obtain ⟨nb,hb⟩ := hit rb
    have na : ¬ SameRow Q a o := fun az => nb ((am_zero w ab).mpr (.inr az))
    exact (sep na).1 ((am_cancel w ni ab bc).mpr (am_trans (am_rev hb) (hit rc).2))
  have pair : ∀ x y u v p, S x u → S y v → ap_value Q e o u v p →
      ∃ a b, A x a ∧ A y b ∧ ap_value Q e o a b p := by
    intro x y u v p su sv uv
    obtain ⟨a,ua,_⟩ := am_total w ai u
    obtain ⟨b,vb,_⟩ := am_total w ai v
    obtain ⟨c,ac,_⟩ := am_total w ai a
    obtain ⟨d,bd,_⟩ := am_total w ai b
    have sa := sphere su ua
    have sb := sphere sv vb
    have ab := rotate ua vb uv
    have first := avoid (x:=x) ua ac
    have second := avoid (x:=y) vb bd
    rcases test x u with ru|nu
    · obtain ⟨na,nc⟩ := first.1 ru
      rcases test y b with rb|nb
      · exact ⟨c,d,⟨sphere sa ac,nc⟩,⟨sphere sb bd,second.2 rb⟩,rotate ac bd ab⟩
      exact ⟨a,b,⟨sa,na⟩,⟨sb,nb⟩,ab⟩
    rcases test y v with rv|nv
    · obtain ⟨nb,nd⟩ := second.1 rv
      rcases test x a with ra|na
      · exact ⟨c,d,⟨sphere sa ac,first.2 ra⟩,⟨sphere sb bd,nd⟩,rotate ac bd ab⟩
      exact ⟨a,b,⟨sa,na⟩,⟨sb,nb⟩,ab⟩
    exact ⟨u,v,⟨su,nu⟩,⟨sv,nv⟩,uv⟩
  have cells : ∀ x y z, (∃ a b, A x a ∧ A y b ∧ L a b z) ↔
      (∃ u v, S x u ∧ S y v ∧ L u v z) := by
    intro x y z
    constructor
    · rintro ⟨a,b,ha,hb,l⟩
      exact ⟨a,b,ha.1,hb.1,l⟩
    rintro ⟨u,v,su,sv,l⟩
    obtain ⟨p,r,s,uv,rest⟩ := (lp _ _ _).mp l
    obtain ⟨a,b,ha,hb,ab⟩ := pair x y u v p su sv uv
    exact ⟨a,b,ha,hb,(lp _ _ _).mpr ⟨p,r,s,ab,rest⟩⟩
  refine ⟨pair,cells,?_⟩
  intro U z
  have keep : ∀ {u}, ChosenMatches Q A U u → MatchedRows Q e o K L U u := by
    rintro u ⟨x,y,ux,xy,⟨ball,a,k,ya,ak,uk⟩,_⟩
    have ax := am_rev (am_trans xy ya)
    exact ⟨ball,x,k,ux,(kc _ _ _).mpr ((ac_move w ax ax am_refl).1 ((kc _ _ _).mp ak)),uk⟩
  constructor
  · rintro (compact|⟨a,b,ha,hb,l⟩)
    · exact .inl compact
    exact .inr ⟨a,b,keep ha,keep hb,l⟩
  rintro (compact|⟨u,v,⟨bu,x,k,ux,xk,uk⟩,⟨bv,y,h,uy,yh,vh⟩,l⟩)
  · exact .inl compact
  obtain ⟨a,b,ha,hb,ab⟩ := (cells x y z).mpr
    ⟨u,v,⟨bu,x,k,am_refl,xk,uk⟩,⟨bv,y,h,am_refl,yh,vh⟩,l⟩
  exact .inr ⟨a,b,⟨x,x,ux,am_refl,ha⟩,⟨y,y,uy,am_refl,hb⟩,ab⟩

#print axioms match_deletion_law

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
