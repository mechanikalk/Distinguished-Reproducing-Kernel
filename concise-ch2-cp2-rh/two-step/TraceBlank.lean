import ThermalThree

/-! The precise cutoff for the blank-based decoder on filtered traces. -/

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
variable {e o f a b c d i j m n p s t u v x y z : X}

/-- A smaller positive matched diagonal occurs as a pairing on the
    larger matched sphere. Equality of radii needs no interpolation. -/
theorem trace_blank_lift (w : rw_marked Q e o f M D P) (ee : Q e e)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (uu : ap_value Q e o u u m) (pm : ro_positive Q e o m) (ui : L u u i)
    (vv : ap_value Q e o v v n) (ne : ro_less Q e o n e) (yj : K y y j) (vj : L v v j)
    (le : SameRow Q m n ∨ ro_less Q e o m n) :
    ∀ U : X → Prop, U y → PairedOutputs Q e o K L U i := by
  have pair : ∃ z, ap_value Q e o z z n ∧ ap_value Q e o v z m := by
    rcases le with eq|lt
    · exact ⟨v,vv,ap_compat w vv am_refl am_refl (am_rev eq)⟩
    have pn : ro_positive Q e o n := by
      obtain ⟨d,pd,md⟩ := lt
      exact ro_rise w pm.1 pd md
    obtain ⟨a,mm,_⟩ := am_total w uu.1 m
    obtain ⟨b,nm,_⟩ := am_total w vv.1 m
    obtain ⟨c,nn,_⟩ := am_total w vv.1 n
    have ab := (ro_dilate w pm mm (aq_comm w nm uu.1)).mp lt
    have bc := (ro_dilate w pn nm nn).mp lt
    exact thermal_pair_interpolate w ee vv (hs_pair_product w (ro_self w pm.1) mm)
      (ro_times w pm pm mm).2 uu.1 (ro_trans w ab bc) nn
  intro U uy
  have matchV : ∀ {s}, ap_value Q e o s s n → MatchedRows Q e o K L U s := by
    intro s ss
    obtain ⟨p,b,c,vp,rest⟩ := (lp _ _ _).mp vj
    exact ⟨⟨n,ss,ne⟩,y,j,uy,yj,(lp _ _ _).mpr
      ⟨p,b,c,ap_compat w ss am_refl am_refl (ap_unique w vv vp),rest⟩⟩
  obtain ⟨z,zz,vz⟩ := pair
  obtain ⟨p,b,c,up,rest⟩ := (lp _ _ _).mp ui
  exact .inr ⟨v,z,matchV vv,matchV zz,(lp _ _ _).mpr
    ⟨p,b,c,ap_compat w vz am_refl am_refl (ap_unique w uu up),rest⟩⟩

/-- A nonblank input shares some nonunit output with the unit singleton.
    Use the compact diagonal belonging to the smaller matched sphere. -/
theorem trace_blank_overlap (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (live : ¬ SameRow Q x o) :
    let F := PairedOutputs Q e o K L
    ∃ i, ¬ SameRow Q e i ∧ F (SameRow Q e) i ∧ ∀ U : X → Prop, U x → F U i := by
  intro F
  have diag : ∀ {a}, ¬ SameRow Q a o →
      ∃ i u m, K a a i ∧ ¬ SameRow Q e i ∧ L u u i ∧
        ap_value Q e o u u m ∧ ro_positive Q e o m ∧ ro_less Q e o m e := by
    intro a na
    obtain ⟨i,ai,_⟩ := (compact_entries w kc).2.2 a
    obtain ⟨u,⟨⟨m,uu,me⟩,_⟩,ui⟩ :=
      thermal_matched_row w kc lp (U':=SameRow Q a) am_refl ai
    have nei : ¬ SameRow Q e i := fun ei => na ((shell_unit w kc lp).1.mp
      ((kc _ _ _).mpr ((ac_move w am_refl am_refl (am_rev ei)).1 ((kc _ _ _).mp ai))))
    have nm : ¬ SameRow Q m o := fun mo => nei ((partner_entries w lp).2.1 u u e i
      ((shell_unit w kc lp).2.mpr ((ah_anisotropic w uu).mp mo)) ui)
    exact ⟨i,u,m,ai,nei,ui,uu,⟨ro_diag w uu,nm⟩,me⟩
  obtain ⟨i,u,m,xi,ni,ui,uu,pm,me⟩ := diag live
  obtain ⟨j,v,n,ej,nj,vj,vv,pn,ne⟩ := diag (am_one_live w)
  rcases ro_total w (ro_self w pm.1) (ro_self w pn.1) with eq|mn|nm
  · exact ⟨i,ni,trace_blank_lift w ee lp uu pm ui vv ne ej vj (.inl eq) _ am_refl,
      fun _ ux => .inl ⟨x,x,ux,ux,xi⟩⟩
  · exact ⟨i,ni,trace_blank_lift w ee lp uu pm ui vv ne ej vj (.inr mn) _ am_refl,
      fun _ ux => .inl ⟨x,x,ux,ux,xi⟩⟩
  exact ⟨j,nj,.inl ⟨e,e,am_refl,am_refl,ej⟩,
    trace_blank_lift w ee lp vv pn vj uu me xi ui (.inr nm)⟩

/-- For every filter retaining the first stage the common singleton
    outputs identify the unit, and the singleton test identifies the
    blank among all inputs. The original decoder also needs to see that
    blank as an output. This last condition is exact. -/
theorem trace_blank_filter (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {H : X → Prop} (sub : ∀ z, PairedOutputs Q e o K L (SameRow Q e) z → H z) :
    let T := thermal_rebuild_trace (PairedOutputs Q e o K L) H
    (∀ i, (∀ a, T a a i) ↔ SameRow Q e i) ∧
    (∀ b, (∀ z, T b b z → ∀ a, T a a z) ↔ SameRow Q o b) ∧
    (∀ x y, thermal_rebuild_contact T x y ↔ (∃ b, H b ∧ SameRow Q o b) ∧ Links K x y) := by
  intro T
  obtain ⟨unit,blank,links⟩ := thermal_rebuild_detect w ee kc lp
  have fixed := (thermal_pair_least w ee kc lp).2.1
  have origin := (thermal_reached_fixed w K L).1
  have alone : ∀ {b z}, SameRow Q o b → T b b z → SameRow Q e z := by
    intro b z ob h
    have hb := origin b ob
    have hz := (fixed z).mp (h.2 _ hb hb)
    exact (unit z).mp (((blank b).mpr ob).2 z ⟨hz,h.2⟩)
  have common : ∀ i, (∀ a, T a a i) ↔ SameRow Q e i := by
    intro i
    refine ⟨fun h => alone am_refl (h o),?_⟩
    intro ei a
    exact ⟨sub i (thermal_pair_unit w kc lp (x:=e) am_refl i ei),
      fun _ ua _ => thermal_pair_unit w kc lp ua i ei⟩
  have test : ∀ b, (∀ z, T b b z → ∀ a, T a a z) ↔ SameRow Q o b := by
    intro b
    refine ⟨?_,fun ob z h => (common z).mpr (alone ob h)⟩
    intro only
    rcases ro_cases w b with bo|nb
    · exact am_rev bo
    obtain ⟨i,ni,hi,force⟩ := trace_blank_overlap w ee kc lp nb
    exact False.elim (ni ((common i).mp (only i ⟨sub _ hi,fun _ ub _ => force _ ub⟩)))
  refine ⟨common,test,?_⟩
  intro x y
  constructor
  · rintro ⟨b,h,only⟩
    have ob := (test b).mp only
    have hb := (blank b).mpr ob
    exact ⟨⟨b,h.1,ob⟩,(links x y).mp ⟨b,⟨hb.1,h.2⟩,hb.2⟩⟩
  rintro ⟨⟨b,hb,ob⟩,link⟩
  have xy := ((hs_links_cells w kc lp).1 x y).mp link
  have hit := (kc _ _ _).mpr ((ac_move w am_refl am_refl ob).1 ((kc _ _ _).mp xy))
  exact ⟨b,⟨hb,fun _ ux uy => .inl ⟨x,y,ux,uy,hit⟩⟩,(test b).mpr ob⟩

/-- The old decoder as a function of the retained outputs. Only the
    filter changes. All input pairs remain available at every stage. -/
def TraceBlankCut (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  let F := PairedOutputs Q e o K L
  let U₀ := SameRow Q e
  let U₁ := F U₀
  let U₂ := F U₁
  let U₃ := F U₂
  let T := thermal_rebuild_trace F
  let B := fun U => thermal_rebuild_contact (T U)
  (∀ H : X → Prop, (∀ z, U₁ z → H z) →
    (∀ i, (∀ a, T H a a i) ↔ SameRow Q e i) ∧
    (∀ b, (∀ z, T H b b z → ∀ a, T H a a z) ↔ SameRow Q o b) ∧
    (∀ x y, B H x y ↔ (∃ b, H b ∧ SameRow Q o b) ∧ Links K x y)) ∧
  (∀ x y, B U₀ x y ∧ ¬ B U₁ x y ∧ ¬ B U₂ x y ∧ (B U₃ x y ↔ Links K x y)) ∧
  ∀ n U, PairedAfter Q e o K L n U →
    (Equivalent (B U) (Links K) ↔ ∀ z, U₃ z → U z) ∧
    (Equivalent Q (ContactLevel (B U)) ↔ ∀ z, U₃ z → U z)

/-- The decoder is universal initially, empty after one and two
    replacements, and exact precisely from the third replacement on. -/
theorem thermal_trace_blank (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    TraceBlankCut Q e o K L := by
  unfold TraceBlankCut
  intro F U₀ U₁ U₂ U₃ T B
  obtain ⟨i,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨j,three⟩ := (an_group w).reversible.toProbeSum.total i e
  have base : PairedAfter Q e o K L o U₀ := fun _ start _ => start o am_refl
  have one : PairedAfter Q e o K L e U₁ := fun _ start next =>
    next o e _ (base _ start next) (an_swap w ((rc_add_zero w am_refl).mpr am_refl))
  have twice : PairedAfter Q e o K L i U₂ :=
    fun _ start next => next e i _ (one _ start next) two
  have third : PairedAfter Q e o K L j U₃ :=
    fun _ start next => next i j _ (twice _ start next) three
  have keep := (thermal_pair_keep w kc lp one).2
  have keep' := (thermal_pair_keep w kc lp twice).2
  have miss : ¬ U₂ o := thermal_second_no_blank w kc lp
  have hit : U₃ o := (thermal_pair_blank w ee kc lp (U':=U₀) am_refl).2 o am_refl
  have early : ∀ {U : X → Prop}, (∀ z, U z → U₀ z) → U e → ∀ x y, B U x y := by
    intro U sub ue x y
    exact ⟨e,⟨ue,fun _ ux _ => thermal_pair_unit w kc lp ux e am_refl⟩,
      fun z h _ => ⟨h.1,fun _ ua _ => thermal_pair_unit w kc lp ua z (sub z h.1)⟩⟩
  have empty : ∀ {U : X → Prop}, (∀ z, U₁ z → U z) → (∀ z, U z → U₂ z) →
      ∀ x y, ¬ B U x y := by
    intro U sub below x y h
    obtain ⟨⟨b,hb,ob⟩,_⟩ := ((trace_blank_filter w ee kc lp sub).2.2 x y).mp h
    exact miss (thermal_stage_names w kc lp twice (below b hb) (am_rev ob))
  have cells := (hs_links_cells w kc lp).1
  obtain ⟨d,ed,pd⟩ := (compact_entries w kc).2.2 e
  have noDiag : ¬ Links K e e := fun h =>
    pd.2 ((compact_entries w kc).2.1 e e d o ed ((cells e e).mp h))
  obtain ⟨r,neg⟩ := (an_group w).reversible.onto e o
  have link : Links K r e := (cells r e).mpr
    ((kc _ _ _).mpr ⟨r,ap_scalar w (az_diff_axis w am_unit (am_null w) neg),
      o,o,neg,am_zero_left,am_zero_left⟩)
  have cut : ∀ n U, PairedAfter Q e o K L n U →
      (Equivalent (B U) (Links K) ↔ ∀ z, U₃ z → U z) := by
    intro n U run
    constructor
    · intro agree
      rcases thermal_paired_cut w kc lp base n U run with small|sub
      · have ue := (thermal_pair_keep w kc lp run).1 e am_refl
        exact False.elim (noDiag ((agree e e).mp (early small ue e e)))
      obtain ⟨⟨b,hb,ob⟩,_⟩ := ((trace_blank_filter w ee kc lp sub).2.2 r e).mp
        ((agree r e).mpr link)
      have uo := thermal_stage_names w kc lp run hb (am_rev ob)
      exact (thermal_paired_cut w kc lp twice n U run).resolve_left
        (fun below => miss (below o uo))
    intro late x y
    have sub : ∀ z, U₁ z → U z := fun z h => late z (keep' z (keep z h))
    exact ((trace_blank_filter w ee kc lp sub).2.2 x y).trans
      ⟨fun h => h.2,fun h => ⟨⟨o,late o hit,am_refl⟩,h⟩⟩
  refine ⟨fun _ sub => trace_blank_filter w ee kc lp sub,
    fun x y => ⟨early (fun _ h => h) am_refl x y,empty (fun _ h => h) keep x y,
      empty keep (fun _ h => h) x y,(cut j U₃ third).mpr (fun _ h => h) x y⟩,?_⟩
  intro n U run
  refine ⟨cut _ _ run,?_⟩
  constructor
  · intro agree
    rcases thermal_paired_cut w kc lp base n U run with small|sub
    · have ue := (thermal_pair_keep w kc lp run).1 e am_refl
      have all := early small ue
      exact False.elim (ra_origin w o ((agree o o).mpr (.inl ⟨⟨e,all e e⟩,all o o⟩)))
    rcases thermal_paired_cut w kc lp twice n U run with below|late
    · rcases (agree e e).mp ee with ⟨_,h⟩|⟨_,_,_,_,_,h⟩
      · exact False.elim (empty sub below _ _ h)
      exact False.elim (empty sub below _ _ h)
    exact late
  intro late
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,kc,lp⟩)
  have restart : rax_solution (B U) e K L :=
    (hs_input_faces sol).mpr (.inl ((cut n U run).mpr late))
  obtain ⟨loop,again⟩ := axisread_level restart
  exact fun x y => (unitrow_readback sol ee x y).trans (unitrow_readback again loop x y).symm

/-- The cutoff is forced for the published decoder at every unit. It
    imposes no lower bound on other ways of using the ternary trace. -/
theorem thermal_trace_blank_from_datum (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L,
      Origin Q o ∧ rax_solution Q e K L ∧
      TraceBlankCut Q e o K L ∧ hs_member K L (TraceBlankCut Q e o K L) := by
  obtain ⟨mark,all⟩ := polar_select given
  refine ⟨mark,?_⟩
  intro e ee
  have tables : ∃ K L, rax_solution Q e K L := ⟨_,_,(all e ee).1⟩
  obtain ⟨K,L,sol⟩ := tables
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have cut := thermal_trace_blank w ee kc lp
  exact ⟨o,K,L,ra_origin w,sol,cut,(hs_member_rule sol _).mp cut⟩

theorem thermal_trace_blank_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ TraceBlankCut Q e o K L := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,tables,cut,_⟩ :=
    (thermal_trace_blank_from_datum (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,zero,tables,cut⟩

#print axioms thermal_trace_blank_from_datum
#print axioms thermal_trace_blank_witness

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
