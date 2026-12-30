import ThermalFeedbackComparison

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

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f n j x y t : X}

section
variable (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
include w kc lp

/-- Generated collections contain all names of a row once they contain one. -/
theorem thermal_stage_names {U : X → Prop} (run : PairedAfter Q e o K L n U)
    (ux : U x) (xy : SameRow Q x y) : U y := by
  suffices all : ∀ a b, U a → SameRow Q a b → U b from all x y ux xy
  refine run (fun _ V => ∀ a b, V a → SameRow Q a b → V b) ?_ ?_
  · exact fun _ _ _ _ ea ab => am_trans ea ab
  rintro _ _ _ _ _ a b (⟨u,v,hu,hv,hit⟩|⟨u,v,hu,hv,hit⟩) ab
  · exact .inl ⟨u,v,hu,hv,(kc _ _ _).mpr
      ((ac_move w am_refl am_refl ab).1 ((kc _ _ _).mp hit))⟩
  exact .inr ⟨u,v,hu,hv,(lp _ _ _).mpr
    ((ac_move w am_refl am_refl ab).2 ((lp _ _ _).mp hit))⟩

/-- Some live scalar row is unique in this stage at its squared radius.
    The construction picks the peak. Only uniqueness at that radius is used below. -/
theorem thermal_stage_anchor (ee : Q e e) {U : X → Prop} (run : PairedAfter Q e o K L n U) :
    ∃ d s, U d ∧ Aligned Q e d ∧ ¬ SameRow Q d o ∧ ap_value Q e o d d s ∧
      ∀ z, U z → ap_value Q e o z z s → SameRow Q z d := by
  let anchor := fun V : X → Prop => ∃ d s, V d ∧ Aligned Q e d ∧ ¬ SameRow Q d o ∧
    ap_value Q e o d d s ∧ ∀ z, V z → ap_value Q e o z z s → SameRow Q z d
  suffices both : PairedAfter Q e o K L n U ∧ anchor U from both.2
  refine run (fun i V => PairedAfter Q e o K L i V ∧ anchor V) ?_ ?_
  · exact fun i iz => ⟨fun _ base _ => base i iz,e,e,am_refl,am_unit,am_one_live w,
      ap_scalar w am_unit,fun _ ez _ => am_rev ez⟩
  rintro i q V ⟨stage,_⟩ iq
  obtain ⟨x,_,peak⟩ := thermal_pair_maximum w ee kc lp stage
  obtain ⟨d,s,_,_,xd,_,_,_,_,_,_,_,high,_,tie,_⟩ := thermal_retained_peak w kc lp peak
  obtain ⟨v,xv,pv⟩ := (compact_entries w kc).2.2 x
  exact ⟨fun _ start next => next i q V (stage _ start next) iq,d,s,
    .inl ⟨x,x,peak.1,peak.1,xd⟩,(compact_entries w kc).1 x x d xd,
    fun zero => pv.2 (am_trans ((compact_entries w kc).2.1 x x v d xv xd) zero),high.2.1,
    fun z vz zz => (tie z s (.inr vz) zz).mp am_refl⟩

/-- Among actions of either full table, carrying any one generated stage
    into itself is equivalent to fixing the unit. Such an action fixes
    every reached row, including the rows of every earlier stage. -/
theorem thermal_stage_symmetry (ee : Q e e) (sol : rax_solution Q e K L)
    {U : X → Prop} (run : PairedAfter Q e o K L n U)
    {R : X → X → Prop} (act : TableAction K R ∨ TableAction L R) :
    ((∀ x y, R x y → U x → U y) ↔ R e e) ∧
    (R e e ↔ ∀ x y, ReachedRows Q e o K L x → R x y → SameRow Q x y) := by
  have g := act.elim (fun a => a) (hs_same_group sol R).2.mpr
  obtain ⟨pair,single,_⟩ := hs_action_linear w kc lp g
  have fix : ∀ a b, R a b → SameRow Q b a → R a a :=
    fun a b ab ba => g.respects am_refl ((hs_point_rows w kc lp b a).2.mp ba) ab
  -- All reached rows lie on the scalar line through the unit.
  have all : R e e → ∀ x y, ReachedRows Q e o K L x → R x y → SameRow Q x y := by
    intro unit x y hx xy
    obtain ⟨m,V,past,vx⟩ := (thermal_pair_union w ee kc lp x).mp hx
    obtain ⟨_,cube⟩ := repeat_label w kc lp (thermal_pair_labels w kc past x vx)
    have rx := (cube_input w cube).2
    exact single ((hs_group_line w kc lp e x).mpr ⟨x,am_one_right w rx⟩ R g unit) xy
  refine ⟨⟨?_,?_⟩,⟨all,?_⟩⟩
  · intro keep
    -- The action preserves the displayed radius. It must therefore fix d
    -- up to row equality. Since d is live, its scalar line contains e.
    obtain ⟨d,_,ud,rd,live,dd,unique⟩ := thermal_stage_anchor w kc lp ee run
    obtain ⟨v,dv⟩ := g.total d
    have fixed := fix d v dv (unique v (keep d v dv ud) (pair dv dv dd))
    obtain ⟨a,_,_,_,_,ad,_⟩ := am_inverse w rd live
    exact (hs_group_line w kc lp d e).mpr ⟨a,ad⟩ R g fixed
  · intro unit x y xy ux
    exact thermal_stage_names w kc lp run ux
      (all unit x y ((thermal_pair_union w ee kc lp x).mpr ⟨n,U,run,ux⟩) xy)
  intro keep
  obtain ⟨v,ev⟩ := g.total e
  exact fix e v ev (am_rev (keep e v (thermal_pair_least w ee kc lp).1 ev))

/-- The successful test determines membership of its mate at every stage. -/
theorem thermal_stage_mate (ee : Q e e) (hx : TableLabels K L x)
    (xt : LabelMate K L e x t) {U : X → Prop} (run : PairedAfter Q e o K L n U) :
    U x ↔ ∃ y, U y ∧ LabelMate K L e y t := by
  refine ⟨fun ux => ⟨x,ux,xt⟩,?_⟩
  rintro ⟨y,uy,yt⟩
  exact thermal_stage_names w kc lp run uy
    (thermal_mate_single w ee kc lp (thermal_pair_labels w kc run y uy) hx yt xt)

/-- A test for a row first appearing in the successor of V detects the
    entire upper interval beginning at that successor. The position t is
    tested against U. There is no requirement that t itself belong to U. -/
theorem thermal_stage_threshold (ee : Q e e) {V : X → Prop}
    (stage : PairedAfter Q e o K L j V) (gap : ¬ V x)
    (hit : PairedOutputs Q e o K L V x) (xt : LabelMate K L e x t)
    {U : X → Prop} (run : PairedAfter Q e o K L n U) :
    ((∃ y, U y ∧ LabelMate K L e y t) ↔ U x) ∧
    (U x ↔ ∀ z, PairedOutputs Q e o K L V z → U z) := by
  have label : TableLabels K L x := by
    rcases hit with ⟨u,v,_,_,h⟩|⟨u,v,_,_,h⟩
    · exact ⟨u,v,.inl h⟩
    exact ⟨u,v,.inr h⟩
  refine ⟨(thermal_stage_mate w kc lp ee label xt run).symm,?_,fun sub => sub x hit⟩
  intro ux
  -- U lies inside V or contains F(V). Its new row rules out the first case.
  exact (thermal_paired_cut w kc lp stage n U run).resolve_left (fun sub => gap (sub x ux))

/-- Comparing answers and comparing successor collections both recover
    the original order. Two generated stages cannot merge. -/
theorem thermal_stage_order (ee : Q e e) {U V : X → Prop}
    (u : PairedAfter Q e o K L n U) (v : PairedAfter Q e o K L j V) :
    let F := PairedOutputs Q e o K L
    let answers := fun (A : X → Prop) t => ∃ a, A a ∧ LabelMate K L e a t
    ((∀ z, U z → V z) ↔ ∀ t, TableLabels K L t → answers U t → answers V t) ∧
    ((∀ z, U z → V z) ↔ ∀ z, F U z → F V z) := by
  intro F answers
  refine ⟨⟨?_,?_⟩,⟨thermal_pair_map Q e o K L,?_⟩⟩
  · rintro sub _ _ ⟨x,ux,hit⟩
    exact ⟨x,sub x ux,hit⟩
  · intro sub z uz
    have label := thermal_pair_labels w kc u z uz
    obtain ⟨t,lt,zt⟩ := thermal_mate_total w ee kc lp label
    exact (thermal_stage_mate w kc lp ee label zt v).mpr (sub t lt ⟨z,uz,zt⟩)
  intro sub
  rcases thermal_paired_cut w kc lp v n U u with le|jump
  · exact le
  obtain ⟨_,_,_,_,d,_,_,_,_,_,_,_,_,_,high,_,fresh,_⟩ := thermal_pair_new_test w ee kc lp u
  exact (fresh d (jump d (sub d high.1)) am_refl).elim

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
