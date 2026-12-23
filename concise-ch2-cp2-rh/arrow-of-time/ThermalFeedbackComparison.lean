import ArrowPaired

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
variable {e o f n d : X}

/-- Compare the two evaluations one can make with the new peak.
    Both outputs occur in the following image of the two tables.
    Only the diagonal yields its peak. -/
theorem thermal_feedback_compare (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {V : X → Prop} {s : X} (peak : RadiusPeak Q e o V d s)
    (ve : V e) (different : ¬ SameRow Q d e) (aligned : Aligned Q e d) :
    let W := PairedOutputs Q e o K L V
    ∃ a b t, K d e a ∧ ac_shift Q e o d a ∧ W a ∧
      K d d b ∧ ac_shift Q e o s b ∧ (∃ y, MatchedRows Q e o K L V y ∧ L y y b) ∧
      am_mul Q e o b b t ∧ RadiusPeak Q e o W b t ∧ ro_less Q e o s t ∧
      ∀ z, K d e z → W z ∧ ¬ SameRow Q z b ∧
        ∀ r, ap_value Q e o z z r → ¬ SameRow Q r t := by
  intro W
  obtain ⟨b,t,h,c,bb,partner,add,sq,cube,b2,grow,_,top,_,eq,tie⟩ :=
    thermal_retained_peak w kc lp peak
  obtain ⟨a,hit,_⟩ := (ac_total w d e).1
  have ka := (kc d e a).mpr hit
  obtain ⟨p,dp,pa⟩ := hit
  have da := hs_shift_move w pa (ap_unique w dp (ap_scalar w aligned)) am_refl
  have vb : W b := .inl ⟨d,d,peak.1,peak.1,bb⟩
  have high : RadiusPeak Q e o W b t :=
    ⟨vb,top.2.1,fun y r hy yy => top.2.2 y r (Or.inr hy) yy⟩
  refine ⟨a,b,t,ka,da,.inl ⟨d,e,peak.1,ve,ka⟩,bb,⟨h,c,add,sq,cube⟩,
    partner,b2,high,grow,?_⟩
  intro z dz
  have wz : W z := .inl ⟨d,e,peak.1,ve,dz⟩
  have ne : ¬ SameRow Q z b := fun same => different (tie d e z (.inl ⟨peak.1,ve,dz⟩) same)
  exact ⟨wz,ne,fun r zz rt => ne ((eq z r (Or.inr wz) zz).mp rt)⟩

/-- The paired collections lie on a single chain. For every generated
    U, every other generated collection lies at or below U, or contains
    the whole next paired image of U. No comparison of indices is used. -/
theorem thermal_paired_cut (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U : X → Prop} (run : PairedAfter Q e o K L n U) :
    ∀ j V, PairedAfter Q e o K L j V →
      (∀ z, V z → U z) ∨ (∀ z, PairedOutputs Q e o K L U z → V z) := by
  let F := PairedOutputs Q e o K L
  let cut := fun A : X → Prop => ∀ j B, PairedAfter Q e o K L j B →
      (∀ z, B z → A z) ∨ (∀ z, F A z → B z)
  suffices all : PairedAfter Q e o K L n U ∧ cut U from all.2
  refine run (fun i A => PairedAfter Q e o K L i A ∧ cut A) ?_ ?_
  · intro i zero
    refine ⟨fun _ start _ => start i zero,?_⟩
    intro j V other
    suffices out : PairedAfter Q e o K L j V ∧
        ((∀ z, V z → SameRow Q e z) ∨ (∀ z, F (SameRow Q e) z → V z)) from out.2
    refine other (fun k B => PairedAfter Q e o K L k B ∧
      ((∀ z, B z → SameRow Q e z) ∨ (∀ z, F (SameRow Q e) z → B z))) ?_ ?_
    · exact fun k z => ⟨fun _ start _ => start k z,.inl (fun _ h => h)⟩
    rintro a b A ⟨past,_⟩ ab
    exact ⟨fun _ start next => next a b A (past _ start next) ab,
      .inr (thermal_pair_map Q e o K L (thermal_pair_keep w kc lp past).1)⟩
  rintro i k A ⟨past,ih⟩ ik
  have step : PairedAfter Q e o K L k (F A) :=
    fun _ start next => next i k A (past _ start next) ik
  refine ⟨step,?_⟩
  intro j V other
  suffices out : PairedAfter Q e o K L j V ∧
      ((∀ z, V z → F A z) ∨ (∀ z, F (F A) z → V z)) from out.2
  refine other (fun l B => PairedAfter Q e o K L l B ∧
      ((∀ z, B z → F A z) ∨ (∀ z, F (F A) z → B z))) ?_ ?_
  · exact fun l z => ⟨fun _ start _ => start l z,.inl (thermal_pair_keep w kc lp step).1⟩
  rintro a b B ⟨earlier,_⟩ ab
  refine ⟨fun _ start next => next a b B (earlier _ start next) ab,?_⟩
  exact (ih a B earlier).imp (thermal_pair_map Q e o K L) (thermal_pair_map Q e o K L)

/-- Order the generated stages by new answers and recover the immediate successor.
    Compare the next two peaks with the output from the unit column. -/
theorem thermal_feedback_from_datum (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L,
    Origin Q o ∧ rax_solution Q e K L ∧
    let F := PairedOutputs Q e o K L
    let H := ReachedRows Q e o K L
    -- H contains the unit and is the least nonempty collection closed under F.
    H e ∧ (∀ z, F H z ↔ H z) ∧
    (∀ A : X → Prop, (∃ x, A x) → (∀ z, F A z → A z) → ∀ z, H z → A z) ∧
    (∀ n, rc_count Q e o n → ∃ U, PairedAfter Q e o K L n U) ∧
    -- Hide the two stage indices. An answer means some row passes this test.
    (let answers := fun (U : X → Prop) t => ∃ a, U a ∧ LabelMate K L e a t
     ∀ U V, (∃ n, PairedAfter Q e o K L n U) → (∃ j, PairedAfter Q e o K L j V) →
      ((∀ z, U z → V z) ∨ (∀ z, V z → U z)) ∧
      ((∃ z, V z ∧ ¬ U z) ↔ ∀ z, F U z → V z) ∧
      ((∃ z, V z ∧ ¬ U z) ↔ ∃ t, answers V t ∧ ¬ answers U t) ∧
      -- The immediate successor is the least stage exhibiting a new row.
      ((∀ z, F U z ↔ V z) ↔ (∃ z, V z ∧ ¬ U z) ∧
        ∀ B, (∃ k, PairedAfter Q e o K L k B) →
          (∃ z, B z ∧ ¬ U z) → ∀ z, V z → B z)) ∧
    -- The next peak is fresh even up to row agreement. Both faces attain it.
    ∀ n U, PairedAfter Q e o K L n U →
      let V := F U
      let W := F V
      (∀ z, U z → V z) ∧
      ∃ x r d s, RadiusPeak Q e o U x r ∧ K x x d ∧
        (∃ y, MatchedRows Q e o K L U y ∧ L y y d) ∧
        ac_shift Q e o r d ∧ am_mul Q e o d d s ∧
        RadiusPeak Q e o V d s ∧ ro_less Q e o r s ∧ (∀ z, U z → ¬ SameRow Q d z) ∧
        -- One step later, compare the unit column and diagonal at the same new input.
        ∃ a b t, K d e a ∧ ac_shift Q e o d a ∧ W a ∧
          K d d b ∧ ac_shift Q e o s b ∧ (∃ y, MatchedRows Q e o K L V y ∧ L y y b) ∧
          am_mul Q e o b b t ∧ RadiusPeak Q e o W b t ∧ ro_less Q e o s t ∧
          ∀ z, K d e z → W z ∧ ¬ SameRow Q z b ∧
            ∀ r, ap_value Q e o z z r → ¬ SameRow Q r t := by
  obtain ⟨mark,all⟩ := polar_select given
  refine ⟨mark,?_⟩
  intro e ee
  have tables : ∃ K L, rax_solution Q e K L := ⟨_,_,(all e ee).1⟩
  obtain ⟨K,L,sol⟩ := tables
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨he,fixed,least⟩ := thermal_pair_least w ee kc lp
  refine ⟨o,_,_,ra_origin w,sol,he,fixed,least,fun _ => thermal_pair_after _ _,?_,?_⟩
  · intro answers U V
    rintro ⟨n,run⟩ ⟨j,other⟩
    have pass := thermal_paired_cut w kc lp run
    obtain ⟨keep,_,_,_,d,_,_,t,_,_,_,_,_,_,top,_,fresh,_,dt,miss⟩ :=
      thermal_pair_new_test w ee kc lp run
    have send : ∀ B, (∃ k, PairedAfter Q e o K L k B) →
        (∃ z, B z ∧ ¬ U z) → ∀ z, PairedOutputs Q e o K L U z → B z := by
      rintro B ⟨k,past⟩ ⟨z,hit,gap⟩
      exact (pass k B past).resolve_left (fun le => gap (le z hit))
    have more := send V ⟨j,other⟩
    have newRow : ¬ U d := fun hd => fresh d hd am_refl
    refine ⟨?_,⟨more,fun h => ⟨d,h d top.1,newRow⟩⟩,?_,?_⟩
    · rcases pass j V other with small|big
      · exact .inr small
      exact .inl (fun z hit => big z (keep z hit))
    · constructor
      · exact fun gap => ⟨t,⟨d,more gap d top.1,dt⟩,miss⟩
      rintro ⟨a,⟨y,vy,matchY⟩,none⟩
      exact ⟨y,vy,fun uy => none ⟨y,uy,matchY⟩⟩
    constructor
    · intro eq
      exact ⟨⟨d,(eq d).mp top.1,newRow⟩,
        fun B stage gap z vz => send B stage gap z ((eq z).mpr vz)⟩
    rintro ⟨gap,leastNext⟩
    obtain ⟨k,add⟩ := (an_group w).reversible.toProbeSum.total n e
    have again : PairedAfter Q e o K L k (PairedOutputs Q e o K L U) :=
      fun _ start next => next n k U (run _ start next) add
    have back := leastNext _ ⟨k,again⟩ ⟨d,top.1,newRow⟩
    exact fun z => ⟨more gap z,back z⟩
  intro n U run
  have ue := (thermal_pair_keep w kc lp run).1 e am_refl
  obtain ⟨keep,_,x,r,d,s,h,_,peak,xd,partner,add,cube,ds,top,grow,fresh,_⟩ :=
    thermal_pair_new_test w ee kc lp run
  obtain ⟨c,sq,hc⟩ := cube
  exact ⟨keep,x,r,d,s,peak,xd,partner,⟨h,c,add,sq,hc⟩,ds,top,grow,fresh,
    thermal_feedback_compare w kc lp top (keep e ue) (fresh e ue)
      ((compact_entries w kc).1 x x d xd)⟩

/-- The first pair of distinct feedback outputs on an actual solution. -/
theorem thermal_feedback_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o d a b : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      K e e d ∧ K d e a ∧ K d d b ∧ ¬ SameRow Q a b := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,solution,_,_,_,_,_,stages⟩ :=
    (thermal_feedback_from_datum (polar_recover sol ee)).2 e ee
  have start : PairedAfter Q e o K L o (SameRow Q e) := fun _ base _ => base o am_refl
  obtain ⟨_,x,_,d,_,peak,xd,_,_,_,_,_,_,a,b,_,da,_,_,db,_,_,_,_,_,sep⟩ :=
    stages o _ start
  obtain ⟨_,_,_,_,_,w,kc,_⟩ := au_criterion.mp (rax_solution_iff.mp solution)
  have ed := (kc e e d).mpr ((ac_move w (am_rev peak.1) (am_rev peak.1) am_refl).1
    ((kc x x d).mp xd))
  exact ⟨X,Q,e,o,d,a,b,K,L,ee,zero,solution,ed,da,db,(sep a da).2.1⟩

#print axioms thermal_feedback_from_datum
#print axioms thermal_feedback_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
