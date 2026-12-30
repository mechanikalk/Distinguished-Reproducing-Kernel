import TraceAdjoints
import TraceBlank
import TraceCross
import TraceLabel
import TraceOne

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

/-- An involution fixing every generated point, including the entire
    union, that changes contact with the unit. -/
theorem trace_restricted_swap (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (obs : TraceOneObstruction Q e o K L) :
    let F := PairedOutputs Q e o K L
    let H := ReachedRows Q e o K L
    let G := fun (U : X → Prop) x y z => U x ∧ U y ∧ thermal_rebuild_trace F U x y z
    ∃ A : X → X → Prop, (∀ a b, A a b → A b a) ∧
      (∀ a b, (∃ c, A a c ∧ A c b) ↔ SameRow Q a b) ∧
      (∀ a b, H a → (A a b ↔ SameRow Q a b)) ∧
      (∀ U : X → Prop, (∀ z, U z → H z) → (∀ a b, U a → SameRow Q a b → U b) →
        ∀ a b c i j k, A a i → A b j → A c k → (G U a b c ↔ G U i j k)) ∧
      ∃ x y, A x y ∧ A e e ∧ Q x e ∧ ¬ Q y e := by
  intro F H G
  obtain ⟨_,_,x,y,_,_,_,_,xe,ny,_,_,_,swap,unit,rev,square,fixed,_⟩ := obs
  let A := TraceOneSwap Q x y
  have hist := thermal_pair_union w ee kc lp
  have fix : ∀ a b, H a → (A a b ↔ SameRow Q a b) := by
    intro a b ha
    obtain ⟨n,V,run,va⟩ := (hist a).mp ha
    obtain ⟨_,cube⟩ := repeat_label w kc lp (thermal_pair_labels w kc run a va)
    exact fixed a b (cube_input w cube).2
  refine ⟨A,rev,square,fix,?_,x,y,swap,unit,xe,ny⟩
  intro U sub move
  have flip : ∀ {a b c}, thermal_rebuild_trace F U a b c → thermal_rebuild_trace F U b a c :=
    fun h => ⟨h.1,fun _ ub ua => h.2 _ ua ub⟩
  have send : ∀ {a b c i j k}, A a i → A b j → A c k → G U a b c → G U i j k := by
    rintro a b c i j k ai bj ck ⟨ua,ub,hit⟩
    have ar := (fix a i (sub a ua)).mp ai
    have br := (fix b j (sub b ub)).mp bj
    have cr := (fix c k (sub c hit.1)).mp ck
    have moved := flip (trace_one_move w kc br (flip (trace_one_move w kc ar hit)))
    refine ⟨move a i ua ar,move b j ub br,move c k hit.1 cr,?_⟩
    intro V vi vj
    rcases moved.2 V vi vj with ⟨r,s,vr,vs,h⟩|⟨r,s,mr,ms,h⟩
    · exact .inl ⟨r,s,vr,vs,(kc _ _ _).mpr ((ac_move w am_refl am_refl cr).1 ((kc _ _ _).mp h))⟩
    exact .inr ⟨r,s,mr,ms,(lp _ _ _).mpr ((ac_move w am_refl am_refl cr).2 ((lp _ _ _).mp h))⟩
  intro a b c i j k ai bj ck
  exact ⟨send ai bj ck,send (rev _ _ ai) (rev _ _ bj) (rev _ _ ck)⟩

/-- An output is visible on a pair and absent from every singleton. -/
def TraceOnlyPair (T : X → X → X → Prop) (k : X) : Prop :=
  (∃ x y, T x y k) ∧ ∀ a, ¬ T a a k

theorem trace_marker_cut (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (obs : TraceOneObstruction Q e o K L) :
    let F := PairedOutputs Q e o K L
    let U₁ := F (SameRow Q e)
    ∀ n U, PairedAfter Q e o K L n U →
      ((∃ k, TraceOnlyPair (thermal_rebuild_trace F U) k) ↔ ∀ z, F U₁ z → U z) := by
  intro F U₁ n U run
  have one : PairedAfter Q e o K L e U₁ := fun _ start next =>
    next o e _ (start o am_refl) (an_swap w ((rc_add_zero w am_refl).mpr am_refl))
  constructor
  · rintro ⟨k,⟨_,_,hit⟩,no⟩
    apply (thermal_paired_cut w kc lp one n U run).resolve_left
    intro sub
    have sat := obs.1 e e (ap_scalar w am_unit) (thermal_le_same w am_refl) e k
    exact no e ⟨hit.1,(sat.mpr (sub k hit.1)).2⟩
  intro sub
  obtain ⟨k,⟨x,y,hit⟩,no⟩ := trace_two_label w ee kc lp
  exact ⟨k,⟨x,y,sub _ hit.1,hit.2⟩,fun a h => no a ⟨hit.1,h.2⟩⟩

/-- All thresholds and obstructions are compared on one solution.
    Only the blank decoder is asserted to reconstruct contact here. -/
def TraceStageFacts (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  let F := PairedOutputs Q e o K L
  let H := ReachedRows Q e o K L
  let G := fun (U : X → Prop) x y z => U x ∧ U y ∧ thermal_rebuild_trace F U x y z
  let U₁ := F (SameRow Q e)
  let U₂ := F U₁
  TraceOneObstruction Q e o K L ∧ TraceBlankCut Q e o K L ∧
  (∃ A : X → X → Prop, (∀ a b, A a b → A b a) ∧
      (∀ a b, (∃ c, A a c ∧ A c b) ↔ SameRow Q a b) ∧
      (∀ a b, H a → (A a b ↔ SameRow Q a b)) ∧
      (∀ U : X → Prop, (∀ z, U z → H z) → (∀ a b, U a → SameRow Q a b → U b) →
        ∀ a b c i j k, A a i → A b j → A c k → (G U a b c ↔ G U i j k)) ∧
      ∃ x y, A x y ∧ A e e ∧ Q x e ∧ ¬ Q y e) ∧
  (∀ U k, TraceOnlyPair (thermal_rebuild_trace F U) k →
    ∀ x y, thermal_rebuild_trace F U x y k ↔ K x y k ∨ K y x k) ∧
  (∀ U, TraceSkewPair Q e o U →
    ∃ x y n, U x ∧ U y ∧ IntrinsicSum Q e n o ∧ am_star Q e o n n ∧
      am_mul Q e o x y e ∧
      (∃ b c, am_star Q e o x b ∧ IntrinsicSum Q x b o ∧ am_star Q e o y c ∧ IntrinsicSum Q y c o) ∧
      (∀ r s u v t a, am_mul Q e o x r s → am_mul Q e o x u v → IntrinsicSum Q v t o →
        (ap_value Q e o s u a ↔ ap_value Q e o r t a)) ∧
      (∀ r s u v t a, am_mul Q e o y r s → am_mul Q e o y u v → IntrinsicSum Q v t o →
        (ap_value Q e o s u a ↔ ap_value Q e o r t a)) ∧
      (∀ r s u v a, am_mul Q e o n r s → am_mul Q e o n u v →
        (ap_value Q e o s u a ↔ ap_value Q e o r v a)) ∧
      ap_value Q e o x y n ∧ ap_value Q e o y x n ∧ K x y o ∧ K y x o) ∧
  ¬ TraceSkewPair Q e o U₁ ∧ TraceSkewPair Q e o U₂ ∧ ¬ U₂ o ∧ F U₂ o ∧
  ∃ d h k l, IntrinsicSum Q e e d ∧ hs_cube Q e o d h ∧
    IntrinsicSum Q h k o ∧ am_mul Q e o k l e ∧ Q k l ∧
    ∀ n U, PairedAfter Q e o K L n U →
      (U k ↔ ∀ z, U₂ z → U z) ∧
      (U k ↔ TraceSkewPair Q e o U) ∧
      (U k ↔ ∃ j, TraceOnlyPair (thermal_rebuild_trace F U) j) ∧
      (U k ↔ F U o)

/-- The original three clauses. In particular there is no new stage,
    motion, adjoint or observability assumption. -/
theorem trace_stages_from_datum (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L,
      Origin Q o ∧ rax_solution Q e K L ∧
      TraceStageFacts Q e o K L ∧ hs_member K L (TraceStageFacts Q e o K L) := by
  obtain ⟨mark,all⟩ := polar_select given
  refine ⟨mark,?_⟩
  intro e ee
  have tables : ∃ K L, rax_solution Q e K L := ⟨_,_,(all e ee).1⟩
  obtain ⟨K,L,sol⟩ := tables
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  suffices out : TraceStageFacts Q e o K L from
    ⟨o,K,L,ra_origin w,sol,out,(hs_member_rule sol _).mp out⟩
  unfold TraceStageFacts
  intro F H G U₁ U₂
  have one : PairedAfter Q e o K L e U₁ := fun _ start next =>
    next o e _ (start o am_refl) (an_swap w ((rc_add_zero w am_refl).mpr am_refl))
  obtain ⟨_,_,_,_,k,l,_,_,_,_,_,_,_,_,_,_,_,_,kl,
    d,_,h,two,_,_,cube,hk⟩ := sight_collision w kc lp
  obtain ⟨_,_,gap,_,contact,_⟩ := thermal_exception_return w ee kc lp two cube hk kl
  have wk := (thermal_exception_reach w ee kc lp two cube hk).1
  have mate := (thermal_mate_read w ee kc lp).mpr (.inl contact)
  have obs := thermal_trace_one w ee kc lp
  have cuts := trace_skew_cut w ee kc lp
  have miss : ¬ U₂ o := thermal_second_no_blank w kc lp
  refine ⟨obs,thermal_trace_blank w ee kc lp,trace_restricted_swap w ee kc lp obs,?_,
    fun _ h => trace_skew_emits w kc h,fun h => miss ((cuts _ _ one).1.mp h),
    trace_skew_ready w ee kc lp,miss,(thermal_pair_blank w ee kc lp (U':=SameRow Q e) am_refl).2 o am_refl,
    d,h,k,l,two,cube,hk,kl,contact,?_⟩
  · rintro U i ⟨⟨_,_,hit⟩,no⟩
    exact thermal_trace_cross w ee kc lp hit.1 no
  intro n U run
  have level := (thermal_stage_threshold w kc lp ee one gap wk mate run).2
  obtain ⟨skew,emit⟩ := cuts n U run
  have pre := level.trans emit.symm
  exact ⟨level,pre.trans skew.symm,level.trans (trace_marker_cut w ee kc lp obs n U run).symm,pre⟩

theorem trace_stages_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ TraceStageFacts Q e o K L := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,tables,out,_⟩ :=
    (trace_stages_from_datum (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,zero,tables,out⟩

#print axioms trace_stages_from_datum
#print axioms trace_stages_witness
end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
