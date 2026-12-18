import RHZonalSequence
import RHZonalInterval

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- A zero can first occur only at an exact count label. -/
theorem zstep_zero (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hj : rc_count Q e o j) (step : ZStep Q e o l j k a b) :
    SameRow Q b o ↔ SameRow Q a o ∨ ZLabel Q e o j l := by
  obtain ⟨r,t,q,u,v,jk,kr,jr,lq,qa,prod,vb⟩ := step
  have label : ZLabel Q e o j t := ⟨k,r,jk,kr,jr⟩
  have nv := aq_live w prod (roc_live w hj jk) (roc_live w (rc_succ hj jk) kr)
  constructor
  · intro bo
    rcases (am_zero w qa).mp ((am_zero w vb).mpr (.inr bo)) with qo|ao
    · exact .inr ⟨k,r,jk,kr,am_move w jr am_refl am_refl
        (am_rev ((rc_add_zero w qo).mp lq))⟩
    exact .inl ao
  intro either
  apply Or.resolve_left ((am_zero w vb).mp ?_) nv
  apply (am_zero w qa).mpr
  rcases either with ao|atj
  · exact .inr ao
  have eq := zlabel_unique w pin hj atj label
  subst t
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) l).2
  exact .inl ((an_group w).cancel lq zero am_refl)

theorem zcoeff_support (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (label : ZLabel Q e o n l) (path : ZCoeff Q e o l j a) :
    ¬ SameRow Q a o ↔ Within Q e o j n := by
  refine path (fun j a => ¬ SameRow Q a o ↔ Within Q e o j n) ?_ ?_
  · exact ⟨fun _ => ⟨n,hn,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1⟩,
      fun _ => am_one_live w⟩
  intro i k x y hi _ ih step
  have zero := zstep_zero w pin hi step
  have next := within_succ_iff w pin hi hn (zstep_succ step)
  constructor
  · intro ny
    refine next.mpr ⟨ih.mp (fun xo => ny (zero.mpr (.inl xo))),?_⟩
    intro eq
    subst i
    exact ny (zero.mpr (.inr label))
  intro kn yo
  have both := next.mp kn
  rcases zero.mp yo with xo|match'
  · exact ih.mpr both.1 xo
  exact both.2 (zlabel_injective w pin hi hn match' label)

theorem zcoeff_cut (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (label : ZLabel Q e o n l) (path : ZCoeff Q e o l j a) :
    SameRow Q a o ↔ ¬ Within Q e o j n := by
  have support := zcoeff_support w pin hn label path
  exact ⟨fun ao jn => support.mpr jn ao,
    fun out => (ro_cases w a).resolve_right (fun na => out (support.mp na))⟩

theorem zcoeff_zero_label (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : ZCoeff Q e o l j a) (ao : SameRow Q a o) :
    ∃ n, rc_count Q e o n ∧ ZLabel Q e o n l := by
  refine path (fun _ a => SameRow Q a o → ∃ n, rc_count Q e o n ∧ ZLabel Q e o n l)
    (fun eo => (am_one_live w eo).elim) ?_ ao
  intro i _ _ _ hi _ ih step zero
  rcases (zstep_zero w pin hi step).mp zero with prev|label
  · exact ih prev
  exact ⟨i,hi,label⟩

/-- Any vanishing coefficient is equivalent to finite support. The
    degree is the unique count whose shifted square is the parameter. -/
theorem zcoeff_terminates (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rl : Aligned Q e l) :
    (∃ j a, ZCoeff Q e o l j a ∧ SameRow Q a o) ↔
      ∃ n, rc_count Q e o n ∧ ZLabel Q e o n l ∧
        (∀ m, rc_count Q e o m → ZLabel Q e o m l → m = n) ∧
        ∀ j a, ZCoeff Q e o l j a → (SameRow Q a o ↔ ¬ Within Q e o j n) := by
  constructor
  · rintro ⟨j,a,path,ao⟩
    obtain ⟨n,hn,label⟩ := zcoeff_zero_label w pin path ao
    exact ⟨n,hn,label,fun _ hm other => zlabel_injective w pin hm hn other label,
      fun _ _ => zcoeff_cut w pin hn label⟩
  rintro ⟨n,hn,_,_,cut⟩
  obtain ⟨k,nk⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨b,path⟩ := zcoeff_total w pin rl (rc_succ hn nk)
  exact ⟨k,b,path,(cut k b path).mpr
    (fun kn => ((within_succ_iff w pin hn hn nk).mp kn).2 rfl)⟩

#print axioms zstep_zero
#print axioms zcoeff_support
#print axioms zcoeff_cut
#print axioms zcoeff_zero_label
#print axioms zcoeff_terminates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
