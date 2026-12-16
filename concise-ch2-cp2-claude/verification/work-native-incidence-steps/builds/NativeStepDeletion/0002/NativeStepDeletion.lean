import NativeStepSupport
import NativeStepRigidity

/-! The input condition asks only for recovery of true statements
from other true statements in the same book. Rule validity is a theorem
of the specified meanings. No chart, candidate or true address occurs
as a separate premise. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.TransferBook
open NativeClosureProof
open NativeClaimRecovery (Recoverable)
open NativeRelationSelection (orthogonal)
variable {X : Type} {Q : X → X → Prop} {e f i : X}
variable {T : Table} {V U : Interpretation}

def Delete (T : Table) (V : Interpretation) :=
  ∀ n, V n → ∃ xs p, n ∉ xs ∧ Holds V xs ∧ check T (xs,[n]) p=true

theorem delete_iff (h : Models V T) (noSelf : ∀ r ∈ T, r.2 ∉ r.1) : Delete T V ↔ Recoverable T V := by
  constructor
  · intro g
    refine ⟨h,fun n hn => ?_⟩
    obtain ⟨xs,p,hx,hv,hp⟩ := g n hn
    exact ⟨xs,hx,hv,sound hp⟩
  · intro g n hn
    obtain ⟨r,hr,rfl,hx⟩ := (recoverable_support g n).mp hn
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hr
    refine ⟨r.1,[k],noSelf r hr,hx,?_⟩
    have ok : includes r.1 r.1=true := (includes_iff _ _).mpr (fun _ hm => hm)
    simp [check,run,hk,ok,includes_iff]

theorem Linked.recovery {C : Nat → Type} (h : Linked C U V) :
    Recoverable Journal.rules U ∧ Recoverable rules V ↔ Full U V :=
  (and_congr journal_recovery_iff recovery_iff).trans h.exact

def Repairs (Q : X → X → Prop) (e f i : X) :=
  Delete Journal.rules (Journal.meaning Q e f i) ∧ Delete rules (meaning Q e f i)

theorem repairs_iff : Repairs Q e f i ↔ Joint Q e f i :=
  and_congr ((delete_iff (Journal.sound_rules Q e f i) journal_no_self).trans journal_recovery_iff)
    ((delete_iff (sound_rules Q e f i) (fun _ hr hj => ((proper hr).2.2 _ hj).2 rfl)).trans recovery_iff)

theorem repairs_chart : Repairs Q e f i ↔ MarkedChart Q e f i :=
  repairs_iff.trans joint_chart

/-- The conditional dimension claim has an actual witness once both
deletion tests hold, even when no witness was given in the input. -/
theorem Repairs.dimension (h : Repairs Q e f i) :
    Nonempty (Relabel (@orthogonal 2) Q) ∧ ∀ m, Relabel (@orthogonal m) Q → m=2 := by
  have u := (joint_full.mp (repairs_iff.mp h)).1
  exact ⟨(u 19).mpr (by decide),(u 29).mpr (by decide)⟩

/-- The second observation needs an incidence somewhere. The first
already induces the relation. The shared incidence is a consequence. -/
def Witnesses (Q : X → X → Prop) (e f : X) (k j : X → X → X) :=
  Edge (Incidence j) ∧ ∃ a g s t, Turn Q e f e a ∧ Turn Q e f f g ∧
    OpenReadout Q e f s k ∧ OpenReadout Q a g t j

def ReturnPair (k j : X → X → X) :=
  let Q := Incidence k
  ∃ e f i, Repairs Q e f i ∧ Witnesses Q e f k j

theorem witnesses_iff {k j : X → X → X} (h : Joint (Incidence k) e f i) :
    Witnesses (Incidence k) e f k j ↔ JointSecants (Incidence k) e f k j := by
  constructor
  · rintro ⟨⟨x,y,hy⟩,a,g,s,t,ha,hg,hk,hj⟩
    obtain ⟨C,rfl,rfl,rfl⟩ := joint_chart.mp h
    have l := asRelabel C
    have hm := moved_frame l (chart_frame C) ha hg
    obtain ⟨D,rfl,rfl⟩ := chart_of_frame l hm
    have eq := (hj.complete D hy).incidence l hm
    exact ⟨⟨x,y,eq ▸ hy,hy⟩,_,_,s,t,ha,hg,hk,hj⟩
  · rintro ⟨⟨x,y,_,hy⟩,g⟩
    exact ⟨⟨x,y,hy⟩,g⟩

theorem return_pair (k j : X → X → X) : ReturnPair k j ↔ JointPair k j := by
  constructor
  · rintro ⟨e,f,i,h,g⟩
    have m := repairs_iff.mp h
    exact ⟨e,f,i,m,(witnesses_iff m).mp g⟩
  · rintro ⟨e,f,i,h,g⟩
    exact ⟨e,f,i,repairs_iff.mpr h,(witnesses_iff h).mpr g⟩

theorem return_point (k j : X → X → X) : ReturnPair k j ↔ PointPair k j :=
  (return_pair k j).trans ((joint_pair k j).trans (motion_pair_iff k j))

#print axioms Linked.recovery
#print axioms delete_iff
#print axioms repairs_iff
#print axioms repairs_chart
#print axioms Repairs.dimension
#print axioms return_point
end Concise.NativeIncidenceDiagram.TransferBook
