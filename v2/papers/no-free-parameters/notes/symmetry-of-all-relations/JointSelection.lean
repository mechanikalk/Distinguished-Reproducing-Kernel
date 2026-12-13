import Joint
import Pairing
import Selection

/-!
Allow the rule C, all masses and all four pair values to vary together.
The hypotheses on C do not assume a weighted sum, normalization, or
associativity. The values of the masses must agree with the rule on
single-site comparisons. The returned rule must agree on all input tables.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Six
open Joint

theorem enumeration : Enumeration sites := ⟨unweighted.1,unweighted.2.1⟩

def JointSolution (D : Data Pt) :=
  PairComplete law D.k ∧ LocalRule D.rule ∧
  D.mass = observe D.rule (tag D.k) ∧ (∀ x, 0 < D.mass x) ∧ rebuild D = D

def canonical (H : Kernel Pt) : Data Pt := weighted sites H (fun _ => 1)

theorem joint_characterization (D : Data Pt) :
    JointSolution D ↔ PairComplete law D.k ∧ square sites D.k = D.k ∧ D = canonical D.k := by
  rcases D with ⟨H,m,C⟩
  change (PairComplete law H ∧ LocalRule C ∧ m = observe C (tag H) ∧
    (∀ x, 0 < m x) ∧ rebuild ⟨H,m,C⟩ = ⟨H,m,C⟩) ↔
    PairComplete law H ∧ square sites H = H ∧ Data.mk H m C = canonical H
  constructor
  · rintro ⟨full,loc,link,pos,ret⟩
    have r := recognizes_of_pairs full
    obtain ⟨w,rfl⟩ := (local_iff C).mp loc
    have eq := link.trans (observe_product enumeration r w)
    clear link
    subst m
    obtain ⟨rfl,sq⟩ := (joint_iff enumeration r w pos).mp ret
    exact ⟨full,sq,rfl⟩
  · rintro ⟨full,sq,eq⟩
    have r := recognizes_of_pairs full
    have hm : m = fun _ => 1 := congrArg Data.mass eq
    have hc : C = compose (fun _ => 1) := congrArg Data.rule eq
    subst m C
    have pos : ∀ _x : Pt, (0 : Rat) < 1 := fun _ => by decide +kernel
    exact ⟨full,(local_iff _).mpr ⟨_,rfl⟩,(observe_product enumeration r _).symm,pos,
      (joint_iff enumeration r _ pos).mpr ⟨rfl,sq⟩⟩

/-- Complete list for the six-site state, including the rule and the measure. -/
theorem all_joint_solutions (D : Data Pt) :
    JointSolution D ↔ ∃ a b c d, Options a b c d ∧ D = canonical (pattern a b c d) := by
  rw [joint_characterization]
  constructor
  · rintro ⟨p,sq,eq⟩
    obtain ⟨a,b,c,d,h,opt⟩ := (all_solutions D.k).mp ⟨p,sq⟩
    exact ⟨a,b,c,d,opt,eq.trans (congrArg canonical h)⟩
  · rintro ⟨a,b,c,d,h,rfl⟩
    exact ⟨(sufficient h).1,(sufficient h).2,rfl⟩

theorem solution : JointSolution (canonical K) :=
  (joint_characterization _).mpr ⟨pair_complete,reproduce,rfl⟩

theorem selected_joint (D : Data Pt) :
    JointSolution D ∧ SingleNegative D.k ↔ D = canonical K := by
  constructor
  · rintro ⟨s,n⟩
    obtain ⟨p,sq,eq⟩ := (joint_characterization D).mp s
    exact eq.trans (congrArg canonical ((selected D.k).mp ⟨p,sq,n⟩))
  · rintro rfl
    exact ⟨solution,fun x => ⟨turn x,generated x⟩⟩

/-- No choice of the three marks in any of the four solutions helps. -/
theorem joint_obstruction {D : Data Pt} (s : JointSolution D) (e f i : Pt) :
    ¬ LocalBook.Pressure (zeros D.k) e f i := by
  obtain ⟨p,sq,_⟩ := (joint_characterization D).mp s
  exact obstruction_all p sq e f i

theorem unique_rule_from_transport (C : Rule Pt) (loc : LocalRule C) :
    (C K K = K ∧ ∀ A B, turnTable (C A B) = C (turnTable A) (turnTable B)) ↔
    C = compose (fun _ => 1) := by
  obtain ⟨w,rfl⟩ := (local_iff C).mp loc
  constructor
  · rintro ⟨ret,tr⟩
    exact congrArg compose ((weights_iff w ((compose_transport_iff w).mp tr)).mp ret)
  · intro eq
    rw [eq]
    exact ⟨(compose_one K).trans reproduce,(compose_transport_iff _).mpr (fun _ => rfl)⟩

/-- Even the measure is stationary under the selected K, as a left
fixed vector. No stochastic interpretation of the signed entries is needed. -/
theorem stationary (x : Pt) :
    (sites.map (fun z => (canonical K).mass z * K z x)).sum = (canonical K).mass x := by
  rcases x with ⟨s,i⟩
  cases s <;> cases i <;> decide +kernel

#print axioms enumeration
#print axioms joint_characterization
#print axioms all_joint_solutions
#print axioms solution
#print axioms selected_joint
#print axioms joint_obstruction
#print axioms unique_rule_from_transport
#print axioms stationary
end Concise.NativeIncidenceDiagram.SymmetryTest.Six
