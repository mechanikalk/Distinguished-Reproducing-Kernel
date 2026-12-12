import NativeReplayStorageWire

/-! The finite program has no facts with empty antecedent. It operates
on statements about a common incidence structure and common marks.
The interpretation of each implication is proved separately. -/
set_option genInjectivity false
set_option maxHeartbeats 9000000
set_option maxRecDepth 15000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeClosureProof

def rules : Table := [
  ([19],0), -- rectangle exclusion
  ([15],1), -- restricted pencils
  ([16],2), -- finite drawings
  ([14],3), -- rapid tests
  ([14],4), -- one limit per incident axis pair
  ([3,2,1],5), -- single-drawing limit separation
  ([3,5],6), -- full convergence
  ([6,5],7), -- agreement for equivalent names
  ([2,7],8), -- nonzero positive numerals
  ([2,7],9), -- all finite operations
  ([6,9,3,7],10), -- partial axis
  ([10,1,0,4],11), -- density
  ([3,5,6,11],12), -- full drawing limits
  ([10,11],13), -- marked scalar axis
  ([1,0,13],14), -- marked chart
  ([14],15), -- full pencils
  ([14],16), -- full geometric drawings
  ([15,16,12],17), -- calibration
  ([17,0],18), -- ordered frame
  ([14],19), -- dimension-two realization
  ([19],20), -- unique fixed report
  ([19,18],21), -- translations and symmetries
  ([19,18],22), -- axis arithmetic and logic
  ([19,18],23), -- metric laws
  ([19,18],24), -- two orientations
  ([21,22,23,24],25), -- foundations
  ([23],26), -- two-sided inverses
  ([23],27), -- anisotropy
  ([23],28), -- quadrance and spread normalization
  ([19],29), -- dimension rigidity
  ([19],30), -- recovered relation
  ([14],31), -- integer steps
  ([31],32), -- code agreement
  ([32,3,4],33), -- point sequence tests
  ([19,18],34), -- secant equivalence
  ([32,33],3), -- rapid tests
  ([32,33],4) -- one limit per incident axis pair
]

inductive Route where
  | drawing
  | point
  | chart

def basis : Route → List Nat
  | .drawing => [0,1,2,3,4]
  | .point => [0,1,2,31,33]
  | .chart => [14]

def allFacts := List.range 35
def ask (s : Route) : Question := (basis s,allFacts)
def derive (s : Route) : Proof := (saturate rules (basis s)).2

theorem routes (s : Route) : complete rules (ask s) (derive s)=true := by
  cases s <;> decide

theorem sizes :
    (derive .drawing).length=30 ∧ (derive .point).length=30 ∧ (derive .chart).length=34 := by
  decide

theorem empty : (saturate rules []).1.2=[] := by decide

theorem consequence (s : Route) (n : Nat) :
    n<35 ↔ ∀ V, Models V rules → Holds V (basis s) → V n :=
  List.mem_range.symm.trans (least (routes s) n)

theorem proper (r : Rule) (hr : r ∈ rules) : r.2 ∉ r.1 ∧ r.1≠[] ∧ r.2<35 ∧ ∀ j ∈ r.1, j<35 := by
  have ok : rules.all (fun r => decide (r.2 ∉ r.1 ∧ r.1≠[] ∧ r.2<35 ∧ ∀ j ∈ r.1, j<35))=true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp ok _ hr)

theorem has_rule (n : Nat) (hn : n<35) : ∃ r ∈ rules, r.2=n := by
  have h : allFacts.all (fun n => rules.any (fun r => decide (r.2=n)))=true := by decide
  obtain ⟨r,hr,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h n (List.mem_range.mpr hn))
  exact ⟨r,hr,of_decide_eq_true he⟩

#print axioms routes
#print axioms consequence
#print axioms empty
end Concise.NativeIncidenceDiagram.Journal
