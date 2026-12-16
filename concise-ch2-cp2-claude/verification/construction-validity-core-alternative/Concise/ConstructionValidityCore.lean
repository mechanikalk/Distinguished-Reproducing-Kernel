import Init
import Concise.IncidenceCertificateCore

/-!
Finite coefficient certificates for every node of the existing typed incidence
recipes. A coordinate equal to +1 or -1 is selected by the existing coefficient
checker. Both child claims and the current node claim occur in the recursive
formula; leaves are checked too. Acceptance entails these coefficient claims,
not a directly encoded geometric Valid proposition. Their geometric soundness
is a separate interpretation theorem. Nat and Lean's kernel remain foundations.
-/
namespace Concise.ConstructionValidityCore
open IncidenceCertificateCore

set_option genInjectivity false in
inductive UnitWitness where
  | positive0 | negative0 | positive1 | negative1 | positive2 | negative2

def coordinate {α : Type u} (w : UnitWitness) (v : Triple α) : α :=
  match w with
  | .positive0 | .negative0 => v.1
  | .positive1 | .negative1 => v.2.1
  | .positive2 | .negative2 => v.2.2

def unitPolynomial : UnitWitness → SignedPolynomial
  | .positive0 | .positive1 | .positive2 => sOne
  | .negative0 | .negative1 | .negative2 => sSub sZero sOne

def witnessFormula (v : Triple SignedPolynomial) (w : UnitWitness) : CubicCheckerCore.Formula :=
  coordinateFormula (coordinate w v) (unitPolynomial w)

def witnessCertificate (v : Triple SignedPolynomial) (w : UnitWitness) : CubicCheckerCore.Proof :=
  coordinateCertificate (coordinate w v) (unitPolynomial w)

def witnessAccepted (v : Triple SignedPolynomial) (w : UnitWitness) : Bool :=
  CubicCheckerCore.check (witnessCertificate v w) (witnessFormula v w)

/-- Selection is finite computation. The final candidate is still checked;
there is no claim that an arbitrary construction has a unit coordinate. -/
def chooseWitness (v : Triple SignedPolynomial) : UnitWitness :=
  if witnessAccepted v .positive0 then .positive0 else
  if witnessAccepted v .negative0 then .negative0 else
  if witnessAccepted v .positive1 then .positive1 else
  if witnessAccepted v .negative1 then .negative1 else
  if witnessAccepted v .positive2 then .positive2 else .negative2

def witness {k : Kind} (e : Construction k) : UnitWitness :=
  chooseWitness (eval symbolicFrame e)

def nodeFormula {k : Kind} (e : Construction k) : CubicCheckerCore.Formula :=
  witnessFormula (eval symbolicFrame e) (witness e)

def nodeCertificate {k : Kind} (e : Construction k) : CubicCheckerCore.Proof :=
  witnessCertificate (eval symbolicFrame e) (witness e)

/-- Every occurrence is covered recursively, including all atom leaves. -/
def AllNodes (P : {k : Kind} → Construction k → Prop) : {k : Kind} → Construction k → Prop
  | _, .atom a => P (.atom a)
  | _, .join p q => AllNodes P p ∧ AllNodes P q ∧ P (.join p q)
  | _, .meet p q => AllNodes P p ∧ AllNodes P q ∧ P (.meet p q)

def formula : {k : Kind} → Construction k → CubicCheckerCore.Formula
  | _, .atom a => nodeFormula (.atom a)
  | _, .join p q => .conj (formula p) (.conj (formula q) (nodeFormula (.join p q)))
  | _, .meet p q => .conj (formula p) (.conj (formula q) (nodeFormula (.meet p q)))

def certificate : {k : Kind} → Construction k → CubicCheckerCore.Proof
  | _, .atom a => nodeCertificate (.atom a)
  | _, .join p q => .conj (certificate p) (.conj (certificate q) (nodeCertificate (.join p q)))
  | _, .meet p q => .conj (certificate p) (.conj (certificate q) (nodeCertificate (.meet p q)))

theorem formula_meaning {k : Kind} (e : Construction k) :
    CubicCheckerCore.Holds (formula e) ↔
      AllNodes (fun e => CubicCheckerCore.Holds (nodeFormula e)) e := by
  induction e with
  | atom a => exact Iff.rfl
  | join p q hp hq =>
    exact ⟨fun h => ⟨hp.mp h.1, hq.mp h.2.1, h.2.2⟩,
      fun h => ⟨hp.mpr h.1, hq.mpr h.2.1, h.2.2⟩⟩
  | meet p q hp hq =>
    exact ⟨fun h => ⟨hp.mp h.1, hq.mp h.2.1, h.2.2⟩,
      fun h => ⟨hp.mpr h.1, hq.mpr h.2.1, h.2.2⟩⟩

theorem allNodes_mono {P Q : {k : Kind} → Construction k → Prop}
    (hPQ : ∀ {k : Kind} (e : Construction k), P e → Q e) {k : Kind}
    (e : Construction k) (h : AllNodes P e) : AllNodes Q e := by
  induction e with
  | atom a => exact hPQ (.atom a) h
  | join p q hp hq => exact ⟨hp h.1, hq h.2.1, hPQ (.join p q) h.2.2⟩
  | meet p q hp hq => exact ⟨hp h.1, hq h.2.1, hPQ (.meet p q) h.2.2⟩

/-- Soundness accepts an arbitrary coefficient proof, not only the generated
certificate. The result explicitly covers every recursive construction node. -/
theorem check_sound {k : Kind} (e : Construction k) (proof : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check proof (formula e) = true) :
    AllNodes (fun e => CubicCheckerCore.Holds (nodeFormula e)) e :=
  (formula_meaning e).mp (CubicCheckerCore.check_sound proof (formula e) h)

theorem all_nodes_of_accepted {k : Kind} (e : Construction k)
    (proof : CubicCheckerCore.Proof) (h : CubicCheckerCore.check proof (formula e) = true) :
    AllNodes (fun e => CubicCheckerCore.Holds (nodeFormula e)) e :=
  check_sound e proof h

theorem node_of_formula {α : Type u} (J : PolynomialSemanticsCore.Interpretation α)
    (x y : α) {k : Kind} (e : Construction k)
    (h : CubicCheckerCore.Holds (nodeFormula e)) :
    Balanced J x y (coordinate (witness e) (eval symbolicFrame e)) (unitPolynomial (witness e)) :=
  coordinate_of_truth J x y _ _ h

theorem all_balanced_of_formula {α : Type u} (J : PolynomialSemanticsCore.Interpretation α)
    (x y : α) {k : Kind} (e : Construction k) (h : CubicCheckerCore.Holds (formula e)) :
    AllNodes (fun e => Balanced J x y (coordinate (witness e) (eval symbolicFrame e))
      (unitPolynomial (witness e))) e :=
  allNodes_mono (fun e hn => node_of_formula J x y e hn) e ((formula_meaning e).mp h)

def additionFormula := formula addConstruction
def additionCertificate := certificate addConstruction
def negationFormula := formula negConstruction
def negationCertificate := certificate negConstruction
def subtractionFormula := formula subConstruction
def subtractionCertificate := certificate subConstruction
def multiplicationFormula := formula mulConstruction
def multiplicationCertificate := certificate mulConstruction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem addition_accepted :
    CubicCheckerCore.check additionCertificate additionFormula = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem negation_accepted :
    CubicCheckerCore.check negationCertificate negationFormula = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subtraction_accepted :
    CubicCheckerCore.check subtractionCertificate subtractionFormula = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem multiplication_accepted :
    CubicCheckerCore.check multiplicationCertificate multiplicationFormula = true := by decide

/-- A zero cross product cannot pass even though its leaves have unit witnesses. -/
theorem degenerate_join_rejected :
    CubicCheckerCore.check (certificate (.join O O)) (formula (.join O O)) = false := by decide

end Concise.ConstructionValidityCore
