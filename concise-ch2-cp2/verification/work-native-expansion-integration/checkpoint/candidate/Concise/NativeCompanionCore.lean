import Concise.NativeUniquePairCore

/-! The defining companion equations as a literal generic unique-pair problem.
All parameters, the unit-direction premise, the existential output pair and
uniqueness are part of the checked problem. No companion theorem is an input. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeCompanionCore
open NativeGeometryCore NativeUniquePairCore

def a : Term := .var 0
def b : Term := .var 1
def delta : Term := .var 2
def m0 : Term := .var 3
def m1 : Term := .var 4
def sub (x y : Term) : Term := .add x (.neg y)

def norm : Term := .add (.mul (.conj a) a) (.mul (.conj b) b)
def orthogonal : Term := .add (.mul (.conj a) m0) (.mul (.conj b) m1)
def determinant : Term := sub (.mul a m1) (.mul m0 b)
def first : Term := .neg (.mul delta (.conj b))
def second : Term := .mul delta (.conj a)

def problem : Problem where
  parameters := [0, 1, 2]
  leftIndex := 3
  rightIndex := 4
  guards := []
  premises := [(norm, .one)]
  equations := [(orthogonal, .zero), (determinant, delta)]

/-- Coefficients multiply, in order, the unit premise, orthogonality equation
and determinant equation. Existence uses only the original unit premise. -/
def certificate : Certificate where
  leftWitness := first
  rightWitness := second
  existence := [[.zero], [delta]]
  uniqueLeft := [.neg m0, a, .neg (.conj b)]
  uniqueRight := [.neg m1, b, .conj a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem accepted : check certificate problem = true := by decide

def wrongSign : Certificate := { certificate with leftWitness := .mul delta (.conj b) }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wrongSign_rejected : check wrongSign problem = false := by decide

def wrongMultiplier : Certificate :=
  { certificate with uniqueLeft := [.neg m0, a, .conj b] }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wrongMultiplier_rejected : check wrongMultiplier problem = false := by decide

/-- Removing the unit premise while adjusting all coefficient-list lengths
still fails: this is not merely a malformed-list test. -/
def noUnitProblem : Problem := { problem with premises := [] }
def noUnitCertificate : Certificate :=
  { certificate with existence := [[], []]
                     uniqueLeft := [a, .neg (.conj b)]
                     uniqueRight := [b, .conj a] }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem missingUnit_rejected : check noUnitCertificate noUnitProblem = false := by decide

def capturedProblem : Problem := { problem with premises := [(m0, .one)] }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem capturedPremise_rejected : check certificate capturedProblem = false := by decide

def aliasedIndices : Problem := { problem with rightIndex := 3 }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem aliasedIndices_rejected : check certificate aliasedIndices = false := by decide

end Concise.NativeCompanionCore
