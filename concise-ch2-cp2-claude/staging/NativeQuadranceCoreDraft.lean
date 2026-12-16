import Concise.NativeGeometryCore

/-! The full guarded projection-norm identity as geometric scalar syntax.
All six coordinates are universally bound. Both pairing signs are computed;
the discarded vector is literally x minus its retained projection. -/
set_option genInjectivity false
namespace Concise.NativeQuadranceCore
open NativeGeometryCore

abbrev Vec := Term × Term × Term

def sub (a b : Term) : Term := .add a (.neg b)
def divide (a b : Term) : Term := .mul a (.inv b)

def pairing (compact : Bool) (a b : Vec) : Term :=
  .add (.mul a.1 (.conj b.1))
    (let tail := .add (.mul a.2.1 (.conj b.2.1)) (.mul a.2.2 (.conj b.2.2))
     if compact then tail else .neg tail)

def x : Vec := (.var 0, .var 1, .var 2)
def p : Vec := (.var 3, .var 4, .var 5)
def hxx (compact : Bool) : Term := pairing compact x x
def hxp (compact : Bool) : Term := pairing compact x p
def hpp (compact : Bool) : Term := pairing compact p p
def alpha (compact : Bool) : Term := divide (hxp compact) (hpp compact)

def retained (compact : Bool) : Vec :=
  (sub x.1 (.mul (alpha compact) p.1),
   sub x.2.1 (.mul (alpha compact) p.2.1),
   sub x.2.2 (.mul (alpha compact) p.2.2))

def discarded (compact : Bool) : Vec :=
  (sub x.1 (retained compact).1,
   sub x.2.1 (retained compact).2.1,
   sub x.2.2 (retained compact).2.2)

def quadrance (compact : Bool) : Term :=
  divide (pairing compact (retained compact) (retained compact)) (hxx compact)
def spread (compact : Bool) : Term :=
  divide (pairing compact (discarded compact) (discarded compact)) (hxx compact)

def domain (compact : Bool) : Formula :=
  .conj (.nonzero (hxx compact)) (.nonzero (hpp compact))
def conclusion (compact : Bool) : Formula :=
  .eq (.add (quadrance compact) (spread compact)) .one
def closeSix (body : Formula) : Formula :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 body)))))
def sentence (compact : Bool) : Formula := closeSix (.imp (domain compact) (conclusion compact))
def proof (compact : Bool) : Proof := .normalize (sentence compact)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem compact_accepted : check (proof true) (sentence true) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noncompact_accepted : check (proof false) (sentence false) = true := by decide

theorem accepted (compact : Bool) : check (proof compact) (sentence compact) = true := by
  cases compact
  · exact noncompact_accepted
  · exact compact_accepted

/-- The claimed output is deliberately changed from one to zero. -/
def wrongResult (compact : Bool) : Formula := closeSix (.imp (domain compact)
  (.eq (.add (quadrance compact) (spread compact)) .zero))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wrongResult_rejected (compact : Bool) :
    check (.normalize (wrongResult compact)) (wrongResult compact) = false := by
  cases compact <;> decide

def missingPoleGuard (compact : Bool) : Formula :=
  closeSix (.imp (.nonzero (hxx compact)) (conclusion compact))
def missingVectorGuard (compact : Bool) : Formula :=
  closeSix (.imp (.nonzero (hpp compact)) (conclusion compact))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem missingPoleGuard_rejected (compact : Bool) :
    check (.normalize (missingPoleGuard compact)) (missingPoleGuard compact) = false := by
  cases compact <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem missingVectorGuard_rejected (compact : Bool) :
    check (.normalize (missingVectorGuard compact)) (missingVectorGuard compact) = false := by
  cases compact <;> decide

/-- A sign error in the projected vector is checked as a different full formula. -/
def wrongRetained (compact : Bool) : Vec :=
  (.add x.1 (.mul (alpha compact) p.1),
   .add x.2.1 (.mul (alpha compact) p.2.1),
   .add x.2.2 (.mul (alpha compact) p.2.2))
def wrongDiscarded (compact : Bool) : Vec :=
  (sub x.1 (wrongRetained compact).1,
   sub x.2.1 (wrongRetained compact).2.1,
   sub x.2.2 (wrongRetained compact).2.2)
def wrongProjectionSign (compact : Bool) : Formula := closeSix (.imp (domain compact)
  (.eq (.add
    (divide (pairing compact (wrongRetained compact) (wrongRetained compact)) (hxx compact))
    (divide (pairing compact (wrongDiscarded compact) (wrongDiscarded compact)) (hxx compact))) .one))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wrongProjectionSign_rejected (compact : Bool) :
    check (.normalize (wrongProjectionSign compact)) (wrongProjectionSign compact) = false := by
  cases compact <;> decide

end Concise.NativeQuadranceCore
