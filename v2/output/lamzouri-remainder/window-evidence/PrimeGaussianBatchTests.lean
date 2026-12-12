import PrimeGaussianDecision

open CompactDualSpectrum

def main : IO Unit := do
  let primeInput := 2147483659
  let compositeInput := 10002200057
  unless periodTest primeInput 323 0 do
    throw (IO.userError "Prime failed the zero shift")
  IO.println "Prime zero shift passed at degree 323"
  let some d := gaussianChoice compositeInput | throw (IO.userError "No eligible conductor")
  unless aksPowerFree compositeInput && aksTrial compositeInput d && d < compositeInput.sqrt do
    throw (IO.userError "The composite should reach a Gaussian batch")
  unless !gaussianCore compositeInput do
    throw (IO.userError "Composite accepted")
  IO.println s!"The Gaussian core rejected 100003 times 100019 after trial division at degree {d}"
