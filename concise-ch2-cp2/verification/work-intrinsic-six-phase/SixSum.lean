import CycleModel

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F] {z r s : F}

def avg (z r s : F) (f : F → F) : F :=
  r*r† * (f 𝟙 + f (-𝟙)) + s*s† * ((f z + f (-z)) + (f z† + f (-z†)))

#print axioms avg
end Concise.ClaudeModel.SixPhase
