import Complexify

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
namespace Concise.Hamilton
open Concise.ClaudeModel Concise.ClaudeModel.Fld

/-- Four coordinates over the ground line. -/
structure H (F : Type) where
  a : F
  b : F
  c : F
  d : F

variable {F : Type}

theorem hext {x y : H F} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  cases hc
  cases hd
  rfl

variable [Fld F]

def real (r : F) : H F := ⟨r,𝟘,𝟘,𝟘⟩
def add (x y : H F) : H F := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def neg (x : H F) : H F := ⟨-x.a,-x.b,-x.c,-x.d⟩
def star (x : H F) : H F := ⟨x.a,-x.b,-x.c,-x.d⟩
def mul (x y : H F) : H F :=
  ⟨x.a*y.a + -(x.b*y.b) + -(x.c*y.c) + -(x.d*y.d),
   x.a*y.b + x.b*y.a + x.c*y.d + -(x.d*y.c),
   x.a*y.c + x.c*y.a + x.d*y.b + -(x.b*y.d),
   x.a*y.d + x.d*y.a + x.b*y.c + -(x.c*y.b)⟩
def length2 (x : H F) : F := x.a*x.a + x.b*x.b + (x.c*x.c + x.d*x.d)
def reciprocal (x : H F) : H F := mul (star x) (real (Fld.inv (length2 x)))

theorem split (x y : H F) : x=y ∨ x≠y := by
  rcases Fld.dec x.a y.a with a|a
  · rcases Fld.dec x.b y.b with b|b
    · rcases Fld.dec x.c y.c with c|c
      · rcases Fld.dec x.d y.d with d|d
        · exact .inl (hext a b c d)
        exact .inr (fun h => d (congrArg H.d h))
      exact .inr (fun h => c (congrArg H.c h))
    exact .inr (fun h => b (congrArg H.b h))
  exact .inr (fun h => a (congrArg H.a h))

theorem one_live : real (𝟙 : F) ≠ real 𝟘 :=
  fun h => Fld.one_ne_zero (congrArg H.a h)

#print axioms H
#print axioms hext
#print axioms real
#print axioms add
#print axioms neg
#print axioms star
#print axioms mul
#print axioms length2
#print axioms reciprocal
#print axioms split
#print axioms one_live
end Concise.Hamilton
