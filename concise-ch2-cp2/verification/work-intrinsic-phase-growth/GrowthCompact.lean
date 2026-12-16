import GrowthTransfer

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms ClaudeModel.RingFast
variable {F : Type} [Fld F] {a b : F} {v : Pt F}

/-- A finite compact rotation in the plane of the first coordinate
    and v. No choice of a unit vector in the direction of v is needed. -/
def fullCompact (a b : F) (v : Pt F) (x : P3 F) : P3 F :=
  let k := x.1 + -(b*h x.2 v)
  (a*x.1 + -(h x.2 v), x.2.1 + k*v.1, x.2.2 + k*v.2)

theorem compact_first (a b : F) (v : Pt F) :
    fullCompact a b v (𝟙,po) = (a,v) := by
  apply Prod.ext
  · dsimp only [fullCompact,po,h]
    xring
  apply Prod.ext <;> dsimp only [fullCompact,po,h] <;> xring

theorem compact_adjoint (fa : a† = a) (fb : b† = b) (v : Pt F) (x y : P3 F) :
    hh (fullCompact a b v x) y = hh x (fullCompact a b (sm (-𝟙) v) y) := by
  refine Eq.trans (b := hh x (fullCompact a† b† (sm (-𝟙) v) y)) ?_ ?_
  · dsimp only [hh,fullCompact,h,sm]
    xring
  rw [fa,fb]

theorem compact_reverse_direction (v : Pt F) : sm (-𝟙) (sm (-𝟙) v) = v := by
  apply Prod.ext <;> dsimp only [sm] <;> xring

theorem compact_skew_part (fa : a† = a) (fb : b† = b) (v : Pt F) (x y : P3 F) :
    hh (fullCompact a b v x) y + -(hh x (fullCompact a b v y)) =
      two * hh (compact v x) y := by
  have back := compact_adjoint fa fb (sm (-𝟙) v) x y
  rw [compact_reverse_direction] at back
  rw [←back]
  dsimp only [hh,fullCompact,h,sm,compact,off]
  xring [two]

/-- The opposite spatial direction undoes the rotation. This uses the
    norm equation and the reciprocal equation even before requiring
    either coefficient to be self-conjugate. -/
theorem compact_inverse (sq : a*a + h v v = 𝟙) (inv : (𝟙+a)*b = 𝟙) (x : P3 F) :
    fullCompact a b (sm (-𝟙) v) (fullCompact a b v x) = x := by
  have bn : b*h v v = 𝟙 + -a := by
    calc
      _ = b * (a*a + h v v + -(a*a)) := by xring
      _ = ((𝟙+a)*b)*(𝟙 + -a) := by rw [sq]; xring
      _ = _ := by rw [inv,one_mul]
  let y := fullCompact a b v x
  have dot : h y.2 v = a*h x.2 v + x.1*h v v := by
    calc
      _ = h x.2 v + x.1*h v v + -(h x.2 v * (b*h v v)) := by
        dsimp only [y,fullCompact,h]
        xring
      _ = _ := by rw [bn]; xring
  have neg : h y.2 (sm (-𝟙) v) = -(a*h x.2 v + x.1*h v v) := by
    rw [h_sm_right,cjN,cj1,neg_mul,one_mul,dot]
  have fst : y.1 = a*x.1 + -(h x.2 v) := rfl
  have shift : y.1 + -(b*h y.2 (sm (-𝟙) v)) = x.1 + -(b*h x.2 v) := by
    rw [fst,neg]
    calc
      _ = (a+b*h v v)*x.1 + (((𝟙+a)*b + -𝟙) + -b)*h x.2 v := by xring
      _ = _ := by rw [bn,inv]; xring
  change fullCompact a b (sm (-𝟙) v) y = x
  dsimp only [fullCompact]
  rw [shift,neg,fst]
  apply Prod.ext
  · calc
      _ = (a*a + h v v)*x.1 := by dsimp only; xring
      _ = _ := by rw [sq,one_mul]
  apply Prod.ext <;> dsimp only [y,fullCompact,sm] <;> xring

theorem compact_right_inverse (sq : a*a + h v v = 𝟙) (inv : (𝟙+a)*b = 𝟙) (x : P3 F) :
    fullCompact a b v (fullCompact a b (sm (-𝟙) v) x) = x := by
  have eq : h (sm (-𝟙) v) (sm (-𝟙) v) = h v v := by
    rw [h_sm_left,h_sm_right,cjN,cj1]
    xring
  have back := compact_inverse (a := a) (v := sm (-𝟙) v) (by rw [eq,sq]) inv x
  rw [compact_reverse_direction] at back
  exact back

theorem compact_orthogonal (fa : a† = a) (fb : b† = b)
    (sq : a*a + h v v = 𝟙) (inv : (𝟙+a)*b = 𝟙) (x y : P3 F) :
    hh (fullCompact a b v x) (fullCompact a b v y) = hh x y := by
  rw [compact_adjoint fa fb,compact_inverse sq inv]

#print axioms fullCompact
#print axioms compact_first
#print axioms compact_adjoint
#print axioms compact_reverse_direction
#print axioms compact_skew_part
#print axioms compact_inverse
#print axioms compact_right_inverse
#print axioms compact_orthogonal
end Concise.FieldModel.PhaseGrowth
