import ReturnGridProjection
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.FiniteGrid
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]


theorem left_depth : depth (𝟙 : F) 𝟘 𝟘 ≠ 𝟘 := by
  rw [depth,add0,add0]
  exact Fld.one_ne_zero
theorem right_depth : depth (𝟘 : F) 𝟙 𝟘 ≠ 𝟘 := by
  rw [depth,add0,zero_add]
  exact Fld.one_ne_zero
theorem diag_depth : depth (𝟙 : F) 𝟙 𝟘 ≠ 𝟘 := by
  rw [depth,add0]
  exact pos2.2

theorem misses {x y z a b c : F}
    (p : depth x y z ≠ 𝟘) (l : bias a b c ≠ 𝟘) (w : a*x+b*y+c*z=𝟙) :
    ¬ Q (point x y z) (line a b c) :=
  fun h => Fld.one_ne_zero (w.symm.trans ((projection p l).mp h))

theorem parallel_vertical {x a b c : F} (nx : NN x)
    (na : NN a) (nb : NN b) (nc : NN c) :
    parallel Q (point 𝟘 𝟙 𝟘) (point 𝟙 𝟘 𝟘)
      (point x a 𝟙) (point x b 𝟙) (point x c 𝟙) := by
  have l : bias 𝟙 𝟘 (-x) ≠ 𝟘 := by
    rw [bias,neg_neg,add0,add0]
    exact (pos_add pos1 nx).2
  have f {v : F} (nv : NN v) : Q (point x v 𝟙) (line 𝟙 𝟘 (-x)) :=
    (projection (fin nx nv) l).mpr (by fring)
  exact ⟨_,(projection right_depth l).mpr (by fring),misses left_depth l (by fring),
    f na,f nb,f nc⟩

theorem parallel_horizontal {a b y : F} (na : NN a) (nb : NN b) (ny : NN y) :
    parallel Q (point 𝟙 𝟘 𝟘) (point 𝟘 𝟙 𝟘)
      (point a y 𝟙) (point b y 𝟙) (point b y 𝟙) := by
  have l : bias 𝟘 𝟙 (-y) ≠ 𝟘 := by
    rw [bias,neg_neg,zero_add]
    exact (pos_add pos2 ny).2
  have f {v : F} (nv : NN v) : Q (point v y 𝟙) (line 𝟘 𝟙 (-y)) :=
    (projection (fin nv ny) l).mpr (by fring)
  exact ⟨_,(projection left_depth l).mpr (by fring),misses right_depth l (by fring),
    f na,f nb,f nb⟩

#print axioms left_depth
#print axioms right_depth
#print axioms diag_depth
#print axioms misses
#print axioms parallel_vertical
#print axioms parallel_horizontal
end Concise.FiniteGrid
