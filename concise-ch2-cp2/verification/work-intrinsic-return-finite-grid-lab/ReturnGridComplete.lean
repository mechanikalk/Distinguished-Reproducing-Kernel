import ReturnGridParallel
import ReturnGridSound
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.FiniteGrid
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]


/-- A real cubic root gives a finite configuration entirely in the given
plane. In homogeneous coordinates the points with abscissa and ordinate
(1,r), (r,r²), (r²,2) lie on the same line through the origin. -/
theorem complete (r : F) (adj : r† = r) (cube : r*r*r = 𝟙+𝟙) :
    test (ClaudeModel.Q (F:=F)) := by
  have n0 := nn0 (F:=F)
  have n1 := (pos1 (F:=F)).1
  have n2 := (pos2 (F:=F)).1
  obtain ⟨nr,ns⟩ := admits_norm adj cube
  have x : bias (𝟙 : F) 𝟘 𝟘 ≠ 𝟘 := by
    rw [bias,neg_zero,add0,add0,add0]
    exact Fld.one_ne_zero
  have y : bias (𝟘 : F) 𝟙 𝟘 ≠ 𝟘 := by
    rw [bias,neg_zero,add0,zero_add]
    exact pos2.2
  have z : bias (𝟘 : F) 𝟘 𝟙 ≠ 𝟘 := by
    rw [bias,zero_add,zero_add,zero_add]
    exact neg_one_ne_zero
  have d : bias (-𝟙 : F) 𝟙 𝟘 ≠ 𝟘 := by
    rw [bias,neg_add,zero_add,neg_zero,add0]
    exact Fld.one_ne_zero
  have g : bias (-𝟙 : F) 𝟙 (-𝟙) ≠ 𝟘 := by
    rw [bias,neg_add,zero_add,neg_neg]
    exact pos2.2
  have m : bias (-r) 𝟙 𝟘 ≠ 𝟘 := by
    rw [bias,neg_zero,add0,addA,addC]
    exact avoid (not_two cube)
  have n {u v : F} (nu : NN u) (nv : NN v) :
      ¬ Q (point u v 𝟙) (line 𝟘 𝟘 𝟙) := misses (fin nu nv) z (by fring)
  refine ⟨point 𝟙 𝟘 𝟘,point 𝟘 𝟙 𝟘,point 𝟘 𝟘 𝟙,point 𝟙 𝟙 𝟙,
    point 𝟘 𝟙 𝟙,point 𝟙 (𝟙+𝟙) 𝟙,point 𝟙 𝟙 𝟘,point 𝟙 r 𝟙,
    point r r 𝟙,point r (r*r) 𝟙,point (r*r) (r*r) 𝟙,point (r*r) (𝟙+𝟙) 𝟙,
    line 𝟙 𝟘 𝟘,line 𝟘 𝟙 𝟘,line 𝟘 𝟘 𝟙,line (-𝟙) 𝟙 𝟘,line (-𝟙) 𝟙 (-𝟙),line (-r) 𝟙 𝟘,
    ⟨misses left_depth x (by fring),(projection left_depth y).mpr (by fring),
      (projection left_depth z).mpr (by fring)⟩,
    ⟨(projection right_depth x).mpr (by fring),misses right_depth y (by fring),
      (projection right_depth z).mpr (by fring)⟩,
    ⟨(projection (fin n0 n0) x).mpr (by fring),(projection (fin n0 n0) y).mpr (by fring),n n0 n0⟩,
    ⟨n n1 n1,n n0 n1,n n1 n2,n n1 nr,n nr nr,n nr ns,n ns ns,n ns n2⟩,
    ⟨misses (fin n1 n1) y (by fring),(projection (fin n0 n1) x).mpr (by fring),
      misses diag_depth x (by fring),(projection diag_depth z).mpr (by fring)⟩,
    ⟨misses right_depth d (by fring),(projection (fin n0 n0) d).mpr (by fring),
      (projection (fin n1 n1) d).mpr (by fring),(projection (fin nr nr) d).mpr (by fring),
      (projection (fin ns ns) d).mpr (by fring),(projection diag_depth d).mpr (by fring)⟩,
    ⟨misses right_depth g (by fring),(projection diag_depth g).mpr (by fring),
      (projection (fin n0 n1) g).mpr (by fring),(projection (fin n1 n2) g).mpr (by fring)⟩,
    ⟨misses right_depth m (by fring),(projection (fin n0 n0) m).mpr (by fring),
      (projection (fin n1 nr) m).mpr (by fring),(projection (fin nr ns) m).mpr (by fring),
      (projection (fin ns n2) m).mpr ?_⟩,
    parallel_vertical n1 n1 n2 nr,parallel_horizontal n1 n0 n1,
    parallel_horizontal n1 nr nr,parallel_vertical nr nr ns ns,
    parallel_horizontal nr ns ns,parallel_vertical ns ns n2 n2,parallel_horizontal ns n1 n2⟩
  rw [← cube]
  fring

#print axioms complete
end Concise.FiniteGrid
