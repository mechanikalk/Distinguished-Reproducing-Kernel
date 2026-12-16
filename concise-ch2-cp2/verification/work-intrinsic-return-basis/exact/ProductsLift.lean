namespace Concise.Front.Lifted

attribute [-instance] Rat.instDenselyNormedField Rat.instNormedField
attribute [local instance 3000] CommRing.toRing Rat.commRing

theorem times (a b : Sequences) : rep a * rep b = rep (a*b) :=
  (Real.ofCauchy_mul _ _).symm

theorem pair (x : Complex) : ∃ a b : Sequences, x = Complex.mk (rep a) (rep b) := by
  cases x with
  | mk r i =>
    obtain ⟨a,rfl⟩ := every r
    obtain ⟨b,rfl⟩ := every i
    exact ⟨a,b,rfl⟩

theorem product (a b c d : Sequences) :
    Complex.mk (rep a) (rep b) * Complex.mk (rep c) (rep d) =
    Complex.mk (rep (a*c + -(b*d))) (rep (a*d + b*c)) := by
  apply components
  · change rep a * rep c + -(rep b * rep d) = _
    rw [times,times,neg,plus]
  · change rep a * rep d + rep b * rep c = _
    rw [times,times,plus]

theorem sumPair (a b c d : Sequences) :
    Complex.mk (rep a) (rep b) + Complex.mk (rep c) (rep d) =
    Complex.mk (rep (a+c)) (rep (b+d)) :=
  components (plus _ _) (plus _ _)

theorem cycle (a b c d : Rat) : a + b + (c + d) = a + c + (d + b) := by
  rw [add_assoc a,add_comm b (c+d),add_assoc c,add_assoc a]

theorem transpose (a b c d : Rat) : a + b + (c + d) = a + c + (b + d) := by
  rw [cycle,add_comm d b]

theorem solveNeg (a b : Rat) (h : b + a = 0) : -a = b := by
  calc
    -a = 0 + -a := (zero_add _).symm
    _ = (b+a) + -a := congrArg (fun z : Rat => z + -a) h.symm
    _ = b := by rw [add_assoc,add_comm a,neg_add_cancel,add_zero]

theorem negPlus (a b : Rat) : -(a+b) = -a + -b := by
  apply solveNeg
  rw [transpose,neg_add_cancel,neg_add_cancel,add_zero]

theorem negTimes (a b : Rat) : -a * b = -(a * b) := by
  symm
  apply solveNeg
  rw [← add_mul,neg_add_cancel,zero_mul]

theorem timesNeg (a b : Rat) : a * -b = -(a * b) := by
  rw [mul_comm,negTimes,mul_comm b]

theorem assocRe (a b c d e f : Rat) :
    (a*c + -(b*d))*e + -((a*d+b*c)*f) = a*(c*e+-(d*f)) + -(b*(c*f+d*e)) := by
  rw [add_mul,add_mul,mul_add,mul_add,negTimes,timesNeg,negPlus,negPlus,
      mul_assoc,mul_assoc,mul_assoc,mul_assoc]
  exact cycle _ _ _ _

theorem assocIm (a b c d e f : Rat) :
    (a*c + -(b*d))*f + (a*d+b*c)*e = a*(c*f+d*e) + b*(c*e+-(d*f)) := by
  rw [add_mul,add_mul,mul_add,mul_add,negTimes,timesNeg,
      mul_assoc,mul_assoc,mul_assoc,mul_assoc]
  exact cycle _ _ _ _

theorem assoc (x y z : Complex) : x*y*z=x*(y*z) := by
  obtain ⟨a,b,rfl⟩ := pair x
  obtain ⟨c,d,rfl⟩ := pair y
  obtain ⟨e,f,rfl⟩ := pair z
  rw [product,product,product,product]
  exact components (eq (fun n => assocRe (a n) (b n) (c n) (d n) (e n) (f n)))
                   (eq (fun n => assocIm (a n) (b n) (c n) (d n) (e n) (f n)))

theorem comm (x y : Complex) : x*y=y*x := by
  obtain ⟨a,b,rfl⟩ := pair x
  obtain ⟨c,d,rfl⟩ := pair y
  rw [product,product]
  apply components
  · apply eq
    intro n
    change a n * c n + -(b n * d n) = c n * a n + -(d n * b n)
    rw [mul_comm (a n),mul_comm (b n)]
  · apply eq
    intro n
    change a n * d n + b n * c n = c n * b n + d n * a n
    rw [mul_comm (a n),mul_comm (b n),add_comm]

theorem distribute : oldType% Concise.KernelFromCore.complexInterpretation._proof_8 := by
  intro x y z
  obtain ⟨a,b,rfl⟩ := pair x
  obtain ⟨c,d,rfl⟩ := pair y
  obtain ⟨e,f,rfl⟩ := pair z
  rw [sumPair,product,product,product,sumPair]
  apply components
  · apply eq
    intro n
    change a n * (c n + e n) + -(b n * (d n + f n)) =
      a n * c n + -(b n * d n) + (a n * e n + -(b n * f n))
    rw [mul_add,mul_add,negPlus,transpose]
  · apply eq
    intro n
    change a n * (d n + f n) + b n * (c n + e n) =
      a n * d n + b n * c n + (a n * f n + b n * e n)
    rw [mul_add,mul_add,transpose]

theorem swap (a b c d : Complex) : a*b*(c*d) = a*c*(b*d) := by
  rw [assoc,← assoc b c,comm b c,assoc c b,← assoc]

theorem factor : oldType% Concise.ProjectorCertificateSemantics.factor_of_formula := by
  intro _ a b c d
  rw [comm a b,swap]

theorem numerator : oldType% Concise.ProductSolution.numerator_factorization :=
  fun a b c d x y _ => swap _ _ _ _

theorem denominator : oldType% Concise.ProductSolution.denominator_factorization := by
  intro a b c d u v _
  rw [swap (a*d) u, swap a d,comm d c,swap a b]

theorem extType : typeExt := fun h => funext h

theorem parameters : oldType% Concise.NativeFiniteSumSemantics.allParameters_self :=
  parameterBoundary.mpr (assignmentConsequence extType)

theorem frameParameters : oldType% Concise.NativeFrameKernelMeaning.allParameters_self :=
  frameBoundary.mpr (assignmentConsequence extType)

theorem returnParameters : oldType% Concise.NativeKernelReturnProblemMeaning.allParameters_self :=
  returnBoundary.mpr (assignmentConsequence extType)

theorem tail : oldType% Concise.TrianglePhase.affineTail_lift :=
  tailConsequence extType

end Concise.Front.Lifted
