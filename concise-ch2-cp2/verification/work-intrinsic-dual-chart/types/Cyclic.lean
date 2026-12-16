namespace Concise.Front.Lifted

universe u_1
attribute [-instance] Rat.instDenselyNormedField Rat.instNormedField
attribute [local instance 3000] CommRing.toRing Rat.commRing

theorem cOne : (1:Complex) = Complex.mk (rep 1) (rep 0) :=
  components Real.ofCauchy_one.symm zero

theorem cZero : (0:Complex) = Complex.mk (rep 0) (rep 0) :=
  components zero zero

theorem timesOne (x : Complex) : x*1 = x := by
  obtain ⟨a,b,rfl⟩ := pair x
  rw [cOne,product]
  apply components
  · apply eq
    intro i
    change a i * 1 + -(b i * 0) = a i
    rw [mul_one,mul_zero,neg_zero,add_zero]
  · apply eq
    intro i
    change a i * 0 + b i * 1 = b i
    rw [mul_zero,mul_one,zero_add]

theorem timesZero (x : Complex) : x*0 = 0 := by
  obtain ⟨a,b,rfl⟩ := pair x
  rw [cZero,product]
  apply components
  · apply eq
    intro i
    change a i * 0 + -(b i * 0) = 0
    rw [mul_zero,mul_zero,neg_zero,add_zero]
  · apply eq
    intro i
    change a i * 0 + b i * 0 = 0
    rw [mul_zero,mul_zero,add_zero]

theorem noInverseZero (x : Complex) (no : ¬ ∃ t : Complex, x*t=1) : x=0 := by
  obtain ⟨a,b,rfl⟩ := pair x
  have raw : ¬rawInverse a b := by
    rintro ⟨c,d,h,k⟩
    apply no
    refine ⟨Complex.mk (rep c) (rep d),?_⟩
    rw [product,cOne]
    exact components (congrArg Real.ofCauchy (Quot.sound h))
                     (congrArg Real.ofCauchy (Quot.sound k))
  obtain ⟨h,k⟩ := (noRawInverse a b).mp raw
  rw [cZero]
  exact components (congrArg Real.ofCauchy (Quot.sound h))
                   (congrArg Real.ofCauchy (Quot.sound k))

theorem productNe {x y : Complex} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro h
  apply hx
  apply noInverseZero
  rintro ⟨t,e⟩
  apply hy
  rw [← timesOne y,← e,← assoc,comm y x,h,comm,timesZero]

theorem phase : oldType% Concise.DiagonalPackets.phaseDomain_iff_entries := by
  intro ι G i j k
  change G i j * G j k * G k i ≠ 0 ↔ _
  constructor
  · intro h
    refine ⟨fun e => h ?_,fun e => h ?_,fun e => h ?_⟩
    · rw [e,comm 0,timesZero,comm,timesZero]
    · rw [e,timesZero,comm,timesZero]
    · rw [e,timesZero]
  · exact fun h => productNe (productNe h.1 h.2.1) h.2.2

end Concise.Front.Lifted
