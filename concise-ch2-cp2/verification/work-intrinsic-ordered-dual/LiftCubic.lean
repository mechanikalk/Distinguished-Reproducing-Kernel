import AngularOrder

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F : Type} [Fld F] {L : (P3 F → F) → F}

/-- Homogenized cubic interpolation at -1, 0, 1 and 2.
    No division by the homogeneous coordinate t occurs, including at t = 0. -/
theorem lift_cubic_identity (t a b : F) :
    six * cu (t*a + b) =
      ((𝟙+t)*(𝟙 + -t)) * cu (a + two*b) +
      ((-three*(𝟙+t)*(𝟙 + -(two*t))) * cu (a + b) +
      ((three*(𝟙+t)*(𝟙 + -t)*(𝟙 + -(two*t))) * cu a +
      (-((𝟙 + -t)*(𝟙 + -(two*t)))) * cu (a + -b))) := by
  xring [cu,six,two,three]

/-- Every homogeneous row is spanned by four affine rows. The same
    four chart points work against every second argument. -/
theorem lift_rows (x : P3 F) :
    ∃ (i j k l : Pt F) (a b c d : F), ∀ z, six * kk x z =
      a * kk (up i) z + (b * kk (up j) z + (c * kk (up k) z + d * kk (up l) z)) := by
  let t := x.1
  refine ⟨(two*x.2.1,two*x.2.2),x.2,(𝟘,𝟘),(-x.2.1,-x.2.2),
    (𝟙+t)*(𝟙 + -t),-three*(𝟙+t)*(𝟙 + -(two*t)),
    three*(𝟙+t)*(𝟙 + -t)*(𝟙 + -(two*t)),-((𝟙 + -t)*(𝟙 + -(two*t))),?_⟩
  intro z
  let s := x.2.1*z.2.1† + x.2.2*z.2.2†
  have p : hh x z = t*z.1† + s := by unfold t s; xring [hh]
  have q : hh (up (two*x.2.1,two*x.2.2)) z = z.1† + two*s := by unfold s; xring [hh,up]
  have r : hh (up x.2) z = z.1† + s := by unfold s; xring [hh,up]
  have m : hh (up (𝟘,𝟘)) z = z.1† := by xring [hh,up]
  have n : hh (up (-x.2.1,-x.2.2)) z = z.1† + -s := by unfold s; xring [hh,up]
  unfold kk
  rw [p,q,r,m,n]
  exact lift_cubic_identity t z.1† s

/-- Conjugation supplies the column expansion for the same kernel. -/
theorem lift_columns (x : P3 F) :
    ∃ (i j k l : Pt F) (a b c d : F), ∀ z, six * kk z x =
      a * kk z (up i) + (b * kk z (up j) + (c * kk z (up k) + d * kk z (up l))) := by
  obtain ⟨i,j,k,l,a,b,c,d,e⟩ := lift_rows x
  refine ⟨i,j,k,l,a†,b†,c†,d†,?_⟩
  intro z
  have flip (v w : P3 F) : (kk v w)† = kk w v := by
    unfold kk cu
    rw [cjM,cjM,Design.flip_hh]
  have sixstar : (six : F)† = six := by xring [six,two,three]
  have t := congrArg Fld.conj (e z)
  rw [cjM,cjA,cjA,cjA,cjM,cjM,cjM,cjM,sixstar,flip,flip,flip,flip,flip] at t
  exact t

/-- Propagate the reproduction equation along one slot. -/
theorem lift_slot (lin : Linear L) (K : P3 F → P3 F → F) (x y : P3 F) (w : P3 F → F)
    (span : ∃ (i j k l : Pt F) (a b c d : F), ∀ z, six * K x z =
      a * K (up i) z + (b * K (up j) z + (c * K (up k) z + d * K (up l) z)))
    (rep : ∀ i, L (fun z => K (up i) z * w z) = K (up i) y) :
    L (fun z => K x z * w z) = K x y := by
  obtain ⟨i,j,k,l,a,b,c,d,e⟩ := span
  apply mul_cancel six_ne
  refine (lin.smul six (fun z => K x z * w z)).symm.trans ?_
  refine (lin.ext _ _ ?_).trans ((lin4 lin a b c d
    (fun z => K (up i) z * w z) (fun z => K (up j) z * w z)
    (fun z => K (up k) z * w z) (fun z => K (up l) z * w z)).trans ?_)
  · intro z
    rw [←mulA,e]
    xring
  rw [rep,rep,rep,rep,e]

/-- Chart reproduction and homogeneous reproduction coincide for every
    linear functional on the homogeneous points. -/
theorem lift_chart_iff (lin : Linear L) :
    ChartReproduces L ↔ Reproduces L := by
  refine ⟨?_,Reproduces.chart⟩
  intro chart x y
  apply lift_slot lin kk x y (fun z => kk z y) (lift_rows x)
  intro i
  refine (lin.ext _ (fun z => kk z y * kk (up i) z) (fun z => mulC _ _)).trans ?_
  apply lift_slot lin (fun w z => kk z w) y (up i) (fun z => kk (up i) z) (lift_columns y)
  intro j
  exact (lin.ext _ _ (fun z => mulC _ _)).trans (chart i j)

/-- The given affine average itself works at arbitrary homogeneous
    endpoints, including points on the line at infinity. -/
theorem homogeneous {A : (Pt F → F) → F} (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) (x y : P3 F) :
    A (fun v => kk x (up v) * kk (up v) y) = kk x y :=
  (lift_chart_iff (Design.on_projective pos).linear).mp ((Design.chart_iff pos).mp law) x y

#print axioms lift_cubic_identity
#print axioms lift_rows
#print axioms lift_columns
#print axioms lift_slot
#print axioms lift_chart_iff
#print axioms homogeneous
end Concise.FieldModel.AngularRead
