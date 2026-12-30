import RHLockMap

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

variable {K : Type} (R : Ops K)
local infix:50 " ≋ " => R.same
local infixl:65 " ⊕ₗ " => R.add
local infixl:65 " ⊖ₗ " => R.sub
local infixl:70 " ⊗ₗ " => R.mul

variable (H : TripleIndex → TripleIndex → K) (G : PairIndex → PairIndex → K)
variable {U U' : TripleIndex → TripleIndex → K} {V V' : PairIndex → PairIndex → K}
variable {x y z : K}

theorem sixth_phase {z : K} (p : phase R z) : phase R (sixth R z) :=
  square_phase R (cube_phase R p)

theorem square_congr (h : x ≋ y) : square R x ≋ square R y := R.mc h h
theorem cube_congr (h : x ≋ y) : cube R x ≋ cube R y := R.mc h (square_congr R h)
theorem sixth_congr (h : x ≋ y) : sixth R x ≋ sixth R y := square_congr R (cube_congr R h)

theorem sixth_mul (x y : K) : sixth R (x ⊗ₗ y) ≋ sixth R x ⊗ₗ sixth R y :=
  R.trans (square_congr R (cube_mul R x y)) (square_mul R _ _)

theorem cancel {a b c : K} (p : phase R a) (h : a ⊗ₗ b ≋ a ⊗ₗ c) : b ≋ c := by
  have inv (t : K) : R.bar a ⊗ₗ (a ⊗ₗ t) ≋ t := R.trans (R.symm (R.ma _ _ _))
    (R.trans (R.mc (R.trans (R.comm _ _) p) (R.refl t)) (R.mu t))
  exact R.trans (R.symm (inv b)) (R.trans (R.mc (R.refl _) h) (inv c))

/-- An arbitrary prescribed phase lifts a locked pair exactly when its
    sixth power is the common determinant. This does not assume roots exist. -/
theorem lift_iff (p : phase R z) :
    (∃ A B, source R H G A B z ∧ equal R (phi R A B z).1 U ∧ equal R (phi R A B z).2 V) ↔
      locked R H G (U,V) ∧ (sixth R z ≋ det3 R U) := by
  constructor
  · rintro ⟨A,B,s,a,b⟩
    obtain ⟨⟨u,v,lock⟩,det,_⟩ := image R H G s
    exact ⟨⟨preserves_equal R _ (fun r c => R.symm (a r c)) u,
      preserves_equal R _ (fun r c => R.symm (b r c)) v,
      R.trans (R.symm (det3_equal R a)) (R.trans lock (det2_equal R b))⟩,
      R.trans (R.symm det) (det3_equal R a)⟩
  rintro ⟨⟨u,v,lock⟩,det⟩
  let A := scale R (R.bar (square R z)) U
  let B := scale R (R.bar (cube R z)) V
  have a : equal R (scale R (square R z) A) U :=
    (unscale R (square_phase R p)).mpr (fun _ _ => R.refl _)
  have b : equal R (scale R (cube R z) B) V :=
    (unscale R (cube_phase R p)).mpr (fun _ _ => R.refl _)
  have first := R.trans (R.symm (image_det3 R A z)) (det3_equal R a)
  have last := R.trans (R.symm (det2_scale R (cube R z) B)) (det2_equal R b)
  have d3 := cancel R (sixth_phase R p)
    (R.trans first (R.trans (R.symm det) (R.symm (um R _))))
  have d2 := cancel R (sixth_phase R p)
    (R.trans last (R.trans (R.symm (R.trans det lock)) (R.symm (um R _))))
  exact ⟨A,B,⟨p,scale_preserves R _ (bar_phase R (square_phase R p)) u,
    scale_preserves R _ (bar_phase R (cube_phase R p)) v,d3,d2⟩,a,b⟩

theorem range_iff :
    (∃ A B z, source R H G A B z ∧ equal R (phi R A B z).1 U ∧ equal R (phi R A B z).2 V) ↔
      locked R H G (U,V) ∧ ∃ z, phase R z ∧ (sixth R z ≋ det3 R U) := by
  constructor
  · rintro ⟨A,B,z,h,a,b⟩
    have q := (lift_iff R H G h.1).mp ⟨A,B,h,a,b⟩
    exact ⟨q.1,z,h.1,q.2⟩
  rintro ⟨h,z,p,hz⟩
  obtain ⟨A,B,q⟩ := (lift_iff R H G p).mpr ⟨h,hz⟩
  exact ⟨A,B,z,q⟩

theorem scale_ratio {ι : Type} {A B : ι → ι → K} {r t u : K}
    (p : phase R r) (rel : r ⊗ₗ t ≋ u) :
    equal R (scale R u A) (scale R r B) ↔ equal R B (scale R t A) := by
  have h (i j : ι) : r ⊗ₗ (t ⊗ₗ A i j) ≋ u ⊗ₗ A i j :=
    R.trans (R.symm (R.ma _ _ _)) (R.mc rel (R.refl _))
  exact ⟨fun same i j => cancel R p (R.symm (R.trans (h i j) (same i j))),
    fun same i j => R.symm (R.trans (R.mc (R.refl _) (same i j)) (h i j))⟩

/-- The entire ambiguity of a lift is the action of a unique norm-one
    sixth root. In particular this is a statement about every common image. -/
theorem same_image (a : source R H G U V x) (b : source R H G U' V' y) :
    (equal R (phi R U V x).1 (phi R U' V' y).1 ∧ equal R (phi R U V x).2 (phi R U' V' y).2) ↔
    ∃ t, root R t ∧ (y ⊗ₗ t ≋ x) ∧ equal R U' (scale R (square R t) U) ∧
      equal R V' (scale R (cube R t) V) ∧ ∀ s, y ⊗ₗ s ≋ x → s ≋ t := by
  have left {t : K} (rel : y ⊗ₗ t ≋ x) :=
    scale_ratio R (A:=U) (B:=U') (square_phase R b.1)
      (R.trans (R.symm (square_mul R y t)) (square_congr R rel))
  have right {t : K} (rel : y ⊗ₗ t ≋ x) :=
    scale_ratio R (A:=V) (B:=V') (cube_phase R b.1)
      (R.trans (R.symm (cube_mul R y t)) (cube_congr R rel))
  constructor
  · rintro ⟨f,g⟩
    let t := R.bar y ⊗ₗ x
    have rel : y ⊗ₗ t ≋ x := R.trans (R.symm (R.ma y (R.bar y) x))
      (R.trans (R.mc b.1 (R.refl _)) (R.mu _))
    have compare := R.trans (R.symm (image R H G a).2.1)
      (R.trans (det3_equal R f) (image R H G b).2.1)
    have six := cancel R (sixth_phase R b.1)
      (R.trans (R.symm (sixth_mul R y t)) (R.trans (sixth_congr R rel)
        (R.trans compare (R.symm (um R _)))))
    exact ⟨t,⟨phase_product R (bar_phase R b.1) a.1,six⟩,rel,(left rel).mp f,(right rel).mp g,
      fun _ h => cancel R b.1 (R.trans h (R.symm rel))⟩
  rintro ⟨t,_,rel,f,g,_⟩
  exact ⟨(left rel).mpr f,(right rel).mpr g⟩

#print axioms sixth_phase
#print axioms square_congr
#print axioms cube_congr
#print axioms sixth_congr
#print axioms sixth_mul
#print axioms cancel
#print axioms lift_iff
#print axioms range_iff
#print axioms scale_ratio
#print axioms same_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
