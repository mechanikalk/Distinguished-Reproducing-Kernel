import NativeSelectionIsometry

/-! The kernel equations, unit anchor and trace of the very same generator
determine a phase and the whole action used by the native joint sentence. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeSelection
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (Point PhaseUnit pointNorm pairing phaseCompanion
  pointNeg determinant phaseCompanion_determinant phaseCompanion_orthogonal)
open NativeCompletedDatumBridge (scalarOps)
variable {face : Bool}

def point (x : Vec 2) : Point := (x 0,x 1)
def vector (x : Point) : Vec 2 := vec x.1 x.2
theorem point_vector (x : Point) : point (vector x)=x := rfl
theorem vector_point (x : Vec 2) : vector (point x)=x := vec_ext _ _ rfl rfl

theorem overlap_pairing (x y : Vec 2) : overlap x y=pairing (point y) (point x) := by
  rw [overlap_two]
  unfold pairing point
  grind

theorem pairTrace_eq (u v : Vec 2) : pairTrace u v=overlap u v-overlap v u := by
  rw [overlap_two,overlap_two]
  simp only [pairTrace,sum]
  grind

def act (u v x : Point) : Point :=
  NativeJointGenericSentence.applyReturn (Index := Unit) scalarOps u v x

theorem act_formula (u v x : Point) :
    let c := pairing v u-pairing u v
    act u v x=(pairing v x*u.1-pairing u x*v.1+c*x.1,
      pairing v x*u.2-pairing u x*v.2+c*x.2) := by
  let a := u.1*star v.1-v.1*star u.1
  let b := u.1*star v.2-v.1*star u.2
  let c := u.2*star v.1-v.2*star u.1
  let d := u.2*star v.2-v.2*star u.2
  dsimp only
  change ((a+(a+d))*x.1+b*x.2,c*x.1+(d+(a+d))*x.2)=_
  apply Prod.ext <;> simp only [a,b,c,d,pairing] <;> grind

theorem point_generator (u v x : Vec 2) :
    point (generator u v x)=act (point u) (point v) (point x) := by
  rw [act_formula]
  simp only [point,generator,pairTrace_eq,overlap_pairing]

theorem point_kernel (face : Bool) (x y : Vec 2) :
    kernel face x y=NativeJointGenericSentence.kernel (Index := Unit) scalarOps face (point x) (point y) := by
  unfold kernel
  rw [overlap_two]
  cases face
  · change ((1-(x 0*star (y 0)+x 1*star (y 1)))^3)⁻¹=_
    apply congrArg NativeCauchyScalarInverse.inverse
    let b := 1-(x 0*star (y 0)+x 1*star (y 1))
    change b^3=b*b*b
    grind
  · let a := 1+(x 0*star (y 0)+x 1*star (y 1))
    change a^3=a*a*a
    grind

def recovered (u v : Vec 2) : Point := pointNeg (point (generator u v u))
def phase (u v : Vec 2) : Scalar := determinant (point u) (recovered u v)

theorem longitudinal (u v : Vec 2) (ht : generatorTrace u v=0) :
    pairing (point v) (point u)=pairing (point u) (point v) := by
  have h := balanced u v ht
  rw [pairTrace_eq,overlap_pairing,overlap_pairing] at h
  grind

def residual (a b : Point) : Point :=
  (b.1-pairing b a*a.1,b.2-pairing b a*a.2)

theorem recovered_formula (u v : Vec 2) (hu : overlap u u=1) (ht : generatorTrace u v=0) :
    recovered u v=residual (point u) (point v) := by
  rw [recovered,point_generator,act_formula,← overlap_pairing u u,hu,longitudinal u v ht]
  apply Prod.ext <;> simp only [pointNeg,residual,longitudinal u v ht] <;> grind

theorem residual_orthogonal (a b : Point) (ha : pairing a a=1)
    (ht : pairing b a=pairing a b) : pairing a (residual a b)=0 := by
  unfold residual pairing at *
  grind

theorem residual_action (a b x : Point) (ht : pairing b a=pairing a b) :
    act a b x=act a (residual a b) x := by
  have hc : star (pairing b a)=pairing b a :=
    (NativeCompletedPointGeometry.pairing_hermitian b a).trans ht.symm
  have hs (s t : Scalar) : star (s-t)=star s-star t := by
    change star (s+ -t)=_
    rw [star_add,star_neg]; rfl
  rw [act_formula,act_formula]
  simp only [residual,pairing,hs,star_mul] at *
  apply Prod.ext <;> simp only <;> grind only

theorem companion_by_frame (a b : Point) (ha : pairing a a=1) (ho : pairing a b=0) :
    b=phaseCompanion (determinant a b) a := by
  unfold pairing at ha ho
  apply Prod.ext <;> simp only [phaseCompanion,determinant] <;> grind only

theorem recovered_eq (u v : Vec 2) (hu : overlap u u=1) (ht : generatorTrace u v=0) :
    recovered u v=phaseCompanion (phase u v) (point u) := by
  have ha := (overlap_pairing u u).symm.trans hu
  apply companion_by_frame _ _ ha
  rw [recovered_formula u v hu ht]
  exact residual_orthogonal _ _ ha (longitudinal u v ht)

theorem recovered_unit {u v : Vec 2} (h : Selected face u v) : PhaseUnit (phase u v) := by
  have hr := ((admits_iff face u v).mp h.2.2).2
  have he := (global_isometry hr u u).trans h.1
  rw [overlap_pairing] at he
  have hn : pairing (recovered u v) (recovered u v)=1 := by
    unfold recovered pointNeg
    simp only [pairing,star_neg] at he ⊢
    grind only
  rw [recovered_eq u v h.1 h.2.1] at hn
  have hu := (overlap_pairing u u).symm.trans h.1
  simp only [pairing,phaseCompanion,star_neg,star_mul,star_involutive] at hn hu
  change star (phase u v)*phase u v=1
  grind only

def Identifies (u v : Vec 2) (d : Scalar) : Prop :=
  PhaseUnit d ∧ ∀ x, point (generator u v x)=act (point u) (phaseCompanion d (point u)) (point x)

theorem recovered_identifies {u v : Vec 2} (h : Selected face u v) :
    Identifies u v (phase u v) := by
  refine ⟨recovered_unit h,fun x => ?_⟩
  rw [point_generator,← recovered_eq u v h.1 h.2.1,recovered_formula u v h.1 h.2.1]
  exact residual_action _ _ _ (longitudinal u v h.2.1)

theorem own_anchor (a : Point) (ha : pairing a a=1) (d : Scalar) :
    pointNeg (act a (phaseCompanion d a) a)=phaseCompanion d a := by
  have ho := phaseCompanion_orthogonal d a
  have ho' : pairing (phaseCompanion d a) a=0 := by
    rw [← NativeCompletedPointGeometry.pairing_hermitian,ho]
    exact star_zero
  rw [act_formula,ha,ho,ho']
  apply Prod.ext <;> simp only [pointNeg] <;> grind

theorem phase_unique {u v : Vec 2} (hu : overlap u u=1) {d : Scalar}
    (hd : Identifies u v d) : d=phase u v := by
  have ha := (overlap_pairing u u).symm.trans hu
  rw [phase,recovered,hd.2 u,own_anchor _ ha,phaseCompanion_determinant]
  change d=d*pairing _ _
  rw [ha]; grind

theorem selected_identification {m : Nat} {u v : Vec m} (h : Selected face u v) :
    ∃ e : m=2, ∃ d, Identifies (e ▸ u) (e ▸ v) d ∧
      ∀ c, Identifies (e ▸ u) (e ▸ v) c → c=d := by
  refine ⟨dimension_of_selected h,?_⟩
  have hm := dimension_of_selected h
  subst m
  exact ⟨phase u v,recovered_identifies h,fun _ hc => phase_unique h.1 hc⟩

end Concise.NativeSelection
