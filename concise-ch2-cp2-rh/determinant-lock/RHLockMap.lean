import RHLockForm
import RHLockDet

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

/-- The determinant-one isometries of H and G, with a norm-one scalar. -/
def source (U : TripleIndex → TripleIndex → K) (V : PairIndex → PairIndex → K) (z : K) :=
  phase R z ∧ preserves R (space R) H U ∧ preserves R (plane R) G V ∧
    (det3 R U ≋ R.one) ∧ (det2 R V ≋ R.one)

def phi (U : TripleIndex → TripleIndex → K) (V : PairIndex → PairIndex → K) (z : K) :=
  (scale R (square R z) U, scale R (cube R z) V)

def locked (W : (TripleIndex → TripleIndex → K) × (PairIndex → PairIndex → K)) :=
  preserves R (space R) H W.1 ∧ preserves R (plane R) G W.2 ∧ (det3 R W.1 ≋ det2 R W.2)

def fibre (U : TripleIndex → TripleIndex → K) (V : PairIndex → PairIndex → K) (z : K) :=
  source R H G U V z ∧ equal R (phi R U V z).1 (eye3 R) ∧ equal R (phi R U V z).2 (eye2 R)

theorem image_det3 (U : TripleIndex → TripleIndex → K) (z : K) :
    det3 R (scale R (square R z) U) ≋ sixth R z ⊗ₗ det3 R U :=
  R.trans (det3_scale R _ _) (R.mc (cube_square R z) (R.refl _))

/-- The common determinant and both isometry conditions are proved. -/
theorem image (h : source R H G U V z) :
    locked R H G (phi R U V z) ∧
    (det3 R (phi R U V z).1 ≋ sixth R z) ∧ (det2 R (phi R U V z).2 ≋ sixth R z) := by
  obtain ⟨p,a,b,c,d⟩ := h
  have left := R.trans (image_det3 R U z) (R.trans (R.mc (R.refl _) c) (um R _))
  have right := R.trans (det2_scale R (cube R z) V) (R.trans (R.mc (R.refl _) d) (um R _))
  exact ⟨⟨scale_preserves R _ (square_phase R p) a,scale_preserves R _ (cube_phase R p) b,
    R.trans left (R.symm right)⟩,left,right⟩

/-- The map preserves matrix products entry by entry. -/
theorem phi_product (U U' : TripleIndex → TripleIndex → K) (V V' : PairIndex → PairIndex → K)
    (x y : K) :
    let F := phi R U V x
    let E := phi R U' V' y
    let W := phi R (prod R (space R) U U') (prod R (plane R) V V') (x ⊗ₗ y)
    equal R (prod R (space R) F.1 E.1) W.1 ∧ equal R (prod R (plane R) F.2 E.2) W.2 := by
  intro F E W
  exact ⟨fun row col => R.trans (prod_scaled R (space R) (square R x) (square R y) U U' row col)
      (R.mc (R.symm (square_mul R x y)) (R.refl _)),
    fun row col => R.trans (prod_scaled R (plane R) (cube R x) (cube R y) V V' row col)
      (R.mc (R.symm (cube_mul R x y)) (R.refl _))⟩

theorem unscale {ι : Type} {A B : ι → ι → K} (p : phase R z) :
    equal R (scale R z A) B ↔ equal R A (scale R (R.bar z) B) := by
  constructor
  · intro h row col
    have q := R.trans (R.comm _ _) p
    exact R.trans (R.symm (R.mu _)) (R.trans (R.mc (R.symm q) (R.refl (A row col)))
      (R.trans (R.ma _ _ _) (R.mc (R.refl _) (h row col))))
  intro h row col
  exact R.trans (R.mc (R.refl z) (h row col)) (R.trans (R.symm (R.ma _ _ _))
    (R.trans (R.mc p (R.refl _)) (R.mu _)))

/-- A scalar is in the kernel precisely when its sixth power is one
    and the two matrices are forced inverse scalar identities. -/
theorem kernel_iff :
    fibre R H G U V z ↔ root R z ∧
      equal R U (scale R (R.bar (square R z)) (eye3 R)) ∧
      equal R V (scale R (R.bar (cube R z)) (eye2 R)) := by
  constructor
  · rintro ⟨h,a,b⟩
    have sixth_eq := R.trans (R.symm (image R H G h).2.1)
      (R.trans (det3_equal R a) (det3_one R))
    exact ⟨⟨h.1,sixth_eq⟩,(unscale R (square_phase R h.1)).mp a,
      (unscale R (cube_phase R h.1)).mp b⟩
  rintro ⟨⟨p,t⟩,a,b⟩
  have l := (unscale R (square_phase R p)).mpr a
  have r := (unscale R (cube_phase R p)).mpr b
  have dl := R.trans (R.symm (R.trans (image_det3 R U z)
    (R.trans (R.mc t (R.refl _)) (R.mu _)))) (R.trans (det3_equal R l) (det3_one R))
  have dr := R.trans (R.symm (R.trans (det2_scale R (cube R z) V)
    (R.trans (R.mc t (R.refl _)) (R.mu _)))) (R.trans (det2_equal R r) (det2_one R))
  exact ⟨⟨p,preserves_equal R (space R) a (scale_preserves R _
      (bar_phase R (square_phase R p)) (eye_preserves R _ H)),
    preserves_equal R (plane R) b (scale_preserves R _
      (bar_phase R (cube_phase R p)) (eye_preserves R _ G)),dl,dr⟩,l,r⟩

theorem kernel_parameters :
    (∃ U V, fibre R H G U V z) ↔ root R z := by
  constructor
  · rintro ⟨_,_,h⟩
    exact ((kernel_iff R H G).mp h).1
  intro h
  exact ⟨_,_,(kernel_iff R H G).mpr
    ⟨h,fun _ _ => R.refl _,fun _ _ => R.refl _⟩⟩

theorem kernel_unique (a : fibre R H G U V z) (b : fibre R H G U' V' z) :
    equal R U U' ∧ equal R V V' := by
  obtain ⟨_,l,r⟩ := (kernel_iff R H G).mp a
  obtain ⟨_,l',r'⟩ := (kernel_iff R H G).mp b
  exact ⟨fun row col => R.trans (l row col) (R.symm (l' row col)),
    fun row col => R.trans (r row col) (R.symm (r' row col))⟩

/-- Entrywise identity rather than equality of matrices as functions. -/
theorem phi_identity :
    equal R (phi R (eye3 R) (eye2 R) R.one).1 (eye3 R) ∧
    equal R (phi R (eye3 R) (eye2 R) R.one).2 (eye2 R) := by
  have a : square R R.one ≋ R.one := R.mu _
  have b : cube R R.one ≋ R.one := R.trans (R.mu _) a
  exact ⟨fun _ _ => R.trans (R.mc a (R.refl _)) (R.mu _),
    fun _ _ => R.trans (R.mc b (R.refl _)) (R.mu _)⟩

#print axioms source
#print axioms phi
#print axioms locked
#print axioms fibre
#print axioms image_det3
#print axioms image
#print axioms phi_product
#print axioms unscale
#print axioms kernel_iff
#print axioms kernel_parameters
#print axioms kernel_unique
#print axioms phi_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
