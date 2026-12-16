namespace Concise.Front
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8

def addAssocLaw : Prop := oldType% Pi.addSemigroup._proof_1
def commuteLaw : Prop := oldType% Function.smulCommClass
def negativeLaw : Prop := oldType% Pi.subNegMonoid._proof_4
def actionLaw : Prop := oldType% Pi.mulAction._proof_1
def mapAction : Prop := oldType% LinearMap.instDistribMulAction._proof_1
def mapIdentity : Prop := oldType% LinearMap.instDistribMulAction._proof_2
def arrowLeft : Prop := oldType% LinearEquiv.arrowCongrAddEquiv._proof_1
def arrowRight : Prop := oldType% LinearEquiv.arrowCongrAddEquiv._proof_2
def arrowSum : Prop := oldType% LinearEquiv.arrowCongrAddEquiv._proof_3
def memLaw : Prop := oldType% Multiset.Mem._proof_1
def nodupLaw : Prop := oldType% Multiset.Nodup._proof_1
def eraseLaw : Prop := oldType% Multiset.erase._proof_1
def unionLaw : Prop := oldType% Multiset.ndunion._proof_1
def mapLaw : Prop := oldType% Multiset.map._proof_1
def consLaw : Prop := oldType% Multiset.cons._proof_1

theorem sectionsFromBinary (h : binaryCompatibility.{u_1+1,u_1+1,u_1+1}) :
    dependentExt.{u_1} := by
  intro I F a b p
  let s : Setoid ((i : I) → F i) := {
    r := fun x y => ∀ i, x i = y i
    iseqv := ⟨fun _ _ => rfl,fun t i => (t i).symm,fun t u i => (t i).trans (u i)⟩ }
  let out : Quot s.r → (i : I) → F i := fun q i =>
    Quot.lift (fun x : (j : I) → F j => x i) (fun _ _ e => e i) q
  exact congrArg out (@binaryBoundary.mp h _ s a b p)

def sectionPackage : Prop :=
  forgetInverse.{u_1+1,u_1+1,u_1+1} ∧ zeroLeftLaw.{u_1,u_1} ∧ zeroRightLaw.{u_1,u_1} ∧
  scalarOneLaw.{u_1,u_1,0} ∧ addAssocLaw.{u_1,u_1} ∧ commuteLaw.{u_1,u_1,u_1,u_1} ∧
  negativeLaw.{u_1,u_1} ∧ actionLaw.{u_1,u_1,u_1}

theorem sectionPackageExact : sectionPackage.{u_1} ↔ dependentExt.{u_1} := by
  refine ⟨fun h => projectionFull.mp h.1,?_⟩
  intro ext
  refine ⟨projectionFull.mpr ext,sectionLeft.mpr ext,sectionRight.mpr ext,
    scalarSection.mpr ext,?_,?_,?_,?_⟩
  · intro I F m a b c
    exact ext (fun i => @AddSemigroup.add_assoc _ (m i) (a i) (b i) (c i))
  · intro I M N A m n s
    exact ⟨fun a b f => ext (fun i => s.smul_comm a b (f i))⟩
  · intro I F m n a
    exact ext (fun i => @SubNegMonoid.zsmul_neg' _ (m i) n (a i))
  · intro I F M m s a b f
    exact ext (fun i => mul_smul a b (f i))

theorem semilinearExt (ext : dependentExt.{u_1}) {R S M N : Type u_1}
    [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module S N] {σ : R →+* S} {f g : M →ₛₗ[σ] N}
    (h : ∀ x, f x = g x) : f = g := by
  have e : f.toFun = g.toFun := ext h
  rcases f with ⟨⟨_,_⟩,_⟩
  rcases g with ⟨⟨_,_⟩,_⟩
  cases e
  rfl

def linearPackage : Prop :=
  mapAction.{u_1,u_1,u_1,u_1,u_1} ∧ mapIdentity.{u_1,u_1,u_1,u_1,u_1} ∧
  arrowLeft.{u_1,u_1,u_1,u_1,u_1,u_1,u_1,u_1} ∧
  arrowRight.{u_1,u_1,u_1,u_1,u_1,u_1,u_1,u_1} ∧
  arrowSum.{u_1,u_1,u_1,u_1,u_1,u_1,u_1,u_1}

theorem linearConsequence (ext : dependentExt.{u_1}) : linearPackage.{u_1} := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro R T S M N r t m n i j σ s a c x y f
    exact semilinearExt ext (fun z => mul_smul x y (f z))
  · intro R T S M N r t m n i j σ s a c f
    exact semilinearExt ext (fun z => one_smul S (f z))
  · intro R S T U M N A B r s t u m n a b i j k l σ τ ρ η φ ψ χ ξ p q v w c d h o e g f
    apply semilinearExt ext
    intro x
    exact (g.left_inv _).trans (congrArg f (e.left_inv x))
  · intro R S T U M N A B r s t u m n a b i j k l σ τ ρ η φ ψ χ ξ p q v w c d h o e g f
    apply semilinearExt ext
    intro x
    exact (g.right_inv _).trans (congrArg f (e.right_inv x))
  · intro R S T U M N A B r s t u m n a b i j k l σ τ ρ η φ ψ χ p q v w c d e g f h
    apply semilinearExt ext
    intro x
    exact g.toLinearMap.map_add' (f (e.invFun x)) (h (e.invFun x))

end Concise.Front
