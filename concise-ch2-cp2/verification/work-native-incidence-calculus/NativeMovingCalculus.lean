import NativeSelfSelection
import NativePlaneAddition

/-! The same moving chart supplies arithmetic, the signed numerical
outputs, the truth assignment and the readout of the proof cells. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
namespace Concise.NativeMovingCalculus
open NativeSelection (Vec vector point)
open NativeCompletedScalarAlgebra (Scalar star)
open NativeCompletedPointGeometry (origin pointAdd)
open NativeJointSigned (Family Input direction partner orbit successor content)
open NativeSignedMembership (SixAt Event naturalSection sourceView withCells)
open NativeProbeMembership (Stored)
open NativeIncidencePlane
open NativeRelationSelection (view zeroSet)
open NativeClaimRecovery (without trial)
open NativeIncidenceArchive (answer verify)
open NativeCompleteArchive (Claim Registers Archive cell tableCell extended prepare)
open NativeIncidenceClaims (holds theory)
open NativeClosureProof (Holds encodeQuestion)
open NativeFourFamilySearch (Search Candidate)
open NativeSelfSelection (Equations equations_iff Realizes)
universe u
variable {I : Type} {sign : Bool}

/-- All these predicates use the same incidence relation and the two
marks of the current frame. The chart map records their interpretation. -/
structure Geometry (f : Family I) (s : Input sign I) (C : ChartMap (zeroSet f)) : Prop where
  first : C.E=vector (direction s)
  second : C.F=vector (partner s)
  zero : ∀ x, Origin (zeroSet f) x ↔ x=C.axisPoint 0
  sum : ∀ a b z, Plus (zeroSet f) C.E C.F (C.axisPoint a) (C.axisPoint b) z ↔ z=C.axisPoint (a+b)
  diff : ∀ a b z, Difference (zeroSet f) C.E C.F (C.axisPoint a) (C.axisPoint b) z ↔
    z=C.axisPoint (a-b)
  product : ∀ a b z, Times (zeroSet f) C.E C.F (C.axisPoint a) (C.axisPoint b) z ↔
    z=C.axisPoint (a*b)
  powers : ∀ a n z, Power (zeroSet f) C.E C.F (C.axisPoint a) n z ↔ z=C.axisPoint (a^n)
  conjugate : ∀ a z, Conjugate (zeroSet f) C.E C.F (C.axisPoint a) z ↔ z=C.axisPoint (star a)
  both : ∀ a b z, Both (zeroSet f) C.E C.F (C.bitPoint a) (C.bitPoint b) z ↔ z=C.bitPoint (a && b)
  either : ∀ a b z, EitherBit (zeroSet f) C.E C.F (C.bitPoint a) (C.bitPoint b) z ↔
    z=C.bitPoint (a || b)
  inverse : ∀ x, Radial (zeroSet f) C.E x → (¬Origin (zeroSet f) x ↔
    ∃ y, Inverse (zeroSet f) C.E C.F x y ∧ Times (zeroSet f) C.E C.F x y C.E ∧
      Times (zeroSet f) C.E C.F y x C.E ∧ ∀ z, Inverse (zeroSet f) C.E C.F x z → z=y)
  anisotropic : ∀ x o, Origin (zeroSet f) o → (Pairing (zeroSet f) C.E C.F x x o ↔ x=o)
  groupSum : ∀ x y z, AddPoint (zeroSet f) C.E C.F x y z ↔ z=vector (pointAdd (point x) (point y))
  kernel : ∀ face x y z, KernelGraph (zeroSet f) C.E C.F face x y z ↔ z=C.axisPoint (view f face x y)
  numerals : ∀ i n, content s i=naturalSection sign n → ∀ k,
    Numeral (zeroSet f) C.E C.F k (C.axisPoint (content s i origin)) ↔ k=n

theorem actual (f : Family I) (hf : Equations f) (s : Input sign I) :
    Geometry f s (actualChart f ((equations_iff _).mp hf) s) := by
  have h := (equations_iff _).mp hf
  let C := actualChart f h s
  have he : C.E=vector (direction s) := actual_E _ h s
  have hg : C.F=vector (partner s) := actual_F _ h s
  refine ⟨he,hg,C.origin,C.plus,C.difference,C.times,C.power,C.conjugate,C.both,C.eitherBit,
    C.inverse_laws,C.anisotropy,?_,?_,?_⟩
  · rw [actual_E,actual_F]
    exact actual_add f h s
  · rw [actual_E,actual_F]
    exact actual_view f h s
  · rw [actual_E,actual_F]
    exact fun i _ hi => actual_numeral f h s i hi

def Records (f : Family (Registers I)) (s : Input sign (Registers I))
    (C : ChartMap (zeroSet f)) : Prop :=
  ∀ i : Claim, ∃ r p, verify r (encodeQuestion (trial i)) p=true ∧
    (∀ n, Numeral (zeroSet f) C.E C.F n (C.axisPoint (content s tableCell origin)) ↔ n=r) ∧
    (∀ n, Numeral (zeroSet f) C.E C.F n (C.axisPoint (content s (cell (i,false)) origin)) ↔
      n=encodeQuestion (trial i)) ∧
    (∀ n, Numeral (zeroSet f) C.E C.F n (C.axisPoint (content s (cell (i,true)) origin)) ↔ n=p)

theorem readback {f : Family (Registers I)} {s : Input sign (Registers I)} {C : ChartMap (zeroSet f)}
    (hg : Geometry f s C) (ha : Archive s) : Records f s C := by
  intro i
  obtain ⟨r,p,ht,hq,hp,hv⟩ := ha.2 i
  exact ⟨r,p,hv,hg.numerals _ _ ht,hg.numerals _ _ hq,hg.numerals _ _ hp⟩

structure AtStep (f : Family (Registers I)) (s : Input sign (Registers I)) : Prop where
  event : Event f s (successor s)
  earlier : SixAt s
  samples : ∀ n, Stored s n
  archive : Archive s
  recovered : NativeClaimRecovery.Recoverable theory
    (holds (vector (direction s)) (vector (partner s)) (zeroSet f))
  uniqueAssignment : ∃ q, Realizes f s q ∧ ∀ r, Realizes f s r → r=q
  geometry : ∃ C, Geometry f s C ∧ Records f s C
  allClaims : ∀ i : Claim,
    let V := holds (vector (direction s)) (vector (partner s)) (zeroSet f)
    i.val ∉ without i ∧ Holds V (without i) ∧ V i.val
  selection : ∀ c : Candidate, Search.{u} NativeArchiveSearch.Recovers c ↔ c=.complex 2

theorem history (f : Family (Registers I)) (hf : Equations f) (s : Input sign I) (t : Nat) :
    let a := orbit (prepare s) t
    AtStep.{u} f a ∧ sourceView (sourceView (sourceView (sourceView a)))=orbit s t ∧
    ∀ i, content a (.inl (.inl (.inl (.inl i))))=content (orbit s t) i := by
  intro a
  have h := (equations_iff _).mp hf
  obtain ⟨ha,hx⟩ := NativeCompleteArchive.intact s t
  obtain ⟨he,h₆,hs,hl,_⟩ := NativeRelationSelection.history.{u} f h
    (withCells (extended s) (fun j => (NativeIncidenceArchive.records answer j : Scalar))) t
  have hg := actual f hf a
  obtain ⟨hr,hu⟩ := NativeSelfSelection.returns f hf a
  exact ⟨⟨he,h₆,hs,ha,hr,hu,⟨_,hg,readback hg ha⟩,NativeCompleteArchive.all_laws ha _ _ _ hl,
    fun c => (NativeArchiveSearch.selection.{u} ha hs c).2.2⟩,hx⟩

end Concise.NativeMovingCalculus
