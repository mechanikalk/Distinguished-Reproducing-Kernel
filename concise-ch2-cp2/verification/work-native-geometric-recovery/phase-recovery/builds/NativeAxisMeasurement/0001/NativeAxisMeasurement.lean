import NativeGeometricFixedPoint
import NativeCompletedQuadranceDomain

/-! A measurement uses marks on the recovered axis. The two outputs
are determined simultaneously by a perpendicular foot and the two
unnormalized length equations. No formula for a ratio occurs in FitsLengths. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeAxisMeasurement
open NativeAxisConstruction (Mark read mark read_mark mark_read read_injective read_mul
  read_neg read_add read_inv read_conj read_unit read_zero unit)
open NativeGeometricFixedPoint
open NativeJointSigned (Family)
open NativeCompletedQuadrance
open NativeCompletedScalarAlgebra (Scalar)
variable {I : Type}

abbrev Triple := Mark × Mark × Mark

def decode (x : Triple) : Homogeneous := (read x.1, read x.2.1, read x.2.2)
def encode (x : Homogeneous) : Triple := (mark x.1, mark x.2.1, mark x.2.2)

theorem decode_encode (x : Homogeneous) : decode (encode x)=x := rfl
theorem encode_decode (x : Triple) : encode (decode x)=x := by
  simp only [encode,decode,mark_read]

def form (A : Arithmetic) (face : Bool) (x p : Triple) : Mark :=
  A.plus (A.times x.1 (A.mirror p.1))
    (A.times (if face then A.one else A.minus A.one)
      (A.plus (A.times x.2.1 (A.mirror p.2.1)) (A.times x.2.2 (A.mirror p.2.2))))

def minusTriple (A : Arithmetic) (x y : Triple) : Triple :=
  (A.plus x.1 (A.minus y.1), A.plus x.2.1 (A.minus y.2.1), A.plus x.2.2 (A.minus y.2.2))

def dilate (A : Arithmetic) (a : Mark) (x : Triple) : Triple :=
  (A.times a x.1, A.times a x.2.1, A.times a x.2.2)

def Domain (A : Arithmetic) (face : Bool) (x p : Triple) : Prop :=
  form A face x x ≠ A.base ∧ form A face p p ≠ A.base

def FitsLengths (A : Arithmetic) (face : Bool) (x p : Triple) (qs : Mark × Mark) : Prop :=
  ∃ y a, form A face y p = A.base ∧ minusTriple A x y = dilate A a p ∧
    A.times qs.1 (form A face x x) = form A face y y ∧
    A.times qs.2 (form A face x x) = form A face (minusTriple A x y) (minusTriple A x y)

def measure (A : Arithmetic) (face : Bool) (x p : Triple) : Mark × Mark :=
  let a := A.times (form A face x p) (A.reciprocal (form A face p p))
  let y := minusTriple A x (dilate A a p)
  let z := minusTriple A x y
  let scaleBy := A.reciprocal (form A face x x)
  (A.times (form A face y y) scaleBy, A.times (form A face z z) scaleBy)

theorem read_form (face : Bool) (x p : Triple) :
    read (form arithmetic face x p)=signedHermitian face (decode x) (decode p) := by
  cases face <;> simp only [form,arithmetic,read_mul,read_add,read_neg,read_conj,read_unit,
    signedHermitian,decode,if_true,Bool.false_eq_true,if_false]

theorem decode_minus (x y : Triple) :
    decode (minusTriple arithmetic x y)=sub (decode x) (decode y) := by
  simp only [decode,minusTriple,arithmetic,read_add,read_neg]
  rfl

theorem decode_dilate (a : Mark) (x : Triple) :
    decode (dilate arithmetic a x)=scale (read a) (decode x) := by
  simp only [decode,dilate,arithmetic,read_mul,scale]

theorem marks_eq (x y : Mark) : x=y ↔ read x=read y := ⟨congrArg read,read_injective⟩
theorem triples_eq (x y : Triple) : x=y ↔ decode x=decode y :=
  ⟨congrArg decode,fun h => (encode_decode _).symm.trans ((congrArg encode h).trans (encode_decode _))⟩

theorem domain_iff (face : Bool) (x p : Triple) :
    Domain arithmetic face x p ↔ PairDomain face (decode x) (decode p) := by
  unfold Domain PairDomain Ne
  rw [marks_eq,marks_eq (form _ _ p p),read_form,read_form]
  rfl

theorem read_measure (face : Bool) (x p : Triple) :
    let m := measure arithmetic face x p
    read m.1=quadrance face (decode x) (decode p) ∧
    read m.2=pointLineSpread face (decode x) (decode p) := by
  have hm : ∀ a b, read (arithmetic.times a b)=read a*read b := read_mul
  have hi : ∀ a, read (arithmetic.reciprocal a)=(read a)⁻¹ := read_inv
  simp only [measure,hm,hi,read_form,decode_minus,decode_dilate]
  exact ⟨rfl,rfl⟩

theorem normalized (q a b : Scalar) (hb : b≠0) : q*b=a ↔ q=a/b := by
  rw [div_mul]
  have hc := cancel _ hb
  constructor <;> intro h <;> grind only

theorem lengths_iff (face : Bool) (x p : Triple) (hd : Domain arithmetic face x p)
    (qs : Mark × Mark) : FitsLengths arithmetic face x p qs ↔ qs=measure arithmetic face x p := by
  have hh := (domain_iff _ _ _).mp hd
  have hr := read_measure face x p
  have hm : ∀ a b, read (arithmetic.times a b)=read a*read b := read_mul
  have hz : read arithmetic.base=0 := rfl
  unfold FitsLengths
  simp only [marks_eq,triples_eq,hm,read_form,hz,decode_minus,decode_dilate,
    normalized _ _ _ hh.1]
  obtain ⟨u,hu,huniq⟩ := projection_exists_unique face (decode x) (decode p) hh.2
  have he : projected face (decode x) (decode p) = u :=
    huniq _ ⟨projection_incident _ _ _ hh.2, _,discarded_eq _ _ _⟩
  constructor
  · rintro ⟨y,a,hy,ha,hq,hs⟩
    have ey := (huniq _ ⟨hy,read a,ha⟩).trans he.symm
    rw [ey] at hq hs
    exact Prod.ext (read_injective (hq.trans hr.1.symm)) (read_injective (hs.trans hr.2.symm))
  · rintro rfl
    obtain ⟨a,ha⟩ := hu.2
    refine ⟨encode u,mark a,?_⟩
    rw [decode_encode,read_mark]
    refine ⟨hu.1,ha,?_⟩
    rw [← he]
    exact hr

theorem measurement (s : Family I × Arithmetic) (hs : JointSolution I s) (face : Bool)
    (x p : Triple) (hd : Domain s.2 face x p) :
    let qs := measure s.2 face x p
    (∀ t, FitsLengths s.2 face x p t ↔ t=qs) ∧
    read qs.1=readQuadrance s.1.1 face (decode x) (decode p) ∧
    read qs.2=readSpread s.1.1 face (decode x) (decode p) ∧
    s.2.plus qs.1 qs.2=s.2.one := by
  have hw := hs.1
  have ha : s.2=arithmetic := congrArg Prod.snd ((joint_iff _).mp hs)
  rw [ha] at hd ⊢
  have h := (domain_iff _ _ _).mp hd
  have hr := read_measure face x p
  have hk := readouts_from_kernel s.1 hw _ _ _ h
  refine ⟨lengths_iff _ _ _ hd,hr.1.trans hk.1.symm,hr.2.trans hk.2.symm,read_injective ?_⟩
  change read (NativeAxisConstruction.add _ _) = read unit
  rw [read_add,hr.1,hr.2,read_unit]
  exact quadrance_add_spread _ _ _ h

end Concise.NativeAxisMeasurement
