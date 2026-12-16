import NativeCompletedQuadrancePolar

/-! Invariance of the readouts and polar spread. The signed return, reflection
and coordinate conjugation satisfy the required transformation laws on the
constructed carrier. The total family can itself be recovered from an
admitted compact chart kernel, so probes never need leave a typed chart. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeCompletedQuadrance
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (Point pairing pointReflect)
open NativeSelection (Selected Vec ChartKernel ChartPoint vector point generator)

def conjugate (x : Homogeneous) : Homogeneous := (star x.1,star x.2.1,star x.2.2)

def reflect (x : Homogeneous) : Homogeneous := (x.1,pointReflect x.2)

def returned (u v : Vec 2) (x : Homogeneous) : Homogeneous :=
  (x.1,point (generator u v (vector x.2)))

def Transforms (face anti : Bool) (F : Homogeneous → Homogeneous) : Prop :=
  ∀ x p, signedHermitian face (F x) (F p) =
    if anti then star (signedHermitian face x p) else signedHermitian face x p

theorem conjugate_involutive (x : Homogeneous) : conjugate (conjugate x)=x := by
  simp only [conjugate,star_involutive]

theorem conjugate_transforms (face : Bool) : Transforms face true conjugate := by
  intro x p
  cases face <;>
    simp only [conjugate,signedHermitian,Bool.false_eq_true,if_false,if_true,
      star_add,star_mul,star_neg,star_one]

theorem reflect_transforms (face : Bool) : Transforms face false reflect := by
  intro x p
  simp only [reflect,pointReflect,signedHermitian,Bool.false_eq_true,if_false,star_neg]
  grind only

theorem return_transforms {sign : Bool} {u v : Vec 2} (h : Selected sign u v)
    (face : Bool) : Transforms face false (returned u v) := by
  intro x p
  have he := NativeSelection.global_isometry
    ((NativeSelection.admits_iff _ _ _).mp h.2.2).2 (vector x.2) (vector p.2)
  rw [NativeSelection.overlap_pairing,NativeSelection.overlap_pairing,
    NativeSelection.point_vector,NativeSelection.point_vector] at he
  simp only [returned,signedHermitian,pairing,Bool.false_eq_true,if_false] at he ⊢
  grind only

variable {face anti : Bool} {F : Homogeneous → Homogeneous}

theorem diagonal_invariant (h : Transforms face anti F) (x : Homogeneous) :
    signedHermitian face (F x) (F x) = signedHermitian face x x := by
  rw [h x x,diagonal_star]
  cases anti <;> rfl

theorem pairProduct_invariant (h : Transforms face anti F) (x p : Homogeneous) :
    signedHermitian face (F x) (F p) * signedHermitian face (F p) (F x) =
    signedHermitian face x p * signedHermitian face p x := by
  rw [pair_product,pair_product,h x p]
  cases anti
  · rfl
  · exact normSq_star _

theorem pairDomain_invariant (h : Transforms face anti F) (x p : Homogeneous) :
    PairDomain face (F x) (F p) ↔ PairDomain face x p := by
  unfold PairDomain
  rw [diagonal_invariant h,diagonal_invariant h]

theorem pairEta_invariant (h : Transforms face anti F) (x p : Homogeneous) :
    pairEta face (F x) (F p) = pairEta face x p := by
  unfold pairEta
  rw [diagonal_invariant h,diagonal_invariant h,← pair_product,← pair_product,
    pairProduct_invariant h]

theorem readouts_invariant (h : Transforms face anti F) (x p : Homogeneous)
    (hd : PairDomain face x p) :
    quadrance face (F x) (F p)=quadrance face x p ∧
    pointLineSpread face (F x) (F p)=pointLineSpread face x p := by
  have hF := (pairDomain_invariant h x p).mpr hd
  rw [quadrance_eq_one_sub_pairEta _ _ _ hF,quadrance_eq_one_sub_pairEta _ _ _ hd,
    pointLineSpread_eq_pairEta _ _ _ hF,pointLineSpread_eq_pairEta _ _ _ hd,pairEta_invariant h]
  exact ⟨rfl,rfl⟩

abbrev PairPacket (ι : Type u) := (ι → Scalar) × (ι → ι → Scalar)

def pairPacket {ι : Type u} (sign : Bool) (x : ι → Homogeneous) : PairPacket ι :=
  (fun i => signedHermitian sign (x i) (x i),
   fun i j => signedHermitian sign (x i) (x j)*signedHermitian sign (x j) (x i))

theorem expression_invariant {ι : Type u} {α : Sort v}
    (h : Transforms face anti F) (x : ι → Homogeneous) (expression : PairPacket ι → α) :
    expression (pairPacket face (fun i => F (x i))) = expression (pairPacket face x) :=
  congrArg expression (Prod.ext (funext fun _ => diagonal_invariant h _)
    (funext fun _ => funext fun _ => pairProduct_invariant h _ _))

theorem gram_invariant (h : Transforms face anti F) (a b : Homogeneous) :
    gramDet2 face (F a) (F b) = gramDet2 face a b := by
  unfold gramDet2
  rw [diagonal_invariant h,diagonal_invariant h,pairProduct_invariant h]

theorem polar_invariant (h : Transforms face anti F) (a b c d : Homogeneous)
    (hd : LineDomain face a b c d) :
    polarLineSpread face (F a) (F b) (F c) (F d) = polarLineSpread face a b c d := by
  have hF : LineDomain face (F a) (F b) (F c) (F d) := by
    rw [LineDomain,gram_invariant h,gram_invariant h]
    exact hd
  rw [polarLineSpread_formula _ _ _ _ _ hF,polarLineSpread_formula _ _ _ _ _ hd,
    linePairEta,linePairEta,gram_invariant h,gram_invariant h]
  have he : exteriorPairing face (F a) (F b) (F c) (F d) =
      if anti then star (exteriorPairing face a b c d) else exteriorPairing face a b c d := by
    unfold exteriorPairing
    rw [h a c,h b d,h a d,h b c,star_sub,star_mul,star_mul]
    cases anti <;> rfl
  rw [he]
  cases anti
  · rfl
  · rw [if_pos rfl,normSq_star]

/-- Every probe is in the compact typed chart, including doubled arguments.
The second sign is supplied by duality at the negated point. -/
def compactProbe (x : Point) : ChartPoint true 2 := ⟨vector x,Or.inl rfl⟩

def fromCompact (K : ChartKernel true 2) (sign : Bool) : NativeJointSigned.NKernel :=
  let k : NativeJointSigned.NKernel := fun x y => K (compactProbe x) (compactProbe y)
  if sign then k else NativeJointSigned.dual k

theorem fromCompact_canonical :
    fromCompact (NativeSelection.canonical true 2) = NativeJointSigned.canonical := by
  have he : (fun x y => NativeSelection.canonical true 2 (compactProbe x) (compactProbe y)) =
      NativeJointSigned.canonical true := by
    funext x y
    have hk := NativeSelection.point_kernel true (vector x) (vector y)
    rw [NativeSelection.point_vector,NativeSelection.point_vector] at hk
    exact hk
  funext sign
  unfold fromCompact
  rw [he]
  cases sign
  · exact NativeJointSigned.dual_canonical true
  · rfl

theorem admitted_readouts {S : Type} {u v : Vec 2} {K : S → ChartKernel true 2}
    {extra : S → Prop} {next : S → S} (D : NativeSelection.Domain true u v K extra next)
    {s : S} (hs : D.admitted s) (sign : Bool) (x p : Homogeneous) (hd : PairDomain sign x p) :
    readQuadrance (fromCompact (K s)) sign x p = quadrance sign x p ∧
    readSpread (fromCompact (K s)) sign x p = pointLineSpread sign x p := by
  rw [(D.carries s hs).1,fromCompact_canonical]
  exact readouts_from_kernel _ (NativeJointSigned.selected_specified Unit) sign x p hd

end Concise.NativeCompletedQuadrance
