import NativeCodeCompute

/-! A single realizing function for codes suffices to draw all eight
fields of every sample. The inputs provide their own code streams.
The conclusion concerns the simultaneous drawings and their finite
restrictions. Rapidity of the resulting fields is a separate question. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i u v : X} {a b c : Y} {z w : GaussianCode}
variable {U V : Nat → X} {s : SampleValues X}

def sample_codes (h : Three Q e f i) (z w : GaussianCode) : SampleValues GaussianCode :=
  let p := cmul h z w
  let l := cstar h z
  let r := cstar h p
  let m := cmul h l z
  let n := cmul h r p
  let j := cadd h m n
  let d := cadd h ⟨1,0,0⟩ j
  ⟨p,l,r,m,n,j,d,cinv h d⟩

theorem sample_codes_agree (h : Three Q e f i) (k : Three R a b c) (z w : GaussianCode) :
    sample_codes h z w = sample_codes k z w := by
  dsimp only [sample_codes]
  rw [cmul_agree h k,cstar_agree h k,cstar_agree h k,cmul_agree h k,cmul_agree h k,
    cadd_agree h k,cadd_agree h k,cinv_agree h k]

def SampleValues.Encoded (Q : X → X → Prop) (e f i : X)
    (d : SampleValues GaussianCode) (s : SampleValues X) :=
  PointEncoded Q e f i d.product s.product ∧
  PointEncoded Q e f i d.firstStar s.firstStar ∧
  PointEncoded Q e f i d.productStar s.productStar ∧
  PointEncoded Q e f i d.firstNorm s.firstNorm ∧
  PointEncoded Q e f i d.productNorm s.productNorm ∧
  PointEncoded Q e f i d.increment s.increment ∧
  PointEncoded Q e f i d.denominator s.denominator ∧
  PointEncoded Q e f i d.reciprocal s.reciprocal

theorem encoded_sample (h : Three Q e f i) (hu : PointEncoded Q e f i z u)
    (hv : PointEncoded Q e f i w v) (g : s.Valid Q e f i u v) :
    SampleValues.Encoded Q e f i (sample_codes h z w) s := by
  obtain ⟨⟨prod,cl,cr,first,second,sum,total,inv⟩,_,_⟩ := g
  have p := compute_mul h hu hv prod
  have l := compute_star h hu cl
  have r := compute_star h p cr
  have m := compute_mul h l hu first
  have n := compute_mul h r p second
  have j := compute_add h m n sum
  have d := compute_add h (CodeDraw.one h) j total
  exact ⟨p,l,r,m,n,j,d,compute_inv h d inv⟩

def SampleValues.realize (F : GaussianCode → X) (d : SampleValues GaussianCode) :
    SampleValues X :=
  ⟨F d.product,F d.firstStar,F d.productStar,F d.firstNorm,F d.productNorm,
   F d.increment,F d.denominator,F d.reciprocal⟩

theorem SampleValues.Encoded.realized (h : Three Q e f i) (F : GaussianCode → X)
    (realizes : ∀ z, PointEncoded Q e f i z (F z)) {d : SampleValues GaussianCode}
    (g : SampleValues.Encoded Q e f i d s) : s = SampleValues.realize F d := by
  obtain ⟨p,l,r,m,n,j,t,y⟩ := s
  obtain ⟨dp,dl,dr,dm,dn,dj,dt,dy⟩ := g
  have ep : p=F d.product := h.code_unique dp (realizes _)
  have el : l=F d.firstStar := h.code_unique dl (realizes _)
  have er : r=F d.productStar := h.code_unique dr (realizes _)
  have em : m=F d.firstNorm := h.code_unique dm (realizes _)
  have en : n=F d.productNorm := h.code_unique dn (realizes _)
  have ej : j=F d.increment := h.code_unique dj (realizes _)
  have et : t=F d.denominator := h.code_unique dt (realizes _)
  have ey : y=F d.reciprocal := h.code_unique dy (realizes _)
  rw [ep,el,er,em,en,ej,et,ey]
  rfl

theorem all_samples (h : Three Q e f i) (uni : Uniform Q e f i)
    (hu : PointRapid Q e f i U) (hv : PointRapid Q e f i V) :
    ∃ s : Nat → SampleValues X, ∀ n, (s n).Valid Q e f i (U n) (V n) := by
  obtain ⟨F,realizes⟩ := (uniform_iff_function (encode h)).mp uni
  have each (n : Nat) : ∃ s : SampleValues X, s.Valid Q e f i (U n) (V n) := by
    obtain ⟨p,l,r,m,t,j,d,y,sample,pos,cert⟩ := sample_at h hu hv n
    exact ⟨⟨p,l,r,m,t,j,d,y⟩,sample,pos,cert⟩
  obtain ⟨Z,hz,_⟩ := hu
  obtain ⟨W,hw,_⟩ := hv
  refine ⟨fun n => SampleValues.realize F (sample_codes h (Z n) (W n)),?_⟩
  intro n
  obtain ⟨s,g⟩ := each n
  change SampleValues.Valid Q e f i (U n) (V n) (SampleValues.realize F (sample_codes h (Z n) (W n)))
  exact (encoded_sample h (hz n) (hw n) g).realized h F realizes ▸ g

theorem all_finite_samples (h : Three Q e f i) (uni : Uniform Q e f i)
    (hu : PointRapid Q e f i U) (hv : PointRapid Q e f i V) :
    ∃ F : Nat → Nat → SampleValues X, ∀ n, FiniteLift Q e f i U V n (F n) :=
  family_iff.mpr (all_samples h uni hu hv)

#print axioms sample_codes
#print axioms sample_codes_agree
#print axioms SampleValues.Encoded
#print axioms encoded_sample
#print axioms SampleValues.realize
#print axioms SampleValues.Encoded.realized
#print axioms all_samples
#print axioms all_finite_samples
end Concise.NativeIncidenceDiagram.LocalBook.Profile
