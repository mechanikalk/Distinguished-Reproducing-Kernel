import NativeProfileBoundRapid

/-! Finite lifts and their overlaps. Every finite prefix has a
simultaneous drawing. Uniqueness forces any two lifts to agree
where both are defined, without equality of functions.
A single family selecting one such lift for each length would
already yield a sequence of samples by taking the diagonal. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Times Inverse Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i u v : X}
variable {U V : Nat → X} {k m n : Nat}

structure SampleValues (X : Type) where
  product : X
  firstStar : X
  productStar : X
  firstNorm : X
  productNorm : X
  increment : X
  denominator : X
  reciprocal : X

def SampleValues.Valid (Q : X → X → Prop) (e f i u v : X) (a : SampleValues X) :=
  Sample Q e f u v a.product a.firstStar a.productStar a.firstNorm
    a.productNorm a.increment a.denominator a.reciprocal ∧
  PositiveRatio Q e f a.denominator ∧ Certificate Q e f i a.denominator a.reciprocal

def FiniteLift (Q : X → X → Prop) (e f i : X) (U V : Nat → X)
    (n : Nat) (s : Nat → SampleValues X) :=
  ∀ k, k < n → SampleValues.Valid Q e f i (U k) (V k) (s k)

theorem sample_single (h : Three Q e f i) {a b : SampleValues X}
    (x : SampleValues.Valid Q e f i u v a) (y : SampleValues.Valid Q e f i u v b) :
    a=b := by
  obtain ⟨w,l,t,c,d,j,z,r⟩ := a
  obtain ⟨w',l',t',c',d',j',z',r'⟩ := b
  change Sample Q e f u v w l t c d j z r ∧ PositiveRatio Q e f z ∧
    Certificate Q e f i z r at x
  change Sample Q e f u v w' l' t' c' d' j' z' r' ∧ PositiveRatio Q e f z' ∧
    Certificate Q e f i z' r' at y
  obtain ⟨⟨mul,cu,cw,nu,nw,sum,total,_⟩,_,inv⟩ := x
  obtain ⟨⟨mul',cu',cw',nu',nw',sum',total',_⟩,_,inv'⟩ := y
  obtain ⟨_,p,ref,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := ref.origin
  have rays := p.full_rays ref s
  obtain rfl := rays.single mul mul'
  obtain rfl := ref.functional p.grid ref.origin p.make cu cu'
  obtain rfl := ref.functional p.grid ref.origin p.make cw cw'
  obtain rfl := rays.single nu nu'
  obtain rfl := rays.single nw nw'
  obtain rfl := p.single ho sum sum'
  obtain rfl := p.single ho total total'
  obtain rfl := certificate_unique inv inv'
  rfl

theorem finite_lift (h : Three Q e f i) (hu : PointRapid Q e f i U)
    (hv : PointRapid Q e f i V) (n : Nat) :
    ∃ s, FiniteLift Q e f i U V n s := by
  refine finite_witnesses (fun k a => SampleValues.Valid Q e f i (U k) (V k) a) ?_ n
  intro k
  obtain ⟨w,l,r,a,b,j,z,y,sample,pos,cert⟩ := sample_at h hu hv k
  exact ⟨⟨w,l,r,a,b,j,z,y⟩,sample,pos,cert⟩

theorem finite_agree (h : Three Q e f i) {s t : Nat → SampleValues X}
    (a : FiniteLift Q e f i U V m s) (b : FiniteLift Q e f i U V n t)
    (km : k < m) (kn : k < n) : s k=t k :=
  sample_single h (a k km) (b k kn)

theorem finite_extend (h : Three Q e f i) (hu : PointRapid Q e f i U)
    (hv : PointRapid Q e f i V) {s : Nat → SampleValues X}
    (a : FiniteLift Q e f i U V m s) (le : m ≤ n) :
    ∃ t, FiniteLift Q e f i U V n t ∧ ∀ k, k < m → t k=s k := by
  obtain ⟨t,b⟩ := finite_lift h hu hv n
  exact ⟨t,b,fun _ km => finite_agree h b a (Nat.lt_of_lt_of_le km le) km⟩

theorem family_iff :
    (∃ F : Nat → Nat → SampleValues X, ∀ n, FiniteLift Q e f i U V n (F n)) ↔
    (∃ s : Nat → SampleValues X, ∀ k, SampleValues.Valid Q e f i (U k) (V k) (s k)) := by
  constructor
  · rintro ⟨F,hF⟩
    exact ⟨fun k => F k.succ k,fun k => hF k.succ k (Nat.lt_succ_self k)⟩
  · rintro ⟨s,hs⟩
    exact ⟨fun _ => s,fun _ k _ => hs k⟩

#print axioms SampleValues
#print axioms SampleValues.Valid
#print axioms FiniteLift
#print axioms sample_single
#print axioms finite_lift
#print axioms finite_agree
#print axioms finite_extend
#print axioms family_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile
