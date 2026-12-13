import NativeCodeSolution

/-! An exact comparison carries the two input sites and keeps each
output label fixed. Raw edge tests then transport even for arbitrary
maps. Realization identifies the decoded edges with incidence, and
surjectivity alone suffices for preservation of the unique origin.
Conversely, a pairing action preserves every signed observation below
by keeping all intermediate scalar witnesses unchanged. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin KernelGraph)
variable {X V : Type} {Q S : X → X → Prop} {e f i o x y u v : X} {g : X → X}
variable {K : X → X → X → Prop} {M : X → X → V → V → Prop}

def KernelFixed (K : X → X → X → Prop) (g : X → X) :=
  ∀ x y z, K x y z ↔ K (g x) (g y) z

def MeasuresFixed (M : X → X → V → V → Prop) (g : X → X) :=
  ∀ x y q t, M x y q t ↔ M (g x) (g y) q t

theorem KernelFixed.edges (fix : KernelFixed K g) (x y : X) :
    KernelEdges K x y ↔ KernelEdges K (g x) (g y) :=
  exists_congr fun z => exists_congr fun _ => and_congr (fix x y z) Iff.rfl

theorem MeasuresFixed.edges (fix : MeasuresFixed M g) (x y : X) :
    MeasuredEdges M x y ↔ MeasuredEdges M (g x) (g y) :=
  exists_congr fun q => exists_congr fun t => exists_congr fun a =>
    and_congr (fix x y q t) (fix x x t a)

theorem MeasuresFixed.quadrance (fix : MeasuresFixed M g) (x y : X) :
    ByQuadrance M x y ↔ ByQuadrance M (g x) (g y) :=
  exists_congr fun q => exists_congr fun t => exists_congr fun a =>
    and_congr (fix x y q t) (fix x x a q)

theorem MeasuresFixed.agreement (fix : MeasuresFixed M g) (x y : X) :
    ByAgreement M x y ↔ ByAgreement M (g x) (g y) :=
  exists_congr fun q => exists_congr fun t => exists_congr fun a =>
    and_congr (fix x y q t) (fix x x q a)

private theorem origin_fixed (h : Three Q e f i)
    (respects : ∀ x y, Q x y ↔ Q (g x) (g y))
    (onto : ∀ y, ∃ x, g x=y) (ho : Origin Q o) : g o=o := by
  apply h.ground.2.moves.zero_unique _ ho
  intro y
  obtain ⟨x,rfl⟩ := onto y
  exact fun edge => ho x ((respects o x).mpr edge)

theorem RealizesKernel.respects (h : RealizesKernel Q e f i K) (fix : KernelFixed K g)
    (x y : X) : Q x y ↔ Q (g x) (g y) :=
  (h.read.incidence x y).trans ((fix.edges x y).trans (h.read.incidence _ _).symm)

def RealizesKernel.relabel (h : RealizesKernel Q e f i K) (fix : KernelFixed K g)
    (inj : ∀ {x y}, g x=g y → x=y) (onto : ∀ y, ∃ x, g x=y) : Relabel Q Q :=
  ⟨g,inj,onto,h.respects fix⟩

theorem RealizesKernel.fixes_origin (h : RealizesKernel Q e f i K) (fix : KernelFixed K g)
    (onto : ∀ y, ∃ x, g x=y) (ho : Origin Q o) : g o=o :=
  origin_fixed h.1 (h.respects fix) onto ho

section
variable {T : X → X → X → X → Prop}

theorem RealizesMeasures.respects (h : RealizesMeasures Q e f i T) (all : AllDiagonals T)
    (fix : MeasuresFixed T g) (x y : X) : Q x y ↔ Q (g x) (g y) :=
  ((h.read all).incidence x y).trans ((fix.edges x y).trans ((h.read all).incidence _ _).symm)

def RealizesMeasures.relabel (h : RealizesMeasures Q e f i T) (all : AllDiagonals T)
    (fix : MeasuresFixed T g) (inj : ∀ {x y}, g x=g y → x=y)
    (onto : ∀ y, ∃ x, g x=y) : Relabel Q Q :=
  ⟨g,inj,onto,h.respects all fix⟩

theorem RealizesMeasures.fixes_origin (h : RealizesMeasures Q e f i T)
    (all : AllDiagonals T) (fix : MeasuresFixed T g)
    (onto : ∀ y, ∃ x, g x=y) (ho : Origin Q o) : g o=o :=
  origin_fixed h.1 (h.respects all fix) onto ho

end

namespace PairAction
variable (d : PairAction Q e f S) (sx : S x u) (sy : S y v)
include d sx sy

theorem kernel (sign : Bool) (z : X) :
    KernelGraph Q e f sign x y z ↔ KernelGraph Q e f sign u v z :=
  exists_congr fun a => exists_congr fun _ => and_congr (d.pairing sx sy a) Iff.rfl

theorem signed (sign : Bool) (z : X) :
    SignedForm Q e f sign x y z ↔ SignedForm Q e f sign u v z :=
  exists_congr fun a => and_congr (d.pairing sx sy a) Iff.rfl

theorem denominator (sign : Bool) (z : X) :
    Denominator Q e f sign x y z ↔ Denominator Q e f sign u v z :=
  exists_congr fun a => and_congr (d.signed sx sx sign a)
    (exists_congr fun b => and_congr (d.signed sy sy sign b) Iff.rfl)

theorem domain (sign : Bool) : MetricDomain Q e f sign x y ↔ MetricDomain Q e f sign u v :=
  exists_congr fun z => and_congr (d.denominator sx sy sign z) Iff.rfl

theorem metric (sign : Bool) (q t : X) :
    Metric Q e f sign x y q t ↔ Metric Q e f sign u v q t :=
  exists_congr fun z => and_congr (d.denominator sx sy sign z)
    (exists_congr fun _ => and_congr Iff.rfl
      (exists_congr fun a => and_congr (d.signed sx sy sign a) Iff.rfl))

theorem quadrance (sign : Bool) (q : X) :
    Quadrance Q e f sign x y q ↔ Quadrance Q e f sign u v q :=
  exists_congr fun t => d.metric sx sy sign q t

theorem spread (sign : Bool) (t : X) :
    Spread Q e f sign x y t ↔ Spread Q e f sign u v t :=
  exists_congr fun q => d.metric sx sy sign q t

#print axioms kernel
#print axioms signed
#print axioms denominator
#print axioms domain
#print axioms metric
#print axioms quadrance
#print axioms spread
end PairAction

#print axioms KernelFixed.edges
#print axioms MeasuresFixed.edges
#print axioms MeasuresFixed.quadrance
#print axioms MeasuresFixed.agreement
#print axioms RealizesKernel.respects
#print axioms RealizesKernel.relabel
#print axioms RealizesKernel.fixes_origin
#print axioms RealizesMeasures.respects
#print axioms RealizesMeasures.relabel
#print axioms RealizesMeasures.fixes_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile
