import NativeIntrinsicBitsTruth

/-! Subtracting a strip bit from the unit exchanges the two marked points.
Every output below lies in the original carrier. The laws compare entire
output relations, so they require no choice of representatives. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

def StripComplement (Q : X → X → Prop) (e f x y : X) :=
  StripBit Q e f x ∧ StripDifference Q e f e x y

def StripBitValue (Q : X → X → Prop) (e f : X) (V : X → Prop) :=
  ∃ y, StripBit Q e f y ∧ ∀ z, V z ↔ z=y

def BitAlgebra (Q : X → X → Prop) (e f : X) :=
  (∀ x, StripBit Q e f x → StripBitValue Q e f (StripComplement Q e f x)) ∧
  (∀ x y, StripBit Q e f x → StripBit Q e f y →
    StripBitValue Q e f (StripBoth Q e f x y) ∧ StripBitValue Q e f (StripEither Q e f x y)) ∧
  (∀ x y, StripComplement Q e f x y → ∀ z,
    (StripComplement Q e f y z ↔ z=x) ∧ (StripBoth Q e f x y z ↔ Origin Q z) ∧
    (StripEither Q e f x y z ↔ z=e)) ∧
  (∀ x y a b, StripComplement Q e f x a → StripComplement Q e f y b → ∀ z,
    ((∃ u, StripBoth Q e f x y u ∧ StripComplement Q e f u z) ↔ StripEither Q e f a b z) ∧
    ((∃ u, StripEither Q e f x y u ∧ StripComplement Q e f u z) ↔ StripBoth Q e f a b z)) ∧
  (∀ x y z u v w, StripEither Q e f y z u → StripBoth Q e f x y v → StripBoth Q e f x z w →
    ∀ r, StripBoth Q e f x u r ↔ StripEither Q e f v w r) ∧
  ∀ x y z u v w, StripBoth Q e f y z u → StripEither Q e f x y v → StripEither Q e f x z w →
    ∀ r, StripEither Q e f x u r ↔ StripBoth Q e f v w r

theorem strip_algebra (t : StripTruth Q e f o) (p : Spine Q e f o)
    (h : ShearArithmetic Q e f) : BitAlgebra Q e f := by
  have bo := (t.2.1 o).mpr (.inl rfl)
  have be := (t.2.1 e).mpr (.inr rfl)
  have ops := Seed.moves p.incidence p.moves
  have eo := ops.plus_zero (.inl rfl) p.origin
  have sub {x y : X} (bx : StripBit Q e f x) (s : Plus Q e f x y e) (z : X) :
      StripComplement Q e f x z ↔ z=y :=
    ⟨fun g => ops.cancel p.origin ((h.minus e x z).mp g.2) s,
      fun eq => ⟨bx,(h.minus e x z).mpr (eq.symm ▸ s)⟩⟩
  have co := sub bo (ops.commute p.origin eo)
  have ce := sub be eo
  have unary (x : X) (bx : StripBit Q e f x) : StripBitValue Q e f (StripComplement Q e f x) := by
    rcases (t.2.1 x).mp bx with rfl | rfl
    · exact ⟨_,be,co⟩
    exact ⟨_,bo,ce⟩
  have row {x : X} (bx : StripBit Q e f x) (z : X) :
      (StripBoth Q e f o x z ↔ z=o) ∧ (StripEither Q e f o x z ↔ z=x) ∧
      (StripBoth Q e f e x z ↔ z=x) ∧ (StripEither Q e f e x z ↔ z=e) := by
    rcases (t.2.1 x).mp bx with rfl | rfl
    · exact ⟨(t.2.2 z).1.1,(t.2.2 z).1.2,(t.2.2 z).2.2.1⟩
    exact ⟨(t.2.2 z).2.1.1,(t.2.2 z).2.1.2,(t.2.2 z).2.2.2⟩
  have binary (x y : X) (bx : StripBit Q e f x) (by' : StripBit Q e f y) :
      StripBitValue Q e f (StripBoth Q e f x y) ∧ StripBitValue Q e f (StripEither Q e f x y) := by
    rcases (t.2.1 x).mp bx with rfl | rfl
    · exact ⟨⟨_,bo,fun z => (row by' z).1⟩,⟨_,by',fun z => (row by' z).2.1⟩⟩
    exact ⟨⟨_,by',fun z => (row by' z).2.2.1⟩,⟨_,be,fun z => (row by' z).2.2.2⟩⟩
  have output {V : X → Prop} {x : X} (v : StripBitValue Q e f V) (g : V x) :
      StripBit Q e f x ∧ ∀ z, V z ↔ z=x := by
    obtain ⟨a,ba,va⟩ := v
    obtain rfl := (va x).mp g
    exact ⟨ba,va⟩
  refine ⟨unary,binary,?_,?_,?_,?_⟩
  · intro x y g z
    have zero : z=o ↔ Origin Q z := ⟨fun eq => eq.symm ▸ p.origin,p.pin⟩
    rcases (t.2.1 x).mp g.1 with rfl | rfl
    · obtain rfl := (co y).mp g
      exact ⟨ce z,((row be z).1).trans zero,(row be z).2.1⟩
    obtain rfl := (ce y).mp g
    exact ⟨co z,((row bo z).2.2.1).trans zero,(row bo z).2.2.2⟩
  · intro x y a b xa yb z
    obtain ⟨bb,cy⟩ := output (unary y yb.1) yb
    have compose {V : X → Prop} {u : X} (v : ∀ w, V w ↔ w=u) :
        (∃ w, V w ∧ StripComplement Q e f w z) ↔ StripComplement Q e f u z := by
      constructor
      · rintro ⟨w,g,c⟩
        exact (v w).mp g ▸ c
      exact fun c => ⟨u,(v u).mpr rfl,c⟩
    rcases (t.2.1 x).mp xa.1 with rfl | rfl
    · obtain rfl := (co a).mp xa
      exact ⟨(compose (fun w => (row yb.1 w).1)).trans ((co z).trans (row bb z).2.2.2.symm),
        (compose (fun w => (row yb.1 w).2.1)).trans ((cy z).trans (row bb z).2.2.1.symm)⟩
    obtain rfl := (ce a).mp xa
    exact ⟨(compose (fun w => (row yb.1 w).2.2.1)).trans ((cy z).trans (row bb z).2.1.symm),
      (compose (fun w => (row yb.1 w).2.2.2)).trans ((ce z).trans (row bb z).1.symm)⟩
  · intro x y z u v w yz xy xz r
    obtain ⟨bu,join⟩ := output (binary y z yz.1 yz.2.1).2 yz
    rcases (t.2.1 x).mp xy.1 with rfl | rfl
    · obtain rfl := (row yz.1 v).1.mp xy
      obtain rfl := (row yz.2.1 w).1.mp xz
      exact (row bu r).1.trans (row bo r).2.1.symm
    obtain rfl := (row yz.1 v).2.2.1.mp xy
    obtain rfl := (row yz.2.1 w).2.2.1.mp xz
    exact (row bu r).2.2.1.trans (join r).symm
  intro x y z u v w yz xy xz r
  obtain ⟨bu,meet⟩ := output (binary y z yz.1 yz.2.1).1 yz
  rcases (t.2.1 x).mp xy.1 with rfl | rfl
  · obtain rfl := (row yz.1 v).2.1.mp xy
    obtain rfl := (row yz.2.1 w).2.1.mp xz
    exact (row bu r).2.1.trans (meet r).symm
  obtain rfl := (row yz.1 v).2.2.2.mp xy
  obtain rfl := (row yz.2.1 w).2.2.2.mp xz
  exact (row bu r).2.2.2.trans (row be r).2.2.1.symm

#print axioms StripComplement
#print axioms StripBitValue
#print axioms BitAlgebra
#print axioms strip_algebra
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
