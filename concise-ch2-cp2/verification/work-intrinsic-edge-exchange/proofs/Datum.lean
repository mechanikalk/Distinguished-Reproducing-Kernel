/-!
The simultaneous conditions and the equivalence in EdgeTest.criterion.
Only Init is imported implicitly. The checker compares the statement
and each project declaration it uses with the proof exports.
-/
set_option genInjectivity false
set_option autoImplicit false

namespace Concise
universe u
variable {X : Type} {Y : Sort u}

namespace NativeIncidencePlane

def Origin (P : X → X → Prop) (x : X) : Prop := ∀ y, ¬ P x y

def Radial (P : X → X → Prop) (x y : X) : Prop :=
  x=y ∨ ¬ ∃ z, P x z ∧ P y z

def Same (P : X → X → Prop) (e x y : X) : Prop :=
  ∀ w, Radial P e w → (P x w ↔ P y w)

def Corner (P : X → X → Prop) (e f d : X) : Prop :=
  Same P e e d ∧ Same P f f d

def Grid (P : X → X → Prop) (e f a b z : X) : Prop :=
  Radial P e a ∧ Radial P e b ∧ Same P e a z ∧
    ∃ d w, Corner P e f d ∧ Radial P d w ∧ Same P e b w ∧ Same P f z w

end NativeIncidencePlane

namespace NativeIncidenceDiagram.LocalBook
open NativeIncidencePlane

def SameRow (Q : X → X → Prop) (x y : X) := ∀ z, Q x z ↔ Q y z

namespace Profile

def ConstantRow (K : X → X → X → Prop) (x z : X) := ∀ y, K x y z

structure Dilation (Q T : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, T x y
  ray : ∀ {x y}, T x y → Radial Q x y
  compatible : ∀ {k x y u v}, ¬ Origin Q k → Same Q k x y → T x u → T y v → Same Q k u v

def KeepsLabels (K : X → X → X → Prop) (S : X → X → Prop) :=
  ∀ {x y u v}, S x u → S y v → ∀ z, K x y z ↔ K u v z

def KernelEdges (K : X → X → X → Prop) (x y : X) :=
  ∃ z w, K x y z ∧ ConstantRow K z w

structure ProbeSum (Q : X → X → Prop) (T : X → X → X → Prop) : Prop where
  total : ∀ x y, ∃ z, T x y z
  zero : ∀ {o}, Origin Q o → ∀ x, T o x x ∧ T x o x
  compatible : ∀ {k x u y v z w}, ¬ Origin Q k → Same Q k x u → Same Q k y v →
    T x y z → T u v w → Same Q k z w

def IntrinsicSum (Q : X → X → Prop) (x y z : X) :=
  ∃ T, ProbeSum Q T ∧ T x y z

def ProjectivePlus (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧ IntrinsicSum Q x y z

def ProjectiveTimes (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧
  ∃ T, Dilation Q T ∧ T e x ∧ T y z

namespace Seed

def Agree (K L : X → X → X → Prop) := ∀ x y z, K x y z ↔ L x y z

inductive Expr where
  | zero
  | unit
  | imag
  | shift (a b : Expr)

def Mate (Q : X → X → Prop) (e x y : X) :=
  Radial Q e x ∧ Radial Q e y ∧ ((Origin Q x ∧ Origin Q y) ∨ Q x y)

end Seed

namespace Generation

structure Parallel (Q M : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, M x y
  onto : ∀ y, ∃ x, M x y
  compare : ∀ {k x y u v}, ¬ Origin Q k → M x u → M y v →
    (Same Q k x y ↔ Same Q k u v)

structure Slide (Q : X → X → Prop) (k : X) (M : X → X → Prop) : Prop
    extends Parallel Q M where
  along : ∀ {x y}, M x y → Same Q k x y

end Generation

namespace OrbitPlane

def Aligned (Q : X → X → Prop) (x y : X) :=
  ∃ z, Radial Q x z ∧ SameRow Q z y

def Transport (K : X → X → X → Prop) (S : X → X → Prop) :=
  (∀ x, ∃ u, S x u) ∧ (∀ u, ∃ x, S x u) ∧ KeepsLabels K S

end OrbitPlane

namespace Projective

abbrev plus := @ProjectivePlus X

def Mark (Q : X → X → Prop) (e x : X) :=
  ∀ S : X → Prop, (∀ o, Origin Q o → S o) →
    (∀ a b, S a → plus Q e a e b → S b) → S x

def RecGraph (Q : X → X → Prop) (e : X) (init : Y) (step : X → Y → Y → Prop)
    (x : X) (a : Y) :=
  ∀ R : X → Y → Prop, (∀ o, Origin Q o → R o init) →
    (∀ x y a b, R x a → plus Q e x e y → step x a b → R y b) → R x a

def minus (Q : X → X → Prop) (e x y z : X) := plus Q e y z x

def opposite (Q : X → X → Prop) (e x y : X) :=
  ∃ o, Origin Q o ∧ plus Q e x y o

abbrev times := @ProjectiveTimes X

def inverse (Q : X → X → Prop) (e x y : X) := times Q e x y e

def star (Q : X → X → Prop) (e x y : X) :=
  Radial Q e x ∧ Radial Q e y ∧ ∀ w, Radial Q e w →
    (Q w x ↔ ∃ c, times Q e w y c ∧ opposite Q e e c)

end Projective
open Projective Seed Generation

namespace Flow

def Later (Q : X → X → Prop) (e j r : X) :=
  ∃ k, Projective.Mark Q e k ∧ Projective.plus Q e j k r

def Positive (Q : X → X → Prop) (e r : X) :=
  ∃ d a, (Mark Q e d ∧ ¬ Origin Q d) ∧ (Mark Q e a ∧ ¬ Origin Q a) ∧ times Q e d r a

def SquareNorm (Q : X → X → Prop) (e x a : X) :=
  ∃ t, star Q e x t ∧ times Q e t x a

def Ball (Q : X → X → Prop) (e x y r : X) :=
  x=y ∨ ∃ d a w b, minus Q e x y d ∧ SquareNorm Q e d a ∧
    SquareNorm Q e w b ∧ plus Q e a b r

def Near (Q : X → X → Prop) (e x y j : X) :=
  ∃ d a b r, minus Q e x y d ∧ SquareNorm Q e d a ∧
    times Q e a j b ∧ Positive Q e r ∧ plus Q e b r e

def FastGraph (Q : X → X → Prop) (e : X) (U : X → X → Prop) :=
  ∀ j r s, Mark Q e j → Mark Q e r → Mark Q e s → Later Q e j r → Later Q e j s →
    ∀ x y, U r x → U s y → ∀ k, plus Q e j e k → Near Q e x y k

end Flow

namespace Seed

def Shift (Q : X → X → Prop) (e x y z : X) :=
  ∃ k, Mate Q e y k ∧ Projective.plus Q e x k z

def Expr.Value (Q : X → X → Prop) (e i : X) (t : Expr) (x : X) : Prop :=
  Expr.rec (motive:=fun _ => X → Prop) (Origin Q) (fun v => v=e) (fun v => v=i)
    (fun _ _ A B z => ∃ a b, A a ∧ B b ∧ Shift Q e a b z) t x

end Seed

namespace Flow

def Printed (Q : X → X → Prop) (e i : X) (U : X → X → Prop) :=
  ∃ (Y : Type) (z : Y) (next : Y → Y) (read : Y → Expr),
    ∀ j x, U j x ↔ ∃ y, Projective.RecGraph Q e z (fun _ a b => next a=b) j y ∧
      (read y).Value Q e i x

end Flow

namespace Continuity

def Radius (Q : X → X → Prop) (e j a : X) :=
  ∃ k, Projective.plus Q e j e k ∧ Projective.inverse Q e k a

open Flow (Ball)

def Generator (Q : X → X → Prop) (e j : X) :=
  ∃ x z d y a, Projective.star Q e x z ∧ x≠z ∧ Projective.minus Q e x z d ∧
    Projective.star Q e y y ∧ Flow.SquareNorm Q e d a ∧ Flow.SquareNorm Q e y a ∧
    Projective.times Q e y j d

def Intersects (Q : X → X → Prop) (e : X) (U : X → X → Prop) (x : X) :=
  ∀ j, Mark Q e j → ∀ u, U j u →
    ∃ a v, Radius Q e j a ∧ Ball Q e u v a ∧ Ball Q e v x a

end Continuity

namespace Basis

def Still (Q : X → X → Prop) (e o j x : X) := Mark Q e j ∧ x=o

end Basis

namespace OrbitPlane.Polar

def Adjoint (Q : X → X → Prop) (e f x z : X) :=
  Radial Q e z ∧ ∃ k, Grid Q e f e x k ∧ Same Q k z f

def Twin (Q : X → X → Prop) (e f x y : X) :=
  ∃ a b c d, Grid Q e f a b x ∧ Grid Q e f c d y ∧ Adjoint Q e f a c ∧ Adjoint Q e f b d

structure Flag (Q : X → X → Prop) (e f : X) where
  point : X
  partner : X
  matchPoint : Twin Q e f point partner

end OrbitPlane.Polar

namespace OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

def CoLabel (K : X → X → X → Prop) (x y : X) :=
  ∀ a b, K a b x ↔ K a b y

def Finished (Q : X → X → Prop) (G : (X → X → Prop) → Prop) :=
  ∀ D, G D → ∀ x y, D x y → SameRow Q x y ∧ ¬ x≠y

def LabelOrbit (K : X → X → X → Prop) (e x : X) :=
  ∃ D, Transport K D ∧ D e x

def LabelUse (K : X → X → X → Prop) (x : X) := ∃ a b, K a b x

def LineMotion (Q T : X → X → Prop) :=
  (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧
    ∀ {x y}, T x y → ∀ k, Aligned Q k x ↔ Aligned Q k y

def Links (K : X → X → X → Prop) (x y : X) := KernelEdges K x y ∨ KernelEdges K y x

/- Paired motions preserve alignment and every comparison label in both orders. -/
def LinkedPair (K : X → X → X → Prop) (M N : X → X → Prop) :=
  LineMotion (Links K) M ∧ LineMotion (Links K) N ∧
    ∀ {x y u v}, M x u → N y v → ∀ z, (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z)

def Partner (K : X → X → X → Prop) (x y : X) := ∃ M N, LinkedPair K M N ∧ M x y

def AxisOrbit (K : X → X → X → Prop) (e o : X) :=
  (∀ a, Aligned (Links K) e a → a=o ∨ Partner K e a) ∧
  ∀ a b, Partner K e a → Partner K e b → Radial (Links K) a b

def Orient (K : X → X → X → Prop) (e : X) :=
  ∀ x, ∃ y, LabelOrbit K x y ∧ Aligned (Links K) e y

def StableSwap (K : X → X → X → Prop) (e f : X) :=
  ∃ D, Transport K D ∧ D e f ∧ D f e ∧
    ∀ k j x y, ¬ Origin (Links K) k → D k j → SameRow (Links K) k j →
      Partner K k x → D x y → SameRow (Links K) x y

def Trial (K : X → X → X → Prop) (e f o : X) :=
  ConstantRow K o e ∧ Origin (Links K) o ∧ AxisOrbit K e o ∧ Orient K e ∧ StableSwap K e f

def QuietAt (Q : X → X → Prop) (x : X) (D : X → X → Prop) :=
  ∀ u v, D u v → Same Q x u v

def Remain (Q : X → X → Prop) (G : (X → X → Prop) → Prop) (x : X) (D : X → X → Prop) :=
  G D ∧ QuietAt Q x D

structure RespectsPencils (Q D : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, D x y
  keep : ∀ {k x y u v}, ¬ Origin Q k → Same Q k x y → D x u → D y v → Same Q k u v

structure AlongPencil (Q : X → X → Prop) (f : X) (D : X → X → Prop) : Prop
    extends RespectsPencils Q D where
  stays : ∀ {x y}, D x y → Same Q f x y

def PointShift (Q : X → X → Prop) (o a x y : X) :=
  ∃ k M, ¬ Origin Q k ∧ AlongPencil Q k M ∧ M o a ∧ M x y

def JointColumn (K : X → X → X → Prop) (o x y u : X) :=
  ∃ w, (w=o ∨ Partner K y w) ∧ PointShift (Links K) o x w u

def JointStable (K : X → X → X → Prop) (o : X) (S : X → X → Prop) :=
  (∀ x y u, JointColumn K o x y u → S x y → S u y) ∧
  (∀ x y v, JointColumn K o y x v → S x y → S x v) ∧ ∀ x y, S x x → S y y

def JointPath (K : X → X → X → Prop) (o x y u v : X) :=
  ∀ S, JointStable K o S → S x y → S u v

def JointPanel (K : X → X → X → Prop) (e f o a b c d : X) :=
  let Q := Links K
  ∃ x y u v, Grid Q e f a o x ∧ Grid Q e f o b y ∧ Grid Q e f c o u ∧ Grid Q e f o d v ∧
    JointPath K o x y u v

def JointTrack (K : X → X → X → Prop) (e f o b h z t : X) :=
  ∀ P : X → X → Prop, P e e →
    (∀ x y u v, P x y → JointPanel K e f o x b u e → JointPanel K e f o y h v e → P u v) →
    P z t

def Role (K : X → X → X → Prop) (x y : X) :=
  x=y ∨ LabelUse K x ∧ CoLabel K x y

def SymmetryPairing (K : X → X → X → Prop) (e x y z : X) :=
  Radial (Links K) e z ∧ ∀ M N t u, LinkedPair K M N → M e t → M y u →
    (Links K x u ↔ Links K z t)

def Address (K : X → X → X → Prop) (e x : X) := ∃ a, SymmetryPairing K e x e a

def JointEntry (K : X → X → X → Prop) (e f o x y b : X) :=
  ∃ a M, SymmetryPairing K e x y a ∧ Slide (Links K) f M ∧ M o e ∧ M a b

def SymmetryProduct (K : X → X → X → Prop) (e o x y z : X) :=
  Radial (Links K) e y ∧
    ((x=o ∧ z=o) ∨ ∃ M N, LinkedPair K M N ∧ M e x ∧ M y z)

def JointProjection (K : X → X → X → Prop) (e f o x y u v : X) :=
  ∃ a b c, JointEntry K e f o x y a ∧ JointEntry K e f o y y b ∧
    SymmetryProduct K e o a u c ∧ SymmetryProduct K e o b v c

def RoundTrip (K : X → X → X → Prop) (e f o x y u z : X) :=
  ∃ v, JointProjection K e f o x y u v ∧ JointProjection K e f o y x v z

def Turn (Q D : X → X → Prop) :=
  Generation.Parallel Q D ∧ (∃ o, Origin Q o ∧ D o o) ∧
  (∀ x y z, D x y → D y z → SameRow Q x z) ∧
  ¬ (∀ x y, D x y → SameRow Q x y)

def HalfTurn (Q : X → X → Prop) (x y : X) :=
  ∃ D, Turn Q D ∧ D x y

def Reversible (Q : X → X → Prop) (G : (X → X → Prop) → Prop) (y : X) :=
  ∃ D z, G D ∧ D y z ∧ HalfTurn Q y z

def Scan (Q : X → X → Prop) (K : X → X → X → Prop)
    (A : X → X → X → X → Prop) (e o t : X) (F : (X → X → Prop) → Prop) (x u : X) :=
  ∀ P : ((X → X → Prop) → Prop) → X → X → Prop, P (Transport K) o t →
    (∀ H a b y v, P H a b → LabelOrbit K e y → Reversible Q H y → A a y b v →
      P (Remain Q H y) y v) → P F x u

def JointStop (K : X → X → X → Prop) (e f o t : X) :=
  ∃ u F x, Scan (Links K) K (RoundTrip K e f o) e o t F x u ∧
    Finished (Links K) F ∧ SameRow (Links K) u e

def JointRead (K : X → X → X → Prop) (e f o x y z : X) :=
  Address K e x ∧ Address K e y ∧
  ∃ h t b, JointEntry K e f o e e h ∧ JointStop K e f o t ∧
    JointEntry K e f o x y b ∧ JointTrack K e f o b h z t

def Variation (K : X → X → X → Prop) (e f x y : X) :=
  Role K x y ∨ (Same (Links K) e x y ∧ Same (Links K) f x y)

def ChainAt (K : X → X → X → Prop) (e f x u : X) :=
  ∀ P : X → Prop, (∀ a b, Variation K e f a b → P a → P b) → P x → P u

def SaturatedRead (K : X → X → X → Prop) (e f : X) (L : X → X → X → Prop) (x y z : X) :=
  ∃ u v, ChainAt K e f x u ∧ ChainAt K e f y v ∧ L u v z

def ReturnsAt (K : X → X → X → Prop) (e f o : X) :=
  Trial K e f o ∧ Agree K (SaturatedRead K e f (JointRead K e f o))

def OrbitEquation (K : X → X → X → Prop) (e f o : X) :=
  Agree K (SaturatedRead K e f (JointRead K e f o))

namespace MotionTest

def Fits (Q : X → X → Prop) (e : X) (U : X → X → Prop) (x j : X) :=
  ∀ u, U j u → ∃ a v, Continuity.Radius Q e j a ∧
    Flow.Ball Q e u v a ∧ Flow.Ball Q e v x a

def Pass (K : X → X → X → Prop) (e : X) (U : X → X → Prop) (c k : X)
    (M N : X → X → Prop) :=
  let P := Links K
  LinkedPair K M N ∧
    ∃ z a, M e a ∧ Projective.plus P e c z a ∧
      ∀ j, Projective.Mark P e j → Flow.Later P e j k → Fits P e U z j

def Left (K : X → X → X → Prop) (e : X) (U : X → X → Prop) (c x u : X) :=
  ∀ k, Projective.Mark (Links K) e k → ∃ M N, Pass K e U c k M N ∧ M x u

def Right (K : X → X → X → Prop) (e : X) (U : X → X → Prop) (c x u : X) :=
  ∀ k, Projective.Mark (Links K) e k → ∃ M N, Pass K e U c k M N ∧ N x u

end MotionTest
open MotionTest

namespace ExtensionTest

def Redo (K : X → X → X → Prop) (e : X) (U : X → X → Prop) (x y z : X) :=
  ∃ c a b, Left K e U c x a ∧ Right K e U c y b ∧ K a b z

end ExtensionTest
open ExtensionTest Flow Continuity

namespace ContactsTest

def PairedLive (Q : X → X → Prop) (e f : X) (U : X → X → Prop) :=
  ∃ (Z : Type) (init : Z) (next : Z → Z) (emit : Z → Flag Q e f),
    ∀ n, Mark Q e n → ∀ x, U n x ↔
      ∃ z, Projective.RecGraph Q e init (fun _ a b => next a=b) n z ∧ (emit z).point=x

end ContactsTest

namespace Fibres
open ContactsTest

def PairedRun (Q : X → X → Prop) (e f : X) (U : X → X → Prop) :=
  ∃ i, Generator Q e i ∧ Printed Q e i U ∧ FastGraph Q e U ∧ PairedLive Q e f U

def Meets (Q : X → X → Prop) (e f : X) :=
  (∀ U, PairedRun Q e f U → ∃ x, Intersects Q e U x) ∧
  (∀ x y, Radial Q e x → Radial Q e y → Q x y →
    (∃ U, PairedRun Q e f U ∧ Intersects Q e U x) ∨
    (∃ U, PairedRun Q e f U ∧ Intersects Q e U y)) ∧
  ∀ z, Intersects Q e (Basis.Still Q e e) z → z=e

end Fibres

namespace Driven

def Script (Q : X → X → Prop) (e : X) (U : X → X → Prop) :=
  (∃ i j, Projective.star Q e i j ∧ Q i j ∧ Flow.Printed Q e i U) ∧ Flow.FastGraph Q e U

end Driven

def Carries (D : X → X → Prop) (K L : X → X → X → Prop) :=
  ∀ {x y z u v w}, D x u → D y v → D z w → (K x y z ↔ L u v w)

def Covers (D : X → X → Prop) := (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y)

def Corresponds (D : X → X → Prop) (K L : X → X → X → Prop) := Covers D ∧ Carries D K L

namespace EdgeTest
open Driven

def ReflectsAt (K : X → X → X → Prop) (e f x y : X) :=
  ∀ M N u v, LinkedPair K M N → M e u → M f v →
    (Links K x u ↔ Links K y v) ∧ (Links K y u ↔ Links K x v)

def LocalEdges (K : X → X → X → Prop) (e f : X) :=
  ∀ x z, Links K x z →
    ∃ y w, ReflectsAt K e f x y ∧ ReflectsAt K e f z w ∧ Links K y w

def Movable (K : X → X → X → Prop) (e : X) (U : X → X → Prop) :=
  Script (Links K) e U ∧
  ∃ (Z : Type) (init : Z) (next : Z → Z) (emit : Z → X),
    (∀ z, Radial (Links K) e (emit z)) ∧
    (∀ D, Corresponds D K K → ∃ send : Z → X, ∀ z, D (emit z) (send z)) ∧
    ∀ n, Mark (Links K) e n → ∀ x, U n x ↔
      ∃ z, Projective.RecGraph (Links K) e init (fun _ a b => next a=b) n z ∧ emit z=x

def Report (K : X → X → X → Prop) (e o v : X) :=
  ∃ U, Movable K e U ∧
    (∃ a b, Left K e U o e a ∧ Partner K e b ∧ Links K a b) ∧
    ∀ a b, Left K e U o e a → Partner K e b → Links K a b → a=v ∨ b=v ∨ v=o

def Reports (K : X → X → X → Prop) (e o : X) :=
  ∀ x, ∃ v D, Transport K D ∧ D x v ∧ (Aligned (Links K) e x → v=x) ∧ Report K e o v

def VisibleMotion (S : X → X → X → Prop) :=
  ∃ D, Corresponds D S S ∧ ∃ x y a b, D x y ∧ S x a b ∧ ¬ S y a b

def EdgeDatum (K : X → X → X → Prop) (e f o : X) :=
  Reports K e o ∧ LocalEdges K e f ∧ OrbitEquation K e f o ∧
  ∀ U, Script (Links K) e U → VisibleMotion (Redo K e U)

end NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EdgeTest
end Concise

open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
def CriterionStatement : Prop :=
  ∀ {X : Type} {e f o : X} (K : X → X → X → Prop),
    EdgeTest.EdgeDatum K e f o ↔ ReturnsAt K e f o ∧ Fibres.Meets (Links K) e f ∧
      ∀ U, Driven.Script (Links K) e U → Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K (ExtensionTest.Redo K e U)
