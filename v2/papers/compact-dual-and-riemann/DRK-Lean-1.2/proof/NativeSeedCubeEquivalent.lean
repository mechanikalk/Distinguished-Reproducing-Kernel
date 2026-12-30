set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

/-! ## ReturnStages -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
variable {X : Type} {K : X → X → X → Prop}
variable {x y z : X}
variable {S : X → Prop}

/-- Keep the available points and include every output on old inputs. -/
def Step (K : X → X → X → Prop) (S : X → Prop) (z : X) :=
  S z ∨ ∃ x y, S x ∧ S y ∧ K x y z

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range

/-! ## RangeRows -/
section
variable {X : Type} {K : X → X → X → Prop}
variable {x y a b u v : X}
open Growth

/-- Compare two rows using only five entries of the ternary relation.
    The witnesses can change direction while keeping each diagonal fixed. -/
def Precedes (K : X → X → X → Prop) (x y : X) : Prop :=
  ∃ a b u v, K x x a ∧ K y y b ∧ K u u a ∧ K v v b ∧ K u v a

end

/-! ## RangeFixed -/
section
variable {X : Type} {K : X → X → X → Prop}
variable {x m : X}
open Growth
variable {S : X → Prop}

/-- Include all points below some label in S in the five-entry order. -/
def Hull (K : X → X → X → Prop) (S : X → Prop) (x : X) : Prop :=
  ∃ m, S m ∧ Precedes K x m

/-- Nonempty fixed sets of the update followed by radial closure.
    Equality here and below is pointwise. -/
def Fixed (K : X → X → X → Prop) (S : X → Prop) : Prop :=
  (∃ x, S x) ∧ ∀ x, S x ↔ Hull K (Growth.Step K S) x

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range

/-! ## ReturnOnePaths -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type}
variable {e a b c d z : X}
variable {A B P : X → X → Prop}

/-- The two orders of A and P ∘ B⁻¹ meet at a single name,
    starting at e with the prescribed image a under A. -/
def op_path (P A B : X → X → Prop) (e a : X) :=
  ∃ b c d z, B b e ∧ P b c ∧ A c z ∧ B d a ∧ P d z

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.ContactInput

/-! ## RowObservation -/
section
/-- Read two tables in the same units using only contacts between names.
    The marks, comparison tests and entry names all live on X. -/
def observe {X : Type} (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let blank (x : X) := ∀ t, ¬ Q x t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ t, along k t → (Q x t ↔ Q y t)
  let quiet (k y : X) := ∀ t, along k t → ¬ Q y t
  let step (x y u : X) := ∀ k, quiet k y → same k x u
  let test (B : X → X → Prop) :=
    (∀ x y u, step x y u → B x y → B u y) ∧
    (∀ x y v, step y x v → B x y → B x v) ∧
    ∀ x y, B x x → B y y
  let link (x y u v : X) := ∀ B, test B → B x y → B u v
  let read (T : X → X → Prop) (x z : X) :=
    ∀ k u v, T x u → T k v → link z k u v
  let cycle (Z : X → X → X → X → Prop) (x t : X) :=
    ∃ k i u v, Q i k ∧ Q u k ∧ Z x k i u ∧ Z t k u v ∧ row v i
  let action (Z : X → X → X → X → Prop) (x y v z : X) :=
    ∃ u, Z x y v u ∧ read (Z x y) u z
  let inverse (T : X → X → Prop) (z : X) :=
    (blank z ∧ read T e z) ∨ read T z e
  let allowed (Z : X → X → X → X → Prop) :=
    ∀ o, blank o →
    ((∀ x y v, ∃ u, Z x y v u) ∧
     (∀ k x a y v u b, ¬ blank k → Z x y v u → Z a y v b →
       same k x a → same k u b) ∧
     (∀ y v u, Z o y v u → row u v) ∧
     (∀ x y v k u t, Z x y v u → Z y x k t → (Q u k ↔ Q v t))) ∧
     ∀ n z, cycle Z e n → Z n e e z → blank z
  ∃ Z, allowed Z ∧
    (∀ x y z, K x y z ↔ read (action Z x y) e z) ∧
    (∀ x y z, L x y z ↔ ∃ t, cycle Z x t ∧ inverse (action Z t y) z)

end

/-! ## CoordInput -/
section
def edgeReturn {X : Type} (Q : X → X → Prop) : Prop :=
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ w, along k w → (Q x w ↔ Q y w)
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ∀ {x y}, T x y → ∀ k, along k x ↔ along k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  let turn (D : X → X → Prop) :=
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧ ∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)
  let shift (M : X → X → Prop) :=
    (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧ ∀ {k x y u v}, ¬ (∀ w, ¬ Q k w) →
      M x u → M y v → same k x y → same k u v
  let twice (A : X → X → Prop) (x y : X) := ∃ z, A x z ∧ A z y
  ∃ e o f M p, (∀ x y, Q x y → Q y x) ∧ shift M ∧ M o e ∧
    (∀ t, along e t → ¬ Q f t) ∧ (¬ ∀ t, ¬ Q f t) ∧
    (∀ x u, M x u → (∃ t, along e t ∧ Q u t) ∨ Q x e ∧
      (along e x ∨ ∃ t a V, along f t ∧ Q u t ∧ turn V ∧ V x a ∧ along e a)) ∧
    ∀ a, along e a → row a o ∨
      ∃ H J i, pair H J ∧ H e i ∧ H i a ∧
        ∃ b c d j V W, pair V W ∧ twice J e b ∧ twice H b c ∧
          twice H p d ∧ V b p ∧ V c d ∧ W d j ∧ ¬ row j e

end

/-! ## ReturnRowInput -/
section
def rows {X : Type} (Q : X → X → Prop) : Prop :=
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ w, along k w → (Q x w ↔ Q y w)
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ∀ {x y}, T x y → ∀ k, along k x ↔ along k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  let turn (D : X → X → Prop) :=
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧ ∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)
  let shift (M : X → X → Prop) :=
    (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧ ∀ {k x y u v}, ¬ (∀ w, ¬ Q k w) →
      M x u → M y v → same k x y → same k u v
  let twice (A : X → X → Prop) (x y : X) := ∃ z, A x z ∧ A z y
  ∃ e o f M D P, (∀ x y, Q x y → Q y x) ∧ shift M ∧ M o e ∧
    (∀ t, along e t → ¬ Q f t) ∧ turn D ∧ D f e ∧
    (∀ x u, M x u → (∃ t, along e t ∧ Q u t) ∨ Q x e ∧
      (along e x ∨ ∃ t a V, along f t ∧ Q u t ∧ turn V ∧ V x a ∧ along e a)) ∧
    (∃ T i j, pair P T ∧ P e i ∧ T j e ∧ ¬ row i j) ∧
    ∀ a, along e a → row a o ∨
      ∃ H J i u v, pair H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
        (Q a e → twice H a e) ∧
        ∃ b c d z, twice J b e ∧ P b c ∧ twice H c z ∧ twice J d a ∧ P d z

end

/-! ## InterInput -/
section
def transverse {X : Type} (Q : X → X → Prop) : Prop :=
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ w, along k w → (Q x w ↔ Q y w)
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ∀ {x y}, T x y → ∀ k, along k x ↔ along k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  let turn (D : X → X → Prop) :=
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧ ∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)
  let shift (M : X → X → Prop) :=
    (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧ ∀ {k x y u v}, ¬ (∀ w, ¬ Q k w) →
      M x u → M y v → same k x y → same k u v
  let twice (A : X → X → Prop) (x y : X) := ∃ z, A x z ∧ A z y
  ∃ e o f M P, (∀ x y, Q x y → Q y x) ∧ shift M ∧ M o e ∧
    (∀ t, along e t → ¬ Q f t) ∧ (¬ ∀ t, ¬ Q f t) ∧
    (∀ x u, M x u → (∃ t, along e t ∧ Q u t) ∨ Q x e ∧
      (along e x ∨ ∃ t a V, along f t ∧ Q u t ∧ turn V ∧ V x a ∧ along e a)) ∧
    (∃ T i j, pair P T ∧ P e i ∧ T j e ∧ ¬ row i j) ∧
    ∀ a, along e a → row a o ∨
      ∃ H J i, pair H J ∧ H e i ∧ H i a ∧
        ∃ b c d z, twice J b e ∧ P b c ∧ twice H c z ∧ twice J d a ∧ P d z

end

/-! ## UnitInput -/
section
def unscaled {X : Type} (Q : X → X → Prop) : Prop :=
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ w, along k w → (Q x w ↔ Q y w)
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ∀ {x y}, T x y → ∀ k, along k x ↔ along k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  let turn (D : X → X → Prop) :=
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧ ∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)
  let shift (M : X → X → Prop) :=
    (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧ ∀ {k x y u v}, ¬ (∀ w, ¬ Q k w) →
      M x u → M y v → same k x y → same k u v
  let twice (A : X → X → Prop) (x y : X) := ∃ z, A x z ∧ A z y
  ∃ e o f M D P, (∀ x y, Q x y → Q y x) ∧ shift M ∧ M o e ∧
    (∀ t, along e t → ¬ Q f t) ∧ turn D ∧ D f e ∧
    (∀ x u, M x u → (∃ t, along e t ∧ Q u t) ∨ Q x e ∧
      (along e x ∨ ∃ t a V, along f t ∧ Q u t ∧ turn V ∧ V x a ∧ along e a)) ∧
    (∃ T i j, pair P T ∧ P e i ∧ T j e ∧ ¬ row i j) ∧
    ∀ a, along e a → row a o ∨
      ∃ H J i u v, pair H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
        ∃ b c d z, twice J b e ∧ P b c ∧ twice H c z ∧ twice J d a ∧ P d z

end

end Concise.ContactInput

/-! ## NativeCodeKernel -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {X : Type}
variable {x y z w : X}

def ConstantRow (K : X → X → X → Prop) (x z : X) := ∀ y, K x y z

def KernelEdges (K : X → X → X → Prop) (x y : X) :=
  ∃ z w, K x y z ∧ ConstantRow K z w

end Concise.NativeIncidenceDiagram.LocalBook.Profile

/-! ## NativeRadial -/
noncomputable section

namespace Concise.NativeIncidencePlane
variable {X : Type}

def Radial (P : X → X → Prop) (x y : X) : Prop :=
  x=y ∨ ¬ ∃ z, P x z ∧ P y z

def Origin (P : X → X → Prop) (x : X) : Prop := ∀ y, ¬ P x y

end Concise.NativeIncidencePlane

end

/-! ## SymmetryTrackHidden -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e x t : X}

/-- Residual points have no contact on the first direction. -/
def sx_quiet (Q : X → X → Prop) (e x : X) :=
  ∀ t, Radial Q e t → ¬ Q x t

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeIncidenceGrid -/
noncomputable section

namespace Concise.NativeIncidencePlane
variable {X : Type}

def Same (P : X → X → Prop) (e x y : X) : Prop :=
  ∀ w, Radial P e w → (P x w ↔ P y w)

end Concise.NativeIncidencePlane

end

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## ReturnExposureBase -/
section
variable {X : Type} {Q : X → X → Prop}
variable {k x y u v : X}
open NativeIncidencePlane (Same)

/-- The same comparison with every probe on which y has no reading. -/
def ev_step (Q : X → X → Prop) (x y u : X) :=
  ∀ k, sx_quiet Q k y → Same Q k x u

/-- Tests of an ordered pair that depend only on those comparisons.
    The diagonal has one value. -/
def ev_test (Q A : X → X → Prop) :=
  (∀ x y u, ev_step Q x y u → A x y → A u y) ∧
  (∀ x y v, ev_step Q y x v → A x y → A x v) ∧
  ∀ x y, A x x → A y y

def ev_link (Q : X → X → Prop) (x y u v : X) :=
  ∀ A, ev_test Q A → A x y → A u v

end

/-! ## ReturnReflexRead -/
section
variable {X : Type} {Q : X → X → Prop}
variable {k z w u v : X}
variable {M : X → X → Prop}

/-- Move one input so that every comparison with a stationary
    probe agrees with the joint change on the two inputs. -/
def rf_reproduce (Q M : X → X → Prop) (w z : X) :=
  ∀ {k u v}, M w u → M k v → ev_link Q z k u v

end

/-! ## ReturnReflexAction -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e x y z w u : X}
variable {A : X → X → X → X → Prop}

/-- Reproduce the joint action on the newly displaced point and
    each probe, keeping that probe stationary in the answer. -/
def rf_action (Q : X → X → Prop) (A : X → X → X → X → Prop) (x y w z : X) :=
  ∃ u, A x y w u ∧ rf_reproduce Q (A x y) u z

/-- The same observation rule on the reference point reads out the
    comparison. Neither application names the dimension or a power. -/
def rf_value (Q : X → X → Prop) (A : X → X → X → X → Prop) (e x y z : X) :=
  rf_reproduce Q (rf_action Q A x y) e z

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeFrameTranslateProbe -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop} {T : X → X → X → Prop}
variable {o x y z u v w k : X}

structure ProbeSum (Q : X → X → Prop) (T : X → X → X → Prop) : Prop where
  total : ∀ x y, ∃ z, T x y z
  zero : ∀ {o}, Origin Q o → ∀ x, T o x x ∧ T x o x
  compatible : ∀ {k x u y v z w}, ¬ Origin Q k → Same Q k x u → Same Q k y v →
    T x y z → T u v w → Same Q k z w

/-- The largest total relation having the two origin laws and preserving
all nonzero probe comparisons. Its definition has no marked points. -/
def IntrinsicSum (Q : X → X → Prop) (x y z : X) :=
  ∃ T, ProbeSum Q T ∧ T x y z

end Concise.NativeIncidenceDiagram.LocalBook.Profile

/-! ## NativeStepTransfer -/
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop} {e f o : X}

namespace PencilMoves

theorem zero_axis (ho : Origin Q o) : Radial Q e o :=
  .inr (fun ⟨z,_,h⟩ => ho z h)

end PencilMoves

end Concise.NativeIncidenceDiagram

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativeSightResponse -/
section
variable {X : Type}
variable {x y : X}
variable {K : X → X → X → Prop}

def Links (K : X → X → X → Prop) (x y : X) := KernelEdges K x y ∨ KernelEdges K y x

theorem links_swap : Links K x y → Links K y x := Or.symm

end

/-! ## NativeIntrinsicBitsMarks -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {x z : X}

def AtUnit (K : X → X → X → Prop) (x : X) := ∃ z, Origin (Links K) z ∧ K z z x

def AtBit (K : X → X → X → Prop) (x : X) := Origin (Links K) x ∨ AtUnit K x

def ReadsBit (K : X → X → X → Prop) (P : Prop) (x : X) := AtBit K x ∧ (P ↔ AtUnit K x)

end

/-! ## NativeIntrinsicBitsLogic -/
section
variable {X : Type} {K : X → X → X → Prop}
variable {x : X}
variable {P : Prop}

def VerifiedBit (K : X → X → X → Prop) (P : Prop) :=
  ∃ x, ReadsBit K P x ∧ AtUnit K x

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## ReturnPureRecords -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o a b c d h x y z u v : X}
variable {L : X → X → X → Prop}

/-- The empty row returns the unit at every column, and a diagonal
    value is available at the unit for the radial order. -/
def pure_record_ready (K : X → X → X → Prop) (e : X) :=
  ∃ x, Origin (Links K) x ∧ (∀ y, K x y e) ∧ ∃ z, K e e z

/-- A single recording step. The first growth stage is written
    directly as the update of the empty rows. The verified bit must
    survive in every nonempty radially closed fixed state. -/
def pure_record (K : X → X → X → Prop) (P : Prop) :=
  ∃ x, Growth.Step K (Origin (Links K)) x ∧ ReadsBit K (VerifiedBit K P) x ∧
    AtUnit K x ∧ ∀ S : X → Prop, Range.Fixed K S → S x

/-- The least class of propositions containing P and closed under
    both recording operations. No numerical index or choice of face
    is needed, and the operations may be interleaved arbitrarily. -/
def pure_chain (K L : X → X → X → Prop) (P R : Prop) :=
  ∀ C : Prop → Prop, C P →
    (∀ T, C T → C (pure_record K T)) →
    (∀ T, C T → C (pure_record L T)) → C R

variable {P R T : Prop}

/-- Reading a single layer needs no return hypothesis. -/
theorem pure_record_read (h : pure_record K P) : P := by
  obtain ⟨_,_,bit,unit,_⟩ := h
  obtain ⟨_,label,u⟩ := bit.2.mpr unit
  exact label.2.mpr u

theorem pure_chain_read (c : pure_chain K L P R) : R → P :=
  c (fun T => T → P) id (fun _ f h => f (pure_record_read h))
    (fun _ f h => f (pure_record_read h))

/-- In any fixed state, an existing member yields a diagonal via
    the radial hull. The entire empty row then puts the origin in
    that state, so the next update contains the unit. -/
theorem pure_record_write (h : pure_record_ready K e) (hp : P) : pure_record K P := by
  obtain ⟨o,z,row,d,diag⟩ := h
  have u : AtUnit K e := ⟨o,z,row o⟩
  have b : AtBit K e := .inr u
  have v : VerifiedBit K P := ⟨e,⟨b,⟨fun _ => u,fun _ => hp⟩⟩,u⟩
  refine ⟨e,.inr ⟨o,o,z,z,row o⟩,⟨b,⟨fun _ => u,fun _ => v⟩⟩,u,?_⟩
  rintro S ⟨⟨x,sx⟩,fix⟩
  obtain ⟨_,_,a,_,_,_,xx,_⟩ := (fix x).mp sx
  have so : S o := (fix o).mpr ⟨x,.inl sx,e,a,o,x,row o,xx,row o,xx,row x⟩
  exact (fix e).mpr ⟨e,.inr ⟨o,o,so,so,row o⟩,d,d,e,e,diag,diag,diag,diag,diag⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativePolarNames -/
namespace Concise.NativeIncidenceDiagram
variable {X : Type} {Q : X → X → Prop} {x y : X}

namespace LocalBook

def SameRow (Q : X → X → Prop) (x y : X) := ∀ z, Q x z ↔ Q y z

end LocalBook

end Concise.NativeIncidenceDiagram

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## ReturnReflexCycle -/
section
variable {X : Type} {Q : X → X → Prop}
variable {k x w u v t : X}
variable {A : X → X → X → X → Prop}

/-- Two displacements return the old row on some common contact.
    Neither a primitive negation nor a signed unit enters here. -/
def rf_cycle (Q : X → X → Prop) (A : X → X → X → X → Prop) (x t : X) :=
  ∃ k w u v, Q w k ∧ Q u k ∧ A x k w u ∧ A t k u v ∧ SameRow Q v w

end

/-! ## ReturnReflexReverse -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e x y z t : X}
variable {M : X → X → Prop}
variable {A : X → X → X → X → Prop}

/-- Read in reverse by asking which input reproduces the unit.
    The collapsed response is assigned its own empty row. -/
def rf_inverse (Q M : X → X → Prop) (e z : X) :=
  (Origin Q z ∧ rf_reproduce Q M e z) ∨ rf_reproduce Q M z e

def rf_partner (Q : X → X → Prop) (A : X → X → X → X → Prop) (e x y z : X) :=
  ∃ t, rf_cycle Q A x t ∧ rf_inverse Q (rf_action Q A t y) e z

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile

/-! ## NativeCodePower -/
section
variable {X : Type} {Q : X → X → Prop}
variable {x y z u v : X}
variable {S : X → X → Prop}

def PeriodFour (Q : X → X → Prop) (S : X → X → Prop) :=
  (∀ x y z u v, S x y → S y z → S z u → S u v → SameRow Q v x) ∧
  ∃ x y z, S x y ∧ S y z ∧ ¬ SameRow Q z x

end

/-! ## NativeFrameTable -/
section
variable {X : Type}
variable {x y z u v : X}
variable {K : X → X → X → Prop} {S : X → X → Prop}

/-- Compare entire tables even when a point has several representatives. -/
def KeepsLabels (K : X → X → X → Prop) (S : X → X → Prop) :=
  ∀ {x y u v}, S x u → S y v → ∀ z, K x y z ↔ K u v z

structure TableAction (K : X → X → X → Prop) (S : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, S x y
  onto : ∀ y, ∃ x, S x y
  respects : ∀ {x y u v}, SameRow (KernelEdges K) x u → SameRow (KernelEdges K) y v →
    S x y → S u v
  compares : KeepsLabels K S

def TableSelected (K : X → X → X → Prop) (S : X → X → Prop) :=
  TableAction K S ∧
  (∀ T, TableAction K T → ∀ {x y u v}, T x u → T y v → (S x y ↔ S u v)) ∧
  PeriodFour (KernelEdges K) S

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile

/-! ## NativePencilOrbitBase -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {x y z : X}

def Aligned (Q : X → X → Prop) (x y : X) :=
  ∃ z, Radial Q x z ∧ SameRow Q z y

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## ReturnFocusAction -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {a h x y z t : X}

theorem fc_aligned (r : SameRow Q x y) : Aligned Q a x ↔ Aligned Q a y :=
  ⟨fun ⟨z,rz,h⟩ => ⟨z,rz,fun t => (h t).trans (r t)⟩,
    fun ⟨z,rz,h⟩ => ⟨z,rz,fun t => (h t).trans (r t).symm⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeProfileBridge -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e x y u v : X} {a p q : Y}

structure Bridge (Q : X → X → Prop) (R : Y → Y → Prop) (G : X → Y → Prop) : Prop where
  left : ∀ x, ∃ y, G x y
  right : ∀ y, ∃ x, G x y
  edge : ∀ {x y p q}, G x p → G y q → (Q x y ↔ R p q)

def Reverse (G : X → Y → Prop) (y : Y) (x : X) := G x y

def Axial (Q : X → X → Prop) (e : X) (R : Y → Y → Prop) (a : Y)
    (G : X → Y → Prop) (x : X) (p : Y) := G x p ∧ Radial Q e x ∧ Radial R a p

variable {G : X → Y → Prop}

theorem Bridge.flip (d : Bridge Q R G) : Bridge R Q (Reverse G) :=
  ⟨d.right,d.left,fun u v => (d.edge u v).symm⟩

theorem Bridge.origin (d : Bridge Q R G) (g : G x p) : Origin Q x ↔ Origin R p := by
  constructor
  · intro hx q hit
    obtain ⟨y,v⟩ := d.right q
    exact hx _ ((d.edge g v).mpr hit)
  · intro hp y hit
    obtain ⟨q,v⟩ := d.left y
    exact hp _ ((d.edge g v).mp hit)

theorem Bridge.ray (d : Bridge Q R G) (ge : G e a) (rx : Radial Q e x) :
    ∃ p, Axial Q e R a G x p := by
  rcases rx with rfl|no
  · exact ⟨a,ge,.inl rfl,.inl rfl⟩
  obtain ⟨p,gp⟩ := d.left x
  refine ⟨p,gp,.inr no,.inr ?_⟩
  rintro ⟨q,aq,pq⟩
  obtain ⟨y,gy⟩ := d.right q
  exact no ⟨y,(d.edge ge gy).mpr aq,(d.edge gp gy).mpr pq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## DualChartInverse -/
section
variable {X : Type} {Q : X → X → Prop}
variable {x y u v : X}

theorem dc_rows (sym : ∀ x y, Q x y → Q y x) : Bridge Q Q (SameRow Q) := by
  have refl : ∀ x, ∃ y, SameRow Q x y := fun x => ⟨x,fun _ => Iff.rfl⟩
  refine ⟨refl,fun x => ⟨x,fun _ => Iff.rfl⟩,?_⟩
  intro x y u v xu yv
  exact ⟨fun xy => sym _ _ ((yv _).mp (sym _ _ ((xu _).mp xy))),
    fun uv => sym _ _ ((yv _).mpr (sym _ _ ((xu _).mpr uv)))⟩

end

/-! ## ReturnRigidAxis -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a d x y u v t : X}
variable {D : X → X → Prop}

theorem rr_quiet (d : Bridge Q Q D) (xu : D x u) (yv : D y v) (q : sx_quiet Q x y) :
    sx_quiet Q u v := by
  intro t rt vt
  obtain ⟨a,at'⟩ := d.flip.ray xu rt
  exact q a at'.2.2 ((d.edge yv at'.1).mpr vt)

end

/-! ## ReturnRigidWalk -/
section
variable {X : Type} {Q : X → X → Prop}
variable {f a b c d m x y : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}

theorem rr_compose (d : Bridge Q Q D) (m : Bridge Q Q M) :
    Bridge Q Q (fun a b => ∃ c, D a c ∧ M c b) := by
  constructor
  · intro x
    obtain ⟨c,xc⟩ := d.left x
    obtain ⟨y,cy⟩ := m.left c
    exact ⟨y,c,xc,cy⟩
  · intro y
    obtain ⟨c,cy⟩ := m.right y
    obtain ⟨x,xc⟩ := d.right c
    exact ⟨x,c,xc,cy⟩
  rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,f⟩
  exact (d.edge a c).trans (m.edge b f)

end

/-! ## ReturnUnitCenterBase -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b x y u v : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- A total one-way contact map commuting on rows with all self-bridges.
    No unit, arithmetic, surjectivity or square law occurs in this condition. -/
def mg_center (Q M : X → X → Prop) :=
  (∀ x, ∃ y, M x y) ∧
  (∀ {x y u v}, M x u → M y v → Q x y → Q u v) ∧
  ∀ D, Bridge Q Q D →
    ∀ {x u v a b}, M x u → D x v → D u a → M v b → SameRow Q a b

end

/-! ## ReturnUnitOpposite -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b x y : X}
variable {M : X → X → Prop}

/-- Incidence-only recovery of the nontrivial central action. The
    requirement that some row move excludes the identity everywhere. -/
def mg_opposite (Q : X → X → Prop) (x y : X) :=
  ∃ M, mg_center Q M ∧ (∃ a b, M a b ∧ ¬ SameRow Q a b) ∧ M x y

end

/-! ## IntrinsicRowsMove -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e d h x t : X}
variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E A : Y}

theorem ir_quiet (d : Bridge Q R G) (de : G e E) (dx : G x A)
    (h : sx_quiet Q e x) : sx_quiet R E A := by
  intro T rt hit
  obtain ⟨t,dt,_,r⟩ := d.flip.ray de rt
  exact h t r ((d.edge dx dt).mpr hit)

end

/-! ## SymmetryTrackCycle -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a h x y u v t : X}
variable {D : X → X → Prop}

/-- Transport silence along an incidence correspondence. Only
    one preimage, supplied by the ray lemma, is needed at a time. -/
theorem sn_move_quiet (g : Bridge Q Q D) (xu : D x u) (yv : D y v)
    (h : sx_quiet Q x y) : sx_quiet Q u v := by
  intro t rt hit
  obtain ⟨a,at',_,ra⟩ := g.flip.ray xu rt
  exact h a ra ((g.edge yv at').mpr hit)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativePencilOrbitFourCore -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
variable {X : Type} {Q D : X → X → Prop} {x y u v : X}

theorem four_aligned (d : Bridge Q Q D) (xu : D x u) (yv : D y v)
    (h : Aligned Q x y) : Aligned Q u v := by
  obtain ⟨w,rw,row⟩ := h
  obtain ⟨_,dw,_,r⟩ := d.ray xu rw
  refine ⟨_,r,?_⟩
  intro t
  obtain ⟨_,dt⟩ := d.right t
  exact (d.edge dw dt).symm.trans ((row _).trans (d.edge yv dt))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## NativeProfileGrid -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Same)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {e x y : X} {a p q : Y}

namespace Bridge
variable (d : Bridge Q R G)
include d

theorem same (ge : G e a) (gx : G x p) (gy : G y q) (op : Same Q e x y) :
    Same R a p q := by
  intro t ht
  obtain ⟨_,gt⟩ := d.flip.ray ge ht
  exact (d.edge gx gt.1).symm.trans ((op _ gt.2.2).trans (d.edge gy gt.1))

end Bridge

end Concise.NativeIncidenceDiagram.LocalBook.Profile

/-! ## IntrinsicRowsCarryBase -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {x y z t : X}
variable {Y : Type} {G : X → Y → Prop} {R : Y → Y → Prop}
variable {u v w : Y} {A : X → X → X → Prop}

/-- Match all three coordinates, including the result, across two carriers. -/
def ir_carry (G : X → Y → Prop) (K : X → X → X → Prop) (L : Y → Y → Y → Prop) :=
  ∀ {x y z u v w}, G x u → G y v → G z w → (K x y z ↔ L u v w)

theorem ir_carry_push_probe (d : Bridge Q R G) (h : ProbeSum Q A) :
    ProbeSum R (fun u v w => ∃ x y z, G x u ∧ G y v ∧ G z w ∧ A x y z) := by
  constructor
  · intro u v
    obtain ⟨x,dx⟩ := d.right u
    obtain ⟨y,dy⟩ := d.right v
    obtain ⟨z,k⟩ := h.total x y
    obtain ⟨w,dz⟩ := d.left z
    exact ⟨w,x,y,z,dx,dy,dz,k⟩
  · intro a' ha u
    obtain ⟨o,m⟩ := d.right a'
    obtain ⟨x,k⟩ := d.right u
    obtain ⟨l,r⟩ := h.zero ((d.origin m).mpr ha) x
    exact ⟨⟨o,x,x,m,k,k,l⟩,x,o,x,k,m,k,r⟩
  · rintro k _ _ _ _ _ _ nk s t ⟨_,_,_,dx,dy,dz,l⟩ ⟨_,_,_,du,dv,dw,r⟩
    obtain ⟨_,a'⟩ := d.right k
    exact d.same a' dz dw (h.compatible (fun ho => nk ((d.origin a').mp ho))
      (d.flip.same a' dx du s) (d.flip.same a' dy dv t) l r)

theorem ir_carry_push_sum (d : Bridge Q R G) (dx : G x u) (dy : G y v) (dz : G z w)
    (h : IntrinsicSum Q x y z) : IntrinsicSum R u v w := by
  obtain ⟨_,a',b⟩ := h
  exact ⟨_,ir_carry_push_probe d a',x,y,z,dx,dy,dz,b⟩

theorem ir_carry_sum (d : Bridge Q R G) :
    ir_carry G (IntrinsicSum Q) (IntrinsicSum R) :=
  fun h k l => ⟨ir_carry_push_sum d h k l,ir_carry_push_sum d.flip h k l⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeSeedCubeEquivalent -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop} {f x y z w k t : X}
variable {R : X → X → Prop} {T : X → X → X → Prop} {D : X → X → Prop}

def Equivalent (Q R : X → X → Prop) := ∀ x y, Q x y ↔ R x y

universe v₀

namespace Equivalent

private theorem compare_iff {A B C D : Prop} (left : A ↔ B) (right : C ↔ D) :
    (A ↔ C) ↔ (B ↔ D) :=
  ⟨fun h => left.symm.trans (h.trans right),fun h => left.trans (h.trans right.symm)⟩

variable (g : Equivalent Q R)
include g

theorem reverse : Equivalent R Q := fun _ _ => (g _ _).symm

theorem origin (x : X) : Origin Q x ↔ Origin R x :=
  forall_congr' fun y => not_congr (g x y)

theorem radial (k x : X) : Radial Q k x ↔ Radial R k x :=
  or_congr Iff.rfl (not_congr (exists_congr fun y => and_congr (g k y) (g x y)))

theorem same (k x y : X) : Same Q k x y ↔ Same R k x y :=
  forall_congr' fun w => imp_congr (g.radial k w) (compare_iff (g x w) (g y w))

theorem row (x y : X) : SameRow Q x y ↔ SameRow R x y :=
  forall_congr' fun t => compare_iff (g x t) (g y t)

private theorem carry_sum (h : ProbeSum Q T) : ProbeSum R T :=
  ⟨h.total,fun zero => h.zero ((g.origin _).mpr zero),fun nk left right f k =>
    (g.same _ _ _).mp (h.compatible (fun zero => nk ((g.origin _).mp zero))
      ((g.same _ _ _).mpr left) ((g.same _ _ _).mpr right) f k)⟩

theorem sum (x y z : X) : IntrinsicSum Q x y z ↔ IntrinsicSum R x y z :=
  exists_congr fun _ => and_congr ⟨g.carry_sum,g.reverse.carry_sum⟩ Iff.rfl

end Equivalent

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
