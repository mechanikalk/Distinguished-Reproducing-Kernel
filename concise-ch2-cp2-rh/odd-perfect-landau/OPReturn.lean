import OPAheadDelay

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Both tests use the same unit, divisibility and occurrence of two. -/
def OPLaws (Q : X → X → Prop) (e o : X) : Prop :=
  CountReadings Q e o ∧
  (∃ d a b, IntrinsicSum Q e e d ∧ am_mul Q e o d d a ∧ IntrinsicSum Q a e b ∧
    CountPrime Q e o d ∧ CountPrime Q e o b) ∧
  (∀ d, IntrinsicSum Q e e d →
    (∀ n c s, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      CongruentCount Q e o d s c ∧
      (IntrinsicSum Q n n s → CountEven Q e o c ∧ ¬ CountPrime Q e o n)) ∧
    ∀ x a b, rc_count Q e o x → (¬ CountDvd Q e o d x) →
      am_mul Q e o x x a → IntrinsicSum Q a e b →
      CountDvd Q e o d b ∧ (CountPrime Q e o b ↔ SameRow Q x e)) ∧
  (∀ p k d m n h b j u c s, CountPrime Q e o p → rpow_at Q e o p k d →
    (¬ CountDvd Q e o p m) → am_mul Q e o d m n → DivisorRead Q e o d h b →
    DivisorRead Q e o m j u → DivisorRead Q e o n c s →
    (¬ CountDvd Q e o p b) ∧ am_mul Q e o b u s) ∧
  (∀ n c s, DivisorRead Q e o n c s → IntrinsicSum Q n n s →
    ∀ p, CountPrime Q e o p →
      ∃ k d m h b j u, CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k d ∧
        am_mul Q e o d m n ∧ (¬ CountDvd Q e o p m) ∧
        DivisorRead Q e o d h b ∧ DivisorRead Q e o m j u ∧
        (¬ CountDvd Q e o p b) ∧ am_mul Q e o b u s ∧ CountDvd Q e o d u) ∧
  (∀ n c s, DivisorRead Q e o n c s → IntrinsicSum Q n n s →
    (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p n) ∧
    (∀ p, CountPrime Q e o p → CountDvd Q e o p n →
      ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q n ∧ ¬ SameRow Q q p) ∧
    ∀ d, IntrinsicSum Q e e d → (¬ CountDvd Q e o d n) →
      ∃ p q r, CountPrime Q e o p ∧ CountDvd Q e o p n ∧
        CountPrime Q e o q ∧ CountDvd Q e o q n ∧ CountPrime Q e o r ∧ CountDvd Q e o r n ∧
        ¬ SameRow Q q p ∧ ¬ SameRow Q r p ∧ ¬ SameRow Q r q) ∧
  (∀ m, rc_count Q e o m →
    ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧ am_mul Q e o x x a ∧
      IntrinsicSum Q a e b ∧
      (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b) ∧
      ∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p b) ∧
  (∀ x a b, rc_count Q e o x → (¬ SameRow Q x o) →
    am_mul Q e o x x a → IntrinsicSum Q a e b →
    (CountPrime Q e o b ↔
      ∀ p, CountPrime Q e o p → Within Q e o p x → ¬ CountDvd Q e o p b)) ∧
  (∀ m u v x h j d l, rc_count Q e o m → rc_count Q e o u →
    IntrinsicSum Q u e v → IntrinsicSum Q m v x → am_mul Q e o u u h →
    IntrinsicSum Q m m j → IntrinsicSum Q e e d → Within Q e o d m →
    IntrinsicSum Q m e l → CountDvd Q e o m x → CountDvd Q e o l x → ¬ Within Q e o h j) ∧
  (∀ d, IntrinsicSum Q e e d →
    (∀ n c s, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      ((¬ CountDvd Q e o d s) ↔ ∃ y, rc_count Q e o y ∧ am_mul Q e o y y n)) ∧
    (∀ p k a m n h b j u c s r, CountPrime Q e o p → rpow_at Q e o p k a →
      am_mul Q e o a m n → (¬ CountDvd Q e o p m) → DivisorRead Q e o a h b →
      DivisorRead Q e o m j u → DivisorRead Q e o n c s → rc_count Q e o r →
      am_mul Q e o d r b → (IntrinsicSum Q n n s ↔
        ∃ v, rc_count Q e o v ∧ am_mul Q e o a v u ∧ am_mul Q e o r v m)) ∧
    (∀ t l, IntrinsicSum Q d e t → IntrinsicSum Q t e l →
      (∀ n c s, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
        CountDvd Q e o d s → (¬ CountDvd Q e o l s) →
        ∃ p k a m y h b j u r, CountPrime Q e o p ∧ CountMultiplicity Q e o p n k ∧
          (¬ CountDvd Q e o d k) ∧ CongruentCount Q e o l p e ∧ CongruentCount Q e o l k e ∧
          TurnRoot Q e o p ∧ rpow_at Q e o p k a ∧ am_mul Q e o a m n ∧
          (¬ CountDvd Q e o p m) ∧ rc_count Q e o y ∧ am_mul Q e o y y m ∧
          DivisorRead Q e o a h b ∧ DivisorRead Q e o m j u ∧
          rc_count Q e o r ∧ am_mul Q e o d r b ∧
          ∀ q i, CountPrime Q e o q → CountMultiplicity Q e o q n i →
            ((¬ CountDvd Q e o d i) ↔ SameRow Q q p)) ∧
      (∀ n c s p k a m y, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
        CountPrime Q e o p → CongruentCount Q e o l p e → CongruentCount Q e o l k e →
        rpow_at Q e o p k a → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
        rc_count Q e o y → am_mul Q e o y y m → CountDvd Q e o d s ∧ ¬ CountDvd Q e o l s) ∧
      ∀ n c s, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
        ∃ p k a m y h b j u r v, CountPrime Q e o p ∧ CountMultiplicity Q e o p n k ∧
          (¬ CountDvd Q e o d k) ∧ CongruentCount Q e o l p e ∧ CongruentCount Q e o l k e ∧
          TurnRoot Q e o p ∧ rpow_at Q e o p k a ∧ am_mul Q e o a m n ∧
          (¬ CountDvd Q e o p m) ∧ rc_count Q e o y ∧ am_mul Q e o y y m ∧
          DivisorRead Q e o a h b ∧ DivisorRead Q e o m j u ∧
          rc_count Q e o r ∧ rc_count Q e o v ∧ am_mul Q e o d r b ∧
          am_mul Q e o a v u ∧ am_mul Q e o r v m ∧
          ∀ q i, CountPrime Q e o q → CountMultiplicity Q e o q n i →
            ((¬ CountDvd Q e o d i) ↔ SameRow Q q p)) ∧
    (∀ n c s p m, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rc_count Q e o m → am_mul Q e o p m n →
      Within Q e o p m ∧ ((¬ CountDvd Q e o p m) → Smaller Q e o p m)) ∧
    (∀ x a b p c s, rc_count Q e o x → CountDvd Q e o d x → am_mul Q e o x x a →
      IntrinsicSum Q a e b → CountPrime Q e o p → Smaller Q e o x p → CountDvd Q e o p b →
      DivisorRead Q e o b c s → ¬ IntrinsicSum Q b b s) ∧
    (∀ p, CountPrime Q e o p → (¬ CountDvd Q e o d p) → TurnRoot Q e o p →
      ∃ x a b, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ CountDvd Q e o d x ∧
        Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountDvd Q e o p b ∧
        ∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Smaller Q e o y p →
          am_mul Q e o y y c → IntrinsicSum Q c e s → CountDvd Q e o p s → SameRow Q y x) ∧
    (∀ x a b, rc_count Q e o x → CountDvd Q e o d x → am_mul Q e o x x a →
      IntrinsicSum Q a e b →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p b →
        (Within Q e o p x ↔
          ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
            am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o p s)) ∧
      (∀ j u, DivisorRead Q e o b j u → IntrinsicSum Q b b u →
        ∀ p, CountPrime Q e o p → CountDvd Q e o p b →
          ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
            am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o p s) ∧
      ((¬ SameRow Q x o) →
        (CountPrime Q e o b ↔
          ∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Smaller Q e o y x →
            am_mul Q e o y y c → IntrinsicSum Q c e s → CountCoprime Q e o b s) ∧
        ∀ p q r, CountPrime Q e o p → Smaller Q e o x p → rc_count Q e o q →
          am_mul Q e o p q b → CountPrime Q e o r →
          (CountDvd Q e o r q ↔ CountDvd Q e o r b ∧
            ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
              am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o r s))) ∧
    ∀ m, rc_count Q e o m →
      ∃ x a b p q, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountDvd Q e o d x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
        CountPrime Q e o p ∧ Smaller Q e o x p ∧ rc_count Q e o q ∧ am_mul Q e o p q b ∧
        Within Q e o q x ∧ (¬ CountDvd Q e o p q) ∧
        (∀ r, CountPrime Q e o r → Smaller Q e o x r → CountDvd Q e o r b → SameRow Q r p) ∧
        (CountPrime Q e o b ↔ SameRow Q q e)) ∧
  (∀ d t l, IntrinsicSum Q e e d → IntrinsicSum Q d e t → IntrinsicSum Q t e l →
    (∀ p q k a h b z j, CountPrime Q e o p → CountPrime Q e o q → rpow_at Q e o p k a →
      DivisorRead Q e o a h b → am_mul Q e o p a z → IntrinsicSum Q k e j →
      ((CongruentCount Q e o q z e ↔ CongruentCount Q e o q p e ∨ CountDvd Q e o q b) ∧
      (CongruentCount Q e o q p e → (CountDvd Q e o q b ↔ CountDvd Q e o q j)))) ∧
    (∀ n c s q, DivisorRead Q e o n c s → IntrinsicSum Q n n s → CountPrime Q e o q →
      (¬ CountDvd Q e o d q) →
      (CountDvd Q e o q n ↔
        ∃ p k a h b, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ (¬ SameRow Q p q) ∧
          CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k a ∧
          DivisorRead Q e o a h b ∧ CountDvd Q e o q b)) ∧
    (∀ n c s, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      ∃ q j, CountPrime Q e o q ∧ CountMultiplicity Q e o q n j ∧
        (¬ CountDvd Q e o d j) ∧ TurnRoot Q e o q ∧
        (∃ p k a h b, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ (¬ SameRow Q p q) ∧
          CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k a ∧
          DivisorRead Q e o a h b ∧ CountDvd Q e o q b) ∧
        ∀ p k a h b, CountPrime Q e o p → (¬ SameRow Q p q) →
          CountMultiplicity Q e o p n k → rpow_at Q e o p k a →
          DivisorRead Q e o a h b → CountDvd Q e o q b →
          CountDvd Q e o d k ∧ ∃ y r, rc_count Q e o y ∧ am_mul Q e o y y r ∧
            CongruentCount Q e o q r p) ∧
    (∀ p q x u k a h b j, CountPrime Q e o p → CountPrime Q e o q → (¬ CountDvd Q e o d q) →
      am_mul Q e o p p x → IntrinsicSum Q x e u → CountDvd Q e o q u → rpow_at Q e o p k a →
      DivisorRead Q e o a h b → IntrinsicSum Q k e j →
      (CountDvd Q e o q b ↔ CountDvd Q e o l j)) ∧
    (∀ n c s p q x u, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → CountDvd Q e o p n → CountPrime Q e o q → CountDvd Q e o q n →
      am_mul Q e o p p x → IntrinsicSum Q x e u → CountDvd Q e o q u →
      ∃ k a m h b j r y i v, CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k a ∧
        am_mul Q e o a m n ∧ (¬ CountDvd Q e o p m) ∧ DivisorRead Q e o a h b ∧
        (¬ CountDvd Q e o q b) ∧ CountMultiplicity Q e o q n j ∧ rpow_at Q e o q j r ∧
        am_mul Q e o r y m ∧ (¬ CountDvd Q e o q y) ∧ (¬ CountDvd Q e o p y) ∧
        DivisorRead Q e o y i v ∧ CountDvd Q e o r v) ∧
    (∀ m, rc_count Q e o m →
      ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountDvd Q e o d x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ (¬ CountPrime Q e o b) ∧
        (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b) ∧
        ∀ p, CountPrime Q e o p → CountDvd Q e o p b →
          Smaller Q e o m p ∧ Within Q e o p x) ∧
    (∀ b x a s p, rc_count Q e o b → rc_count Q e o x → CountDvd Q e o d x → am_mul Q e o x x a →
      IntrinsicSum Q a e s → CountPrime Q e o p → CountDvd Q e o p b → CountDvd Q e o p s →
      ∃ y c r q, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Within Q e o y x ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ CountPrime Q e o q ∧
        CountDvd Q e o q b ∧ CountDvd Q e o q r ∧
        ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o t y →
          am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v) ∧
    (∀ b y c r p, rc_count Q e o b → rc_count Q e o y → CountDvd Q e o d y → am_mul Q e o y y c →
      IntrinsicSum Q c e r → CountPrime Q e o p → CountDvd Q e o p b → CountDvd Q e o p r →
      (∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o t y →
          am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v) →
      (¬ SameRow Q y o) ∧ Smaller Q e o y p ∧ CountGCD Q e o b r p ∧
        ∀ q, rc_count Q e o q → am_mul Q e o p q r → CountCoprime Q e o b q) ∧
    (∀ m, rc_count Q e o m →
      (∃ x a b y c r p q, rc_count Q e o x ∧ CountDvd Q e o d x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ (¬ CountPrime Q e o b) ∧
        (∀ l, CountPrime Q e o l → CountDvd Q e o l b → Within Q e o l x) ∧
        rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o m y ∧ Smaller Q e o y x ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧
        (∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o t y →
          am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v) ∧
        CountPrime Q e o p ∧ Smaller Q e o y p ∧ CountGCD Q e o b r p ∧
        rc_count Q e o q ∧ am_mul Q e o p q r ∧ Within Q e o q y ∧ CountCoprime Q e o b q ∧
        (CountDvd Q e o r b ↔ SameRow Q q e) ∧ (CountPrime Q e o r ↔ SameRow Q q e))) ∧
    (∀ y c r m, rc_count Q e o y → CountDvd Q e o d y → am_mul Q e o y y c →
      IntrinsicSum Q c e r → rc_count Q e o m →
      (∃ x a b, rc_count Q e o x ∧ CountDvd Q e o d x ∧
        Smaller Q e o m x ∧ Smaller Q e o y x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
        (¬ CountPrime Q e o b) ∧ CountDvd Q e o r b ∧
        (∀ p, CountPrime Q e o p → Within Q e o p m → (CountDvd Q e o p b ↔ CountDvd Q e o p r)) ∧
        ∀ p, CountPrime Q e o p → CountDvd Q e o p b →
          ∃ t u v, rc_count Q e o t ∧ CountDvd Q e o d t ∧ Smaller Q e o t x ∧
            am_mul Q e o t t u ∧ IntrinsicSum Q u e v ∧ CountDvd Q e o p v)) ∧
    ((∀ m, rc_count Q e o m → ∃ y c r, rc_count Q e o y ∧ Smaller Q e o m y ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ CountPrime Q e o r) ↔
    (∀ m, rc_count Q e o m →
      ∃ x a b y c r, rc_count Q e o x ∧ CountDvd Q e o d x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ (¬ CountPrime Q e o b) ∧
        (∀ l, CountPrime Q e o l → CountDvd Q e o l b → Within Q e o l x) ∧
        rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o m y ∧ Smaller Q e o y x ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ CountDvd Q e o r b ∧
        ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o t y →
          am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v))) ∧
  (∀ d t l, IntrinsicSum Q e e d → IntrinsicSum Q d e t → IntrinsicSum Q t e l →
    (∀ a b n i u h v c s, CountCoprime Q e o a b → am_mul Q e o a b n → DivisorRead Q e o a i u →
      DivisorRead Q e o b h v → DivisorRead Q e o n c s →
      am_mul Q e o u v s) ∧
    (∀ p i a h u k b j v x m, CountPrime Q e o p → rpow_at Q e o p i a → DivisorRead Q e o a h u →
      rpow_at Q e o p k b → DivisorRead Q e o b j v → IntrinsicSum Q i e x →
      IntrinsicSum Q k e m → CountDvd Q e o x m →
      CountDvd Q e o u v) ∧
    (∀ p q m k a h b j, CountPrime Q e o p → CountPrime Q e o q → CongruentCount Q e o q p e →
      rc_count Q e o m → IntrinsicSum Q m e p → rpow_at Q e o p k a → DivisorRead Q e o a h b →
      IntrinsicSum Q k e j →
      ∃ x y z r, rc_count Q e o x ∧ am_mul Q e o m x y ∧ IntrinsicSum Q y j b ∧
        am_mul Q e o d x z ∧ am_mul Q e o k j r ∧ CongruentCount Q e o q z r) ∧
    (∀ p q k a h b, CountPrime Q e o p → CountPrime Q e o q → (¬ CountDvd Q e o q d) →
      CongruentCount Q e o q p e → rpow_at Q e o p k a → DivisorRead Q e o a h b →
      IntrinsicSum Q k e q →
      ∃ v, rc_count Q e o v ∧ am_mul Q e o q v b ∧ ¬ CountDvd Q e o q v) ∧
    (∀ p q u k a h b j, CountPrime Q e o p → CountPrime Q e o q → (¬ CountDvd Q e o d q) →
      IntrinsicSum Q p e u → CountDvd Q e o q u → rpow_at Q e o p k a → DivisorRead Q e o a h b →
      IntrinsicSum Q k e j →
      (CountDvd Q e o q b ↔ CountDvd Q e o d j)) ∧
    (∀ n c s p q u k a h b, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → CountPrime Q e o q → (¬ CountDvd Q e o d q) →
      IntrinsicSum Q p e u → CountDvd Q e o q u → CountMultiplicity Q e o p n k →
      rpow_at Q e o p k a → DivisorRead Q e o a h b → CountDvd Q e o q b →
      (CountDvd Q e o d b ∧ (¬ CountDvd Q e o d k) ∧
      ∀ r i, CountPrime Q e o r → CountMultiplicity Q e o r n i →
        ((¬ CountDvd Q e o d i) ↔ SameRow Q r p))) ∧
    (∀ a b n i u h v c s q j r, CountCoprime Q e o a b → am_mul Q e o a b n →
      DivisorRead Q e o a i u → DivisorRead Q e o b h v → DivisorRead Q e o n c s →
      IntrinsicSum Q n n s → CountPrime Q e o q → (¬ CountDvd Q e o d q) →
      CountMultiplicity Q e o q n j → rpow_at Q e o q j r →
      (CountDvd Q e o r v ↔ ¬ CountDvd Q e o q u)) ∧
    (∀ q n c s j, IntrinsicSum Q l e q → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountMultiplicity Q e o q n j → (¬ CountDvd Q e o d j) →
      CountDvd Q e o t n ∧ CountDvd Q e o q n ∧ Smaller Q e o t q ∧
      ∃ p k a h b m, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ Smaller Q e o q p ∧
        CountMultiplicity Q e o p n k ∧ CountDvd Q e o d k ∧ rpow_at Q e o p k a ∧
        DivisorRead Q e o a h b ∧ CountDvd Q e o q b ∧ CongruentCount Q e o q p e ∧
        IntrinsicSum Q k e m ∧ CountDvd Q e o q m ∧ Within Q e o l k) ∧
    (∀ n c s, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      ∃ p q r z, CountPrime Q e o p ∧ CountDvd Q e o p n ∧
        CountPrime Q e o q ∧ CountDvd Q e o q n ∧ CountPrime Q e o r ∧ CountDvd Q e o r n ∧
        CountPrime Q e o z ∧ CountDvd Q e o z n ∧
        (¬ SameRow Q q p) ∧ (¬ SameRow Q r p) ∧ (¬ SameRow Q r q) ∧
        (¬ SameRow Q z p) ∧ (¬ SameRow Q z q) ∧ ¬ SameRow Q z r) ∧
    (∀ a b n i u h v c s q j r, CountCoprime Q e o a b → am_mul Q e o a b n →
      DivisorRead Q e o a i u → DivisorRead Q e o b h v → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o q →
      (¬ CountDvd Q e o d q) → CountMultiplicity Q e o q n j → rpow_at Q e o q j r →
      (∀ p k, CountPrime Q e o p → CountDvd Q e o p a → CountMultiplicity Q e o p a k →
          SameRow Q p q ∨
          (∃ x y, am_mul Q e o p p x ∧ IntrinsicSum Q x e y ∧ CountDvd Q e o q y) ∨
          (∃ y, IntrinsicSum Q p e y ∧ CountDvd Q e o q y ∧ CountDvd Q e o d k) ∨
          (CongruentCount Q e o q p e ∧ ∃ y, IntrinsicSum Q k e y ∧ ¬ CountDvd Q e o q y)) →
      CountDvd Q e o r v) ∧
    (∀ p x a b, CountPrime Q e o p → (¬ CountDvd Q e o d p) → rc_count Q e o x →
      CountDvd Q e o d x → Smaller Q e o x p → am_mul Q e o x x a → IntrinsicSum Q a e b →
      CountDvd Q e o p b →
      ∃ y c s j, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ CountDvd Q e o d y ∧
        Smaller Q e o x y ∧ IntrinsicSum Q p p j ∧ IntrinsicSum Q y x j ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o p s ∧
        ∀ z g r, rc_count Q e o z → CountDvd Q e o d z → Smaller Q e o x z →
          am_mul Q e o z z g → IntrinsicSum Q g e r → CountDvd Q e o p r → Within Q e o y z) ∧
    (∀ p y c s r k g m, CountPrime Q e o p → (¬ CountDvd Q e o d p) → rc_count Q e o y →
      CountDvd Q e o d y → am_mul Q e o y y c → IntrinsicSum Q c e s → CountDvd Q e o p s →
      IntrinsicSum Q y r p → rc_count Q e o k → IntrinsicSum Q k e r → am_mul Q e o k k g →
      IntrinsicSum Q y y m →
      Within Q e o m g) ∧
    (∀ m u h j k v a b x i z, rc_count Q e o m → rc_count Q e o u → am_mul Q e o u u h →
      IntrinsicSum Q m m j → Within Q e o h j → IntrinsicSum Q u e k → IntrinsicSum Q k e v →
      IntrinsicSum Q m v a → IntrinsicSum Q a v b → rc_count Q e o x → CountDvd Q e o d x →
      Smaller Q e o m x → Within Q e o x b → am_mul Q e o x x i → IntrinsicSum Q i e z →
      (CountPrime Q e o z ↔
        ∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Within Q e o y m →
          am_mul Q e o y y c → IntrinsicSum Q c e s → CountCoprime Q e o z s)) ∧
    (∀ y c r p m, rc_count Q e o y → CountDvd Q e o d y → am_mul Q e o y y c →
      IntrinsicSum Q c e r → CountPrime Q e o p → Smaller Q e o y p → CountDvd Q e o p r →
      rc_count Q e o m →
      ∃ x a b, rc_count Q e o x ∧ CountDvd Q e o d x ∧
        Smaller Q e o m x ∧ Smaller Q e o y x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
        (¬ CountPrime Q e o b) ∧
        (∀ q, CountPrime Q e o q → CountDvd Q e o q b → Within Q e o q x) ∧
        CountDvd Q e o p b ∧
        (∀ q, CountPrime Q e o q → Within Q e o q m → CountDvd Q e o q b → SameRow Q q p) ∧
        (∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o t y →
          am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v) ∧
        CountGCD Q e o b r p)) ∧
  (∀ d t l, IntrinsicSum Q e e d → IntrinsicSum Q d e t → IntrinsicSum Q t e l →
    (∀ x z a u, rc_count Q e o x → IntrinsicSum Q x e z → am_mul Q e o x z a →
      IntrinsicSum Q a e u →
      (CountDvd Q e o t u ↔ CongruentCount Q e o t x e)) ∧
    (∀ q i x z a u, rc_count Q e o q → IntrinsicSum Q q e i → rc_count Q e o x →
      IntrinsicSum Q x e z → am_mul Q e o x z a → IntrinsicSum Q a e u → CountDvd Q e o q u →
      ¬ CountDvd Q e o t i) ∧
    (∀ q x z a u, CountPrime Q e o q → rc_count Q e o x → IntrinsicSum Q x e z →
      am_mul Q e o x z a → IntrinsicSum Q a e u → CountDvd Q e o q u →
      SameRow Q q t ∨ CongruentCount Q e o t q e) ∧
    (∀ n c s, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      (∃ a, am_mul Q e o t t a ∧ CountDvd Q e o a n) ∨
      ∃ p a, CountPrime Q e o p ∧ rpow_at Q e o p l a ∧ CountDvd Q e o a n) ∧
    (∀ x a b h y z k c s g, rc_count Q e o x → CountDvd Q e o d x → am_mul Q e o x x a →
      IntrinsicSum Q a e b → rc_count Q e o h → IntrinsicSum Q x h y → IntrinsicSum Q y h z →
      am_mul Q e o h y k → am_mul Q e o z z c → IntrinsicSum Q c e s → rc_count Q e o g →
      CountDvd Q e o g b →
      (CountDvd Q e o g s ↔ CountDvd Q e o g k)) ∧
    (∀ y p q c s, rc_count Q e o y → rc_count Q e o p → rc_count Q e o q → am_mul Q e o y y c →
      IntrinsicSum Q c e s → am_mul Q e o p q s → Smaller Q e o y p → Within Q e o q y →
      ∃ h r k a b u v, rc_count Q e o h ∧ rc_count Q e o r ∧ rc_count Q e o k ∧
        IntrinsicSum Q q h y ∧ IntrinsicSum Q y r p ∧ IntrinsicSum Q h k r ∧
        am_mul Q e o h h a ∧ IntrinsicSum Q a e u ∧ am_mul Q e o q k u ∧
        am_mul Q e o r r b ∧ IntrinsicSum Q b e v ∧ am_mul Q e o p k v) ∧
    (∀ m n h a u k, IntrinsicSum Q l e m → IntrinsicSum Q m m n → rc_count Q e o h →
      am_mul Q e o h h a → IntrinsicSum Q a e u → CountDvd Q e o d k → CountDvd Q e o k u →
      SameRow Q k d ∨ Within Q e o n k) ∧
    (∀ q h y a u k j g m, rc_count Q e o q → rc_count Q e o h → IntrinsicSum Q q h y →
      am_mul Q e o h h a → IntrinsicSum Q a e u → am_mul Q e o q k u → CountDvd Q e o d k →
      IntrinsicSum Q h e j → am_mul Q e o j j g → IntrinsicSum Q y y m →
      Within Q e o m g) ∧
    (∀ q g x z a s, IntrinsicSum Q l e q → rc_count Q e o g → (¬ SameRow Q g o) →
      (¬ CountDvd Q e o q g) → rc_count Q e o x → IntrinsicSum Q x e z → am_mul Q e o x z a →
      rc_count Q e o s → IntrinsicSum Q s e a → CountDvd Q e o g s →
      CongruentCount Q e o q g e ∨ CongruentCount Q e o q g l) ∧
    (∀ q m, IntrinsicSum Q l e q → rc_count Q e o m →
      ∃ p, CountPrime Q e o p ∧ Smaller Q e o m p ∧
        CongruentCount Q e o q p l ∧ TurnRoot Q e o p) ∧
    (∀ g i m, IntrinsicSum Q l e g → IntrinsicSum Q g g i → rc_count Q e o m →
      ∃ y c s p q h r k, rc_count Q e o y ∧ Smaller Q e o m y ∧ CountDvd Q e o d y ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ (¬ CountPrime Q e o s) ∧
        CountPrime Q e o p ∧ Smaller Q e o y p ∧ CongruentCount Q e o g p l ∧
        rc_count Q e o q ∧ am_mul Q e o p q s ∧ (¬ SameRow Q q e) ∧
        rc_count Q e o h ∧ rc_count Q e o r ∧ rc_count Q e o k ∧
        IntrinsicSum Q q h y ∧ IntrinsicSum Q y r p ∧ IntrinsicSum Q h k r ∧
        CountDvd Q e o d k ∧ Within Q e o i k ∧
        ∀ n, rc_count Q e o n → ∃ x a b, rc_count Q e o x ∧ CountDvd Q e o d x ∧
          Smaller Q e o n x ∧ Smaller Q e o y x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
          (¬ CountPrime Q e o b) ∧
          (∀ z, CountPrime Q e o z → CountDvd Q e o z b → Within Q e o z x) ∧
          (∀ z, CountPrime Q e o z → Within Q e o z n → CountDvd Q e o z b → SameRow Q z p) ∧
          (∀ j u v, rc_count Q e o j → CountDvd Q e o d j → Smaller Q e o j y →
            am_mul Q e o j j u → IntrinsicSum Q u e v → CountCoprime Q e o b v) ∧
          CountGCD Q e o b s p ∧ CountCoprime Q e o b q ∧ ¬ CountDvd Q e o s b) ∧
    (∀ x a b q, rc_count Q e o x → (¬ SameRow Q x o) → CountDvd Q e o d x → am_mul Q e o x x a →
      IntrinsicSum Q a e b → rc_count Q e o q → CountDvd Q e o q b → Within Q e o q x →
      ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
        Smaller Q e o y q ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s) ∧
    (∀ x a b p q, rc_count Q e o x → (¬ SameRow Q x o) → CountDvd Q e o d x → am_mul Q e o x x a →
      IntrinsicSum Q a e b → CountPrime Q e o p → Smaller Q e o x p → rc_count Q e o q →
      am_mul Q e o p q b →
      ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
        Smaller Q e o y q ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountGCD Q e o s b q) ∧
    (∀ x a b, rc_count Q e o x → (¬ SameRow Q x o) → CountDvd Q e o d x → am_mul Q e o x x a →
      IntrinsicSum Q a e b →
      ((∀ p, CountPrime Q e o p → CountDvd Q e o p b → Within Q e o p x) ↔
        ∃ y c s z g r j h v u m, rc_count Q e o y ∧ CountDvd Q e o d y ∧
          Smaller Q e o y x ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧
          rc_count Q e o z ∧ CountDvd Q e o d z ∧ Smaller Q e o z x ∧
          am_mul Q e o z z g ∧ IntrinsicSum Q g e r ∧
          rc_count Q e o j ∧ CountDvd Q e o d j ∧ Smaller Q e o j x ∧
          am_mul Q e o j j h ∧ IntrinsicSum Q h e v ∧
          am_mul Q e o s r u ∧ am_mul Q e o u v m ∧ CountDvd Q e o b m)) ∧
    (∀ n c s p x q y v, DivisorRead Q e o n c s → OPSupply Q e o n p x → OPSupply Q e o n q y →
      (¬ SameRow Q p q) → am_mul Q e o x y v →
      CountDvd Q e o v s) ∧
    (∀ n c s p x q y r z u v, DivisorRead Q e o n c s → OPSupply Q e o n p x →
      OPSupply Q e o n q y → OPSupply Q e o n r z → (¬ SameRow Q p q) → (¬ SameRow Q p r) →
      (¬ SameRow Q q r) → am_mul Q e o x y u → am_mul Q e o u z v →
      CountDvd Q e o v s) ∧
    (∀ n c s, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      ∃ p a, CountPrime Q e o p ∧ rpow_at Q e o p l a ∧ CountDvd Q e o a n) ∧
    (∀ g k m u h i c s v z j x a b r, IntrinsicSum Q l e g → IntrinsicSum Q g g k →
      rc_count Q e o m → rc_count Q e o u → am_mul Q e o u u h → am_mul Q e o k m i →
      Within Q e o h i → IntrinsicSum Q u g c → IntrinsicSum Q c e s → IntrinsicSum Q m s v →
      IntrinsicSum Q v s z → IntrinsicSum Q m m j → rc_count Q e o x → CountDvd Q e o d x →
      Smaller Q e o d x → Smaller Q e o m x → Within Q e o x z → Within Q e o x j →
      am_mul Q e o x x a → IntrinsicSum Q a e b → IntrinsicSum Q x x r →
      (CountPrime Q e o b ↔
        (¬ ∃ y, rc_count Q e o y ∧ am_mul Q e o y y r) ∧
        ∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Within Q e o y m →
          am_mul Q e o y y c → IntrinsicSum Q c e s → CountCoprime Q e o b s)) ∧
    (∀ m j u z, DivisorRead Q e o m j u → IntrinsicSum Q m m z →
      ∃ v a n, CountGCD Q e o z u v ∧ rc_count Q e o a ∧ (¬ SameRow Q a o) ∧
        am_mul Q e o a v u ∧ am_mul Q e o a m n ∧
        ∀ w' b r, CountGCD Q e o z u w' → rc_count Q e o b →
          am_mul Q e o b w' u → am_mul Q e o b m r →
          SameRow Q w' v ∧ SameRow Q b a ∧ SameRow Q r n) ∧
    (∀ p k a m j u n c s z, CountPrime Q e o p → rpow_at Q e o p k a → DivisorRead Q e o m j u →
      am_mul Q e o a m n → DivisorRead Q e o n c s → IntrinsicSum Q m m z →
      (¬ CountDvd Q e o p z) →
      (IntrinsicSum Q n n s ↔
        ∃ v g x, CountGCD Q e o z u v ∧ am_mul Q e o a v u ∧
          rc_count Q e o g ∧ IntrinsicSum Q u g z ∧ am_mul Q e o p g x ∧
          IntrinsicSum Q x v z)) ∧
    (∀ n c s, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      ∃ m j u z v a g, DivisorRead Q e o m j u ∧ (¬ CountDvd Q e o d m) ∧
        IntrinsicSum Q m m z ∧ CountGCD Q e o z u v ∧ rc_count Q e o a ∧
        am_mul Q e o a v u ∧ am_mul Q e o a m n ∧ Smaller Q e o m n ∧
        rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ IntrinsicSum Q u g z ∧
        (∃ p h, CountPrime Q e o p ∧ rpow_at Q e o p l h ∧ CountDvd Q e o h a) ∧
        ∀ q, CountPrime Q e o q → CountDvd Q e o q a →
          (¬ CountDvd Q e o q z) ∧ ∃ x, am_mul Q e o q g x ∧ IntrinsicSum Q x v z) ∧
    (∀ m j u z v a p g, DivisorRead Q e o m j u → (¬ CountDvd Q e o d m) → IntrinsicSum Q m m z →
      CountGCD Q e o z u v → rc_count Q e o a → am_mul Q e o a v u → CountPrime Q e o p →
      CountDvd Q e o p a → rc_count Q e o g → IntrinsicSum Q u g z →
      (∀ q, CountPrime Q e o q → CountDvd Q e o q a →
          (¬ CountDvd Q e o q z) ∧ ∃ x, am_mul Q e o q g x ∧ IntrinsicSum Q x v z) →
      ∃ n c s, am_mul Q e o a m n ∧ Smaller Q e o m n ∧ DivisorRead Q e o n c s ∧
        (¬ CountDvd Q e o d n) ∧ IntrinsicSum Q n n s) ∧
    ((∃ n c s, DivisorRead Q e o n c s ∧ (¬ CountDvd Q e o d n) ∧ IntrinsicSum Q n n s) ↔
      ∃ m j u z v a g, DivisorRead Q e o m j u ∧ (¬ CountDvd Q e o d m) ∧
        IntrinsicSum Q m m z ∧ CountGCD Q e o z u v ∧ rc_count Q e o a ∧
        am_mul Q e o a v u ∧ rc_count Q e o g ∧ IntrinsicSum Q u g z ∧
        (∃ p h, CountPrime Q e o p ∧ rpow_at Q e o p l h ∧ CountDvd Q e o h a) ∧
        ∀ q, CountPrime Q e o q → CountDvd Q e o q a →
          (¬ CountDvd Q e o q z) ∧ ∃ x, am_mul Q e o q g x ∧ IntrinsicSum Q x v z) ∧
    (∀ x p q a b u, rc_count Q e o x → rc_count Q e o p → (¬ SameRow Q p o) → rc_count Q e o q →
      Within Q e o p x → am_mul Q e o x x a → IntrinsicSum Q a e b → am_mul Q e o p q b →
      IntrinsicSum Q x x u →
      ∃ g j, rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ IntrinsicSum Q p q j ∧
        IntrinsicSum Q u g j ∧
        (∃ r h s, rc_count Q e o r ∧ IntrinsicSum Q p r x ∧ am_mul Q e o r r h ∧
          IntrinsicSum Q h e s ∧ am_mul Q e o p g s) ∧
        ∀ t z, rc_count Q e o t → IntrinsicSum Q t t g → IntrinsicSum Q u t z →
          TurnRoot Q e o z) ∧
    (∀ m r x h i k l j v a b u, rc_count Q e o m → rc_count Q e o r → IntrinsicSum Q m r x →
      am_mul Q e o r r h → IntrinsicSum Q h e i → rc_count Q e o k → IntrinsicSum Q k e l →
      IntrinsicSum Q l l j → am_mul Q e o m j v → Within Q e o i v → CountDvd Q e o d x →
      (¬ SameRow Q x o) → am_mul Q e o x x a → IntrinsicSum Q a e b → IntrinsicSum Q x x u →
      (CountPrime Q e o b ↔
        (∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p b) ∧
        ∀ t z, rc_count Q e o t → Within Q e o t k → IntrinsicSum Q u t z →
          ¬ ∃ y c s n g, rc_count Q e o y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧
            am_mul Q e o t z s ∧ IntrinsicSum Q x t n ∧ IntrinsicSum Q y e g ∧
            Smaller Q e o g n)) ∧
    (∀ i m x a b u z, Turn Q e o i → rc_count Q e o m → (¬ SameRow Q m o) → IntrinsicSum Q m m x →
      am_mul Q e o x x a → IntrinsicSum Q a e b → IntrinsicSum Q x x u → IntrinsicSum Q x i z →
      (CountPrime Q e o b ↔
        OPSeparate Q e o i x z m ∧
        ∀ t h y, rc_count Q e o t → IntrinsicSum Q t t h → Within Q e o h m →
          IntrinsicSum Q u t y →
          ¬ ∃ r c s n g, rc_count Q e o r ∧ am_mul Q e o r r c ∧ IntrinsicSum Q c e s ∧
            am_mul Q e o t y s ∧ IntrinsicSum Q x t n ∧ IntrinsicSum Q r e g ∧
            Smaller Q e o g n)) ∧
    (∀ m a k b, rc_count Q e o m → (¬ SameRow Q m o) → rc_count Q e o a → rc_count Q e o k →
      rc_count Q e o b →
      ∃ x u, rc_count Q e o x ∧ Smaller Q e o b x ∧ IntrinsicSum Q x x u ∧
        CongruentCount Q e o m x a ∧
        ∀ g z, rc_count Q e o g → Within Q e o g k → IntrinsicSum Q u g z → ¬ TurnRoot Q e o z) ∧
    (∀ m k, rc_count Q e o m → rc_count Q e o k →
      ∃ x a b u, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountDvd Q e o d x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q x x u ∧
        (¬ CountPrime Q e o b) ∧
        (∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p b) ∧
        ∀ g z, rc_count Q e o g → Within Q e o g k → IntrinsicSum Q u g z → ¬ TurnRoot Q e o z) ∧
    (∀ p k a m j u n c s z g, CountPrime Q e o p → rpow_at Q e o p k a → DivisorRead Q e o m j u →
      am_mul Q e o a m n → DivisorRead Q e o n c s → IntrinsicSum Q m m z →
      (¬ CountDvd Q e o p z) → IntrinsicSum Q n n s → rc_count Q e o g → IntrinsicSum Q u g z →
      (CountDvd Q e o g z ↔ SameRow Q k e)) ∧
    (∀ r k b t u y x a n v, CountPrime Q e o r → (¬ CountDvd Q e o d r) → rpow_at Q e o r k b →
      rc_count Q e o t → (¬ SameRow Q t o) → CountDvd Q e o r t → rc_count Q e o u →
      (¬ CountDvd Q e o r u) → am_mul Q e o t u y → IntrinsicSum Q e y x → am_mul Q e o t b a →
      rpow_at Q e o x n v → (CongruentCount Q e o a v e ↔ CountDvd Q e o b n)) ∧
    (∀ p k a m l c s y j x, CountPrime Q e o p → rpow_at Q e o p k a →
      DivisorRead Q e o m l a → DivisorRead Q e o a c s → IntrinsicSum Q m m s →
      (¬ CountDvd Q e o d m) → rc_count Q e o y → am_mul Q e o y y m → IntrinsicSum Q k e j →
      am_mul Q e o j j x → CountDvd Q e o m x) ∧
    (∀ p k a m j h b, CountPrime Q e o p → (¬ CountDvd Q e o d p) → rpow_at Q e o p k a →
      Within Q e o d k → DivisorRead Q e o m j a → (¬ CountDvd Q e o d m) →
      DivisorRead Q e o a h b → ¬ IntrinsicSum Q m m b) ∧
    (∀ n c s p k a m j u, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) → ¬ SameRow Q u a) ∧
    (∀ n c s p k a m j u v, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
      rc_count Q e o v → am_mul Q e o a v u →
      ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ CountDvd Q e o q u) ∧
    (∀ n c s p k a m, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → rc_count Q e o m → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → Smaller Q e o a m) ∧
    (∀ n c s p k a h, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o a n → am_mul Q e o a a h →
      Smaller Q e o h n) ∧
    (∀ x a b j u p k q, rc_count Q e o x → CountDvd Q e o d x → am_mul Q e o x x a →
      IntrinsicSum Q a e b → DivisorRead Q e o b j u → IntrinsicSum Q b b u →
      CountPrime Q e o p → rpow_at Q e o p k q → CountDvd Q e o q b →
      Within Q e o q x ∧
        ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
          Smaller Q e o y q ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s) ∧
    (∀ m u v x h i k l j q a b r, rc_count Q e o m → rc_count Q e o u → (¬ SameRow Q u o) →
      Within Q e o u m → IntrinsicSum Q m u v → IntrinsicSum Q v u x → am_mul Q e o u u h →
      IntrinsicSum Q h e i → rc_count Q e o k → IntrinsicSum Q k e l → IntrinsicSum Q l l j →
      am_mul Q e o v j q → Within Q e o i q → CountDvd Q e o d x → am_mul Q e o x x a →
      IntrinsicSum Q a e b → IntrinsicSum Q x x r →
      (CountPrime Q e o b ↔
        (∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Within Q e o y m →
          am_mul Q e o y y c → IntrinsicSum Q c e s → CountCoprime Q e o b s) ∧
        ∀ t z, rc_count Q e o t → Within Q e o t k → IntrinsicSum Q r t z →
          ¬ ∃ y c s n g, rc_count Q e o y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧
            am_mul Q e o t z s ∧ IntrinsicSum Q x t n ∧ IntrinsicSum Q y e g ∧
            Smaller Q e o g n)) ∧
    (∀ p q, CountPrime Q e o p → (¬ CountDvd Q e o d p) → TurnRoot Q e o p →
      am_mul Q e o p p q → TurnRoot Q e o q) ∧
    (∀ p g q, CountPrime Q e o p → (¬ CountDvd Q e o d p) → TurnRoot Q e o p →
      IntrinsicSum Q p d g → am_mul Q e o p p q →
      ∃ y c s j, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ am_mul Q e o y y c ∧
        IntrinsicSum Q c e s ∧ CountDvd Q e o q s ∧ IntrinsicSum Q y y j ∧
        Smaller Q e o j q ∧
        (∀ z a b k, rc_count Q e o z → am_mul Q e o z z a → IntrinsicSum Q a e b →
          CountDvd Q e o q b → IntrinsicSum Q z z k → Smaller Q e o k q → SameRow Q z y) ∧
        (CountDvd Q e o g y ↔ ∃ x a, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
          CountDvd Q e o d x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e p)) ∧
    ((∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
      (∀ m, rc_count Q e o m → ∃ p g q y c s j, CountPrime Q e o p ∧ Smaller Q e o m p ∧
        (¬ CountDvd Q e o d p) ∧ TurnRoot Q e o p ∧ IntrinsicSum Q p d g ∧ am_mul Q e o p p q ∧
        rc_count Q e o y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s ∧
        IntrinsicSum Q y y j ∧ Smaller Q e o j q ∧ CountDvd Q e o g y)) ∧
    (∀ i m, IntrinsicSum Q l e i → rc_count Q e o m →
      ∃ p g q y c s j, CountPrime Q e o p ∧ Smaller Q e o m p ∧
        (¬ CountDvd Q e o d p) ∧ TurnRoot Q e o p ∧ CongruentCount Q e o i p l ∧
        IntrinsicSum Q p d g ∧ am_mul Q e o p p q ∧ rc_count Q e o y ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s ∧
        IntrinsicSum Q y y j ∧ Smaller Q e o j q ∧ ¬ CountDvd Q e o g y) ∧
    (∀ p q g m, CountPrime Q e o p → (¬ CountDvd Q e o d p) → TurnRoot Q e o p →
      am_mul Q e o p p q → IntrinsicSum Q p d g → rc_count Q e o m →
      ∃ h z c s x a b, rc_count Q e o h ∧ Smaller Q e o m h ∧ am_mul Q e o g h z ∧
        am_mul Q e o z z c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s ∧
        IntrinsicSum Q h h x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
        Smaller Q e o p x ∧ CountDvd Q e o p b ∧ (¬ CountPrime Q e o b) ∧
        ∀ r, CountPrime Q e o r → Smaller Q e o r p → ¬ CountDvd Q e o r b) ∧
    (∀ p k a m l v c s y j x, CountPrime Q e o p → rpow_at Q e o p k a →
      DivisorRead Q e o m l v → CountDvd Q e o v a → DivisorRead Q e o a c s →
      CountDvd Q e o m s → (¬ CountDvd Q e o d m) → rc_count Q e o y → am_mul Q e o y y m →
      IntrinsicSum Q k e j → am_mul Q e o j j x → CountDvd Q e o m x) ∧
    (∀ s j y c b p k a n, CountPrime Q e o s → (¬ CountDvd Q e o d s) →
      CongruentCount Q e o l j e → rpow_at Q e o s j y → DivisorRead Q e o y c b →
      CountPrime Q e o p → (¬ CountDvd Q e o d p) → rpow_at Q e o p k a →
      IntrinsicSum Q a a n → CountDvd Q e o b n → SameRow Q j e) ∧
    (∀ p k a h z m j u, CountPrime Q e o p → (¬ CountDvd Q e o d p) → rpow_at Q e o p k a →
      Within Q e o d k → (¬ CountDvd Q e o d a) → DivisorRead Q e o a h z → SameRow Q m z →
      DivisorRead Q e o m j u → (¬ CountDvd Q e o d m) → ¬ IntrinsicSum Q a a u) ∧
    (∀ n c s p k a m j u, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) → ¬ IntrinsicSum Q a a u) ∧
    (∀ n c s p k a m j u v, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
      rc_count Q e o v → am_mul Q e o a v u → Within Q e o t v) ∧
    (∀ n c s p k a m y z, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a →
      rc_count Q e o m → am_mul Q e o a m n → (¬ CountDvd Q e o p m) → am_mul Q e o t a y →
      IntrinsicSum Q m m z → Smaller Q e o y z) ∧
    (∀ n c s p k a h y, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) →
      CountDvd Q e o a n → am_mul Q e o a a h → am_mul Q e o t h y → Smaller Q e o y s) ∧
    (∀ p q j y c b k x a, CountPrime Q e o p → (¬ CountDvd Q e o d p) → (¬ SameRow Q p t) →
      CountPrime Q e o q → rpow_at Q e o q j y → DivisorRead Q e o y c b → CountDvd Q e o d j →
      rpow_at Q e o p k x → am_mul Q e o t x a → CountDvd Q e o t b → CountDvd Q e o b a →
      SameRow Q j d) ∧
    (∀ p k a u m j, CountPrime Q e o p → (¬ CountDvd Q e o d p) → (¬ SameRow Q p t) →
      rpow_at Q e o p k a → am_mul Q e o t a u → DivisorRead Q e o m j u →
      (¬ CountDvd Q e o d m) → (¬ CountDvd Q e o d u) →
      ∃ q r v i x z h b y c s, CountPrime Q e o q ∧ (¬ CountDvd Q e o d q) ∧
        (¬ SameRow Q q t) ∧ am_mul Q e o q q r ∧ am_mul Q e o r v m ∧
        IntrinsicSum Q q e i ∧ am_mul Q e o q i x ∧ IntrinsicSum Q x e z ∧
        rpow_at Q e o p h b ∧ am_mul Q e o t b z ∧ CountDvd Q e o p z ∧
        rc_count Q e o y ∧ am_mul Q e o y y v ∧ DivisorRead Q e o v c s ∧ CountDvd Q e o s a) ∧
    (∀ p q a u r i m x k g h s j b v, CountPrime Q e o p → CountPrime Q e o q →
      (¬ CountDvd Q e o d q) → rpow_at Q e o p a u → am_mul Q e o q q r →
      IntrinsicSum Q q e i → am_mul Q e o q i m → IntrinsicSum Q m e x → am_mul Q e o t u x →
      rpow_at Q e o p k g → DivisorRead Q e o g h s → CountDvd Q e o q s →
      IntrinsicSum Q k e j → rc_count Q e o b → IntrinsicSum Q b b j → rpow_at Q e o t j v →
      Within Q e o r v) ∧
    (∀ p k a h b j x y, CountPrime Q e o p → CongruentCount Q e o t p e → rpow_at Q e o p k a →
      DivisorRead Q e o a h b → IntrinsicSum Q k e j → am_mul Q e o t j x →
      am_mul Q e o t b y →
      ∃ n r i s, rpow_at Q e o p n r ∧ IntrinsicSum Q n e x ∧ CountDvd Q e o a r ∧
        DivisorRead Q e o r i s ∧ CountDvd Q e o y s) ∧
    (∀ p k a h b m c u z, CountPrime Q e o p → (¬ CountDvd Q e o d p) → (¬ SameRow Q p t) →
      rpow_at Q e o p k a → DivisorRead Q e o a h b → DivisorRead Q e o m c u →
      (¬ CountDvd Q e o d m) → (¬ CountDvd Q e o d u) → am_mul Q e o t a u →
      am_mul Q e o t b z → ¬ IntrinsicSum Q m m z) ∧
    (∀ n c s p k a m j u, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) → ¬ am_mul Q e o t a u) ∧
    (∀ g n c s p k a m j u v, IntrinsicSum Q l e g → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → rc_count Q e o v → am_mul Q e o a v u →
      Within Q e o g v ∧ ¬ CountDvd Q e o l v) ∧
    (∀ g n c s p k a m y z, IntrinsicSum Q l e g → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → CountDvd Q e o p a → rc_count Q e o m → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → am_mul Q e o g a y → IntrinsicSum Q m m z → Smaller Q e o y z) ∧
    (∀ g n c s p k a h y, IntrinsicSum Q l e g → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → (¬ SameRow Q k o) → CountDvd Q e o a n → am_mul Q e o a a h →
      am_mul Q e o g h y → Smaller Q e o y s) ∧
    (∀ h x a p g q z c s i b, rc_count Q e o h → IntrinsicSum Q h h x → am_mul Q e o x x a →
      IntrinsicSum Q a e p → IntrinsicSum Q p d g → am_mul Q e o p p q → am_mul Q e o g h z →
      am_mul Q e o z z c → IntrinsicSum Q c e s → am_mul Q e o h h i → IntrinsicSum Q i e b →
      am_mul Q e o q b s ∧ CountCoprime Q e o p b ∧ CountCoprime Q e o q b ∧
        (∀ r, CountPrime Q e o r → CountDvd Q e o r p →
          (¬ CountDvd Q e o r b) ∧ ∀ k j, CountMultiplicity Q e o r p k →
            IntrinsicSum Q k k j → CountMultiplicity Q e o r s j) ∧
        (CountPrime Q e o p → CountMultiplicity Q e o p s d)) ∧
    (∀ h x a p g z c s, rc_count Q e o h → (¬ SameRow Q h o) → IntrinsicSum Q h h x →
      am_mul Q e o x x a → IntrinsicSum Q a e p → IntrinsicSum Q p d g → am_mul Q e o g h z →
      am_mul Q e o z z c → IntrinsicSum Q c e s →
      (CountPrime Q e o p ↔ ∃ r t, CountPrime Q e o r ∧ CountDvd Q e o r s ∧
        IntrinsicSum Q r r t ∧ Smaller Q e o p t) ∧
      (∀ r t, CountPrime Q e o r → CountDvd Q e o r s →
        IntrinsicSum Q r r t → Smaller Q e o p t →
        SameRow Q r p ∧ CountMultiplicity Q e o r s d)) ∧
    (∀ p g q h x z a b c s r, rc_count Q e o p → (¬ SameRow Q p e) → (¬ CountDvd Q e o d p) →
      IntrinsicSum Q p d g → am_mul Q e o p p q → rc_count Q e o h → IntrinsicSum Q h h x →
      am_mul Q e o g h z → am_mul Q e o x x a → IntrinsicSum Q a e b → am_mul Q e o z z c →
      IntrinsicSum Q c e s → IntrinsicSum Q p p r → CountDvd Q e o q s →
      SameRow Q b p ∨ Smaller Q e o r x) ∧
    (∀ p g q h x z a b c s, rc_count Q e o p → (¬ SameRow Q p e) → (¬ CountDvd Q e o d p) →
      IntrinsicSum Q p d g → am_mul Q e o p p q → rc_count Q e o h → IntrinsicSum Q h h x →
      am_mul Q e o g h z → am_mul Q e o x x a → IntrinsicSum Q a e b → am_mul Q e o z z c →
      IntrinsicSum Q c e s → Smaller Q e o z q → (CountDvd Q e o q s ↔ SameRow Q b p)) ∧
    (∀ p g q, CountPrime Q e o p → (¬ CountDvd Q e o d p) → IntrinsicSum Q p d g →
      am_mul Q e o p p q →
      ((∃ z c s, rc_count Q e o z ∧ Smaller Q e o z q ∧ CountDvd Q e o g z ∧
        am_mul Q e o z z c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s) ↔
      (∃ x a, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ CountDvd Q e o d x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e p))) ∧
    ((∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
      (∀ m, rc_count Q e o m → ∃ p g q z c s, CountPrime Q e o p ∧ Smaller Q e o m p ∧
        (¬ CountDvd Q e o d p) ∧ IntrinsicSum Q p d g ∧ am_mul Q e o p p q ∧
        rc_count Q e o z ∧ Smaller Q e o z q ∧ CountDvd Q e o g z ∧
        am_mul Q e o z z c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s)) ∧
    (∀ p q h x a b v y t g z c s, rc_count Q e o p → (¬ SameRow Q p o) → am_mul Q e o p p q →
      rc_count Q e o h → IntrinsicSum Q h h x → am_mul Q e o x x a → IntrinsicSum Q a e b →
      rc_count Q e o v → am_mul Q e o p v b → rc_count Q e o y → am_mul Q e o p y t →
      IntrinsicSum Q t d g → am_mul Q e o g h z → am_mul Q e o z z c → IntrinsicSum Q c e s →
      (CountDvd Q e o q s ↔ CongruentCount Q e o p y v)) ∧
    (∀ p q h x a b v, CountPrime Q e o p → am_mul Q e o p p q → rc_count Q e o h →
      IntrinsicSum Q h h x → (¬ SameRow Q x o) → Smaller Q e o x p → am_mul Q e o x x a →
      IntrinsicSum Q a e b → rc_count Q e o v → am_mul Q e o p v b →
      Smaller Q e o v p ∧ OPLiftHit Q e o d h p q v ∧
      (∀ y, rc_count Q e o y → Smaller Q e o y p →
        (OPLiftHit Q e o d h p q y ↔ SameRow Q y v)) ∧
      (CountPrime Q e o b ↔ OPLiftHit Q e o d h p q e)) ∧
    (∀ g m, IntrinsicSum Q l e g → rc_count Q e o m →
      ∃ h x a b p q v i z c s, rc_count Q e o h ∧ IntrinsicSum Q h h x ∧ Smaller Q e o m x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ (¬ CountPrime Q e o b) ∧
        CountPrime Q e o p ∧ Smaller Q e o x p ∧ am_mul Q e o p p q ∧
        rc_count Q e o v ∧ am_mul Q e o p v b ∧ Smaller Q e o v p ∧ (¬ SameRow Q v e) ∧
        IntrinsicSum Q b d i ∧ am_mul Q e o i h z ∧ am_mul Q e o z z c ∧
        IntrinsicSum Q c e s ∧ CountMultiplicity Q e o p s d ∧
        OPLiftHit Q e o d h p q v ∧ (¬ OPLiftHit Q e o d h p q e) ∧
        ∀ y, rc_count Q e o y → Smaller Q e o y p →
          (OPLiftHit Q e o d h p q y ↔ SameRow Q y v)) ∧
    (∀ h x a b t g q z c s i n, rc_count Q e o h → IntrinsicSum Q h h x →
      am_mul Q e o x x a → IntrinsicSum Q a e b → rc_count Q e o t →
      IntrinsicSum Q t d g → am_mul Q e o t t q → am_mul Q e o g h z →
      am_mul Q e o z z c → IntrinsicSum Q c e s → am_mul Q e o h h i →
      IntrinsicSum Q i e n → (am_mul Q e o q n s ↔ SameRow Q t b)) ∧
    (∀ p h a m, CountPrime Q e o p → IntrinsicSum Q h e p → rc_count Q e o a →
      (¬ CountDvd Q e o p a) → rpow_at Q e o a h m → CongruentCount Q e o p m e) ∧
    (∀ m p q l n i x, CountPrime Q e o m → CountPrime Q e o p → CountPrime Q e o q →
      rpow_at Q e o q l n → DivisorRead Q e o n i x → IntrinsicSum Q l e m →
      CountDvd Q e o p x → (¬ SameRow Q p m) → CongruentCount Q e o m p e) ∧
    (∀ l g p q j y c b m k x a, rc_count Q e o l → IntrinsicSum Q l e g → CountPrime Q e o g →
      CountPrime Q e o p → (¬ CountDvd Q e o d p) → (¬ SameRow Q p g) → CountPrime Q e o q →
      CongruentCount Q e o g q e → rpow_at Q e o q j y → DivisorRead Q e o y c b →
      IntrinsicSum Q j e m → CountDvd Q e o g m → rpow_at Q e o p k x → am_mul Q e o g x a →
      CountDvd Q e o b a → SameRow Q j l) ∧
    (∀ g p q j y c b k x a, IntrinsicSum Q l e g → CountPrime Q e o p →
      (¬ CountDvd Q e o d p) → (¬ SameRow Q p g) → CountPrime Q e o q → rpow_at Q e o q j y →
      DivisorRead Q e o y c b → CountDvd Q e o d j → rpow_at Q e o p k x → am_mul Q e o g x a →
      CountDvd Q e o g b → CountDvd Q e o b a → SameRow Q j l) ∧
    (∀ m p q a u r n i x k g h s j b v, IntrinsicSum Q l e m → CountPrime Q e o p →
      CountPrime Q e o q → (¬ CountDvd Q e o d q) → rpow_at Q e o p a u → am_mul Q e o q q r →
      rpow_at Q e o q l n → DivisorRead Q e o n i x → am_mul Q e o m u x →
      rpow_at Q e o p k g → DivisorRead Q e o g h s → CountDvd Q e o q s →
      IntrinsicSum Q k e j → rc_count Q e o b → IntrinsicSum Q b b j → rpow_at Q e o m j v →
      Within Q e o r v) ∧
    (∀ q p k a h b m c u y z j r v, IntrinsicSum Q l e q → CountPrime Q e o p →
      (¬ CountDvd Q e o d p) → CongruentCount Q e o q p e → rpow_at Q e o p k a →
      DivisorRead Q e o a h b → DivisorRead Q e o m c u → rc_count Q e o y →
      am_mul Q e o y y m → (¬ CountDvd Q e o d m) → am_mul Q e o q a u → am_mul Q e o q b z →
      IntrinsicSum Q m m z → IntrinsicSum Q k e j → am_mul Q e o q q r → am_mul Q e o q r v →
      CountDvd Q e o v j ∧ CountDvd Q e o d j) ∧
    (∀ t d p k a h b j x y, CountPrime Q e o t → rc_count Q e o d → IntrinsicSum Q d e t →
      CountPrime Q e o p → CongruentCount Q e o t p e → rpow_at Q e o p k a →
      DivisorRead Q e o a h b → IntrinsicSum Q k e j → am_mul Q e o t j x →
      am_mul Q e o t b y →
      ∃ n r i s, rpow_at Q e o p n r ∧ IntrinsicSum Q n e x ∧ CountDvd Q e o a r ∧
        DivisorRead Q e o r i s ∧ CountDvd Q e o y s) ∧
    (∀ g p k a u m j, IntrinsicSum Q l e g → CountPrime Q e o p → (¬ CountDvd Q e o d p) →
      (¬ SameRow Q p g) → rpow_at Q e o p k a → am_mul Q e o g a u → DivisorRead Q e o m j u →
      (¬ CountDvd Q e o d m) → (¬ CountDvd Q e o d u) →
      ∃ q r v i z h b y c s, CountPrime Q e o q ∧ (¬ CountDvd Q e o d q) ∧
        (¬ SameRow Q q g) ∧ rpow_at Q e o q l r ∧ am_mul Q e o r v m ∧
        DivisorRead Q e o r i z ∧ rpow_at Q e o p h b ∧ am_mul Q e o g b z ∧
        CountDvd Q e o p z ∧ rc_count Q e o y ∧ am_mul Q e o y y v ∧
        DivisorRead Q e o v c s ∧ CountDvd Q e o s a) ∧
    (∀ g p k a h b m c u z, IntrinsicSum Q l e g → CountPrime Q e o p →
      (¬ CountDvd Q e o d p) → (¬ SameRow Q p g) → rpow_at Q e o p k a →
      DivisorRead Q e o a h b → DivisorRead Q e o m c u → (¬ CountDvd Q e o d m) →
      (¬ CountDvd Q e o d u) → am_mul Q e o g a u → am_mul Q e o g b z → ¬ IntrinsicSum Q m m z) ∧
    (∀ g n c s p k a m j u, IntrinsicSum Q l e g → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → ¬ am_mul Q e o g a u) ∧
    (∀ g n c s p k a m j u v, IntrinsicSum Q l e g → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → rc_count Q e o v → am_mul Q e o a v u → Smaller Q e o g v) ∧
    (∀ g n c s p k a h y, IntrinsicSum Q l e g → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → (¬ SameRow Q k o) → CountDvd Q e o a n → am_mul Q e o a a h →
      am_mul Q e o t h y → Smaller Q e o y n) ∧
    (∀ x a b p q d r s, rc_count Q e o x → am_mul Q e o x x a → IntrinsicSum Q a e b →
      rc_count Q e o p → (¬ SameRow Q p e) → rc_count Q e o q → (¬ SameRow Q q e) →
      am_mul Q e o p q b → rc_count Q e o d → (¬ SameRow Q d o) → CountDvd Q e o d x →
      CongruentCount Q e o d p e → am_mul Q e o d d r → am_mul Q e o d r s →
      Within Q e o s a ∧ (SameRow Q a s → IntrinsicSum Q d e p ∨ IntrinsicSum Q d e q)) ∧
    (∀ x a b d r s, rc_count Q e o x → am_mul Q e o x x a → IntrinsicSum Q a e b →
      rc_count Q e o d → (¬ SameRow Q d o) → CountDvd Q e o d x → am_mul Q e o d d r →
      am_mul Q e o d r s → Smaller Q e o a s →
      (CountPrime Q e o b ↔
        ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b ∧ CongruentCount Q e o d p e)) ∧
    (∀ x a b d r, am_mul Q e o x x a → IntrinsicSum Q a e b → rc_count Q e o d →
      (¬ SameRow Q d o) → (¬ SameRow Q d e) → CountDvd Q e o d x → am_mul Q e o d d r →
      am_mul Q e o d r a →
      (∃ t, rc_count Q e o t ∧ am_mul Q e o t t d ∧ am_mul Q e o t d x) ∧
        ¬ CountPrime Q e o b) ∧
    ((∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
      (∀ m, rc_count Q e o m → ∃ x a b d r s p, rc_count Q e o x ∧ Smaller Q e o m x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
        rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ CountDvd Q e o d x ∧
        am_mul Q e o d d r ∧ am_mul Q e o d r s ∧ Smaller Q e o a s ∧
        CountPrime Q e o p ∧ CountDvd Q e o p b ∧ CongruentCount Q e o d p e)) ∧
    (∀ p a k r x c b m, CountPrime Q e o p → (¬ CountDvd Q e o d p) → rc_count Q e o a →
      rpow_at Q e o d k r → rpow_at Q e o a r x → am_mul Q e o x x c → IntrinsicSum Q c e b →
      CountDvd Q e o p b → am_mul Q e o l r m → CongruentCount Q e o m p e) ∧
    (∀ m, rc_count Q e o m →
      ∃ k r a x u b g v s, rpow_at Q e o d k r ∧ Smaller Q e o m r ∧
        rc_count Q e o a ∧ rpow_at Q e o a r x ∧ rc_count Q e o x ∧
        CountDvd Q e o d x ∧ Smaller Q e o m x ∧ am_mul Q e o x x u ∧
        IntrinsicSum Q u e b ∧ (¬ CountPrime Q e o b) ∧
        am_mul Q e o l r g ∧ Smaller Q e o m g ∧ CountDvd Q e o g x ∧
        am_mul Q e o g g v ∧ am_mul Q e o g v s ∧ Within Q e o s u ∧
        (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b) ∧
        ∀ p, CountPrime Q e o p → CountDvd Q e o p b →
          Smaller Q e o g p ∧ CongruentCount Q e o g p e) ∧
    (∀ m c s p v q z x y, DivisorRead Q e o m c s → (¬ CountDvd Q e o d m) →
      CountPrime Q e o p → rc_count Q e o v → (¬ SameRow Q v o) → am_mul Q e o p v s →
      IntrinsicSum Q p e q → am_mul Q e o q v z → IntrinsicSum Q m m z → am_mul Q e o d p x →
      am_mul Q e o t v y → Smaller Q e o x y) ∧
    (∀ g n c s p a b z, IntrinsicSum Q l e g → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p → CountDvd Q e o p n →
      am_mul Q e o p p a → am_mul Q e o a p b → am_mul Q e o t n z → Smaller Q e o b z) ∧
    (∀ x a b d t u r g k y h l m p, rc_count Q e o x → am_mul Q e o x x a →
      IntrinsicSum Q a e b → rc_count Q e o d → (¬ SameRow Q d o) → rc_count Q e o t →
      am_mul Q e o d t x → am_mul Q e o t t u → IntrinsicSum Q d e r → rc_count Q e o g →
      IntrinsicSum Q g e k → am_mul Q e o g r y → Within Q e o y u → am_mul Q e o k k h →
      am_mul Q e o k d l → IntrinsicSum Q u h m → Within Q e o m l → rc_count Q e o p →
      (¬ SameRow Q p e) → CountDvd Q e o p b → CongruentCount Q e o d p e → SameRow Q p b) ∧
    (∀ x a b d t u r g k y h l m, rc_count Q e o x → am_mul Q e o x x a →
      IntrinsicSum Q a e b → rc_count Q e o d → (¬ SameRow Q d o) → rc_count Q e o t →
      am_mul Q e o d t x → am_mul Q e o t t u → IntrinsicSum Q d e r → rc_count Q e o g →
      IntrinsicSum Q g e k → am_mul Q e o g r y → Within Q e o y u → am_mul Q e o k k h →
      am_mul Q e o k d l → IntrinsicSum Q u h m → Within Q e o m l →
      (CountPrime Q e o b ↔
        ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b ∧ CongruentCount Q e o d p e)) ∧
    (∀ s k h d t x u a b, rc_count Q e o s → (¬ SameRow Q s o) → (¬ SameRow Q s e) →
      am_mul Q e o s s k → am_mul Q e o k k h → IntrinsicSum Q h k d → am_mul Q e o k s t →
      am_mul Q e o d t x → am_mul Q e o t t u → am_mul Q e o x x a → IntrinsicSum Q a e b →
      Smaller Q e o d u ∧
      (∀ p q, rc_count Q e o p → CountDvd Q e o p q → CountDvd Q e o q b →
        CongruentCount Q e o d p q → SameRow Q p q ∨ (SameRow Q p e ∧ SameRow Q q b)) ∧
      (CountPrime Q e o b ↔
        ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b ∧ CongruentCount Q e o d p e)) ∧
    (∀ m, rc_count Q e o m →
      ∃ s k h d t x u a b, rc_count Q e o s ∧ Smaller Q e o m s ∧
        am_mul Q e o s s k ∧ am_mul Q e o k k h ∧ IntrinsicSum Q h k d ∧
        am_mul Q e o k s t ∧ am_mul Q e o d t x ∧ am_mul Q e o t t u ∧
        rc_count Q e o d ∧ Smaller Q e o m d ∧ Smaller Q e o d u ∧
        rc_count Q e o x ∧ CountEven Q e o x ∧ Smaller Q e o m x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
        (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b) ∧
        (∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p b) ∧
        (∀ p q, rc_count Q e o p → CountDvd Q e o p q → CountDvd Q e o q b →
          CongruentCount Q e o d p q → SameRow Q p q ∨ (SameRow Q p e ∧ SameRow Q q b)) ∧
        (CountPrime Q e o b ↔
          ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b ∧ CongruentCount Q e o d p e)) ∧
    (∀ a k, rc_count Q e o a → (¬ SameRow Q a o) → CountDvd Q e o d a → rc_count Q e o k →
      ∃ b j i r m x c n, rpow_at Q e o d k b ∧ am_mul Q e o d b j ∧
        am_mul Q e o d j i ∧ am_mul Q e o d i r ∧ am_mul Q e o l r m ∧
        rpow_at Q e o a r x ∧ am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧
        CountDvd Q e o m x ∧ (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p n) ∧
        (∀ p, CountPrime Q e o p → CountDvd Q e o p n → CongruentCount Q e o m p e) ∧
        ∀ v u, rc_count Q e o v → am_mul Q e o m v x → am_mul Q e o v v u →
          CountDvd Q e o m u ∧
          ∀ z g q y h s f', IntrinsicSum Q m e z → rc_count Q e o g →
            IntrinsicSum Q g e q → am_mul Q e o g z y → Within Q e o y u →
            am_mul Q e o q q h → am_mul Q e o q m s → IntrinsicSum Q u h f' →
            ¬ Within Q e o f' s) ∧
    (∀ p a b, rc_count Q e o p → (¬ SameRow Q p o) → rc_count Q e o a → (¬ SameRow Q a o) →
      am_mul Q e o a p b → (CountCover Q e o p ↔ OPImmediate Q e o a b)) ∧
    (∀ x a p m, rc_count Q e o x → (¬ SameRow Q x o) → am_mul Q e o x x a →
      IntrinsicSum Q a e p → rc_count Q e o m →
      ∃ y b n t q, rc_count Q e o y ∧ Smaller Q e o m y ∧ Smaller Q e o x y ∧
        am_mul Q e o y y b ∧ IntrinsicSum Q b e n ∧
        rc_count Q e o t ∧ Smaller Q e o m t ∧ am_mul Q e o p t n ∧
        (CountCover Q e o p ↔ OPImmediate Q e o t n) ∧ (¬ CountCover Q e o n) ∧
        (∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d m →
          CongruentCount Q e o d x y ∧ CongruentCount Q e o d p n ∧
          CongruentCount Q e o d t e ∧ (CountDvd Q e o d p ↔ CountDvd Q e o d n)) ∧
        rc_count Q e o q ∧ Smaller Q e o m q ∧ Smaller Q e o p q ∧
        CountDvd Q e o q t ∧ CountCover Q e o q ∧
        (∀ r, rc_count Q e o r → (¬ SameRow Q r e) → CountDvd Q e o r t → Within Q e o q r) ∧
        ∃ A B, pmv_pair Q A B ∧ A e q ∧
          ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A)) ∧
    (∀ x a p q z c s, rc_count Q e o x → am_mul Q e o x x a → IntrinsicSum Q a e p →
      rc_count Q e o q → Smaller Q e o p q → rc_count Q e o z → am_mul Q e o z z c →
      IntrinsicSum Q c e s →
      ((CountCover Q e o q ∧ CountDvd Q e o q s) ↔
      ∀ m, rc_count Q e o m →
        ∃ y b n t, rc_count Q e o y ∧ Smaller Q e o x y ∧ Smaller Q e o m y ∧
          am_mul Q e o y y b ∧ IntrinsicSum Q b e n ∧ rc_count Q e o t ∧
          am_mul Q e o p t n ∧ CountDvd Q e o q t ∧ CongruentCount Q e o q y z ∧
          ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Smaller Q e o d q →
            CongruentCount Q e o d x y ∧ CongruentCount Q e o d p n ∧
            CongruentCount Q e o d t e ∧ (CountDvd Q e o d p ↔ CountDvd Q e o d n))) ∧
    (∀ x h y a b n q, rc_count Q e o x → rc_count Q e o h → (¬ SameRow Q h o) →
      IntrinsicSum Q x h y → IntrinsicSum Q h e a → (¬ SameRow Q y e) → am_mul Q e o y y b →
      IntrinsicSum Q b e n → rc_count Q e o q →
      (∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Smaller Q e o d q →
        CongruentCount Q e o d x y) →
      Within Q e o q a ∧ Smaller Q e o q n ∧
        (CountDvd Q e o q n → (¬ SameRow Q q e) → ¬ CountCover Q e o n)) ∧
    (∀ n c s p a b, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → CountPrime Q e o p →
      am_mul Q e o p p a → am_mul Q e o a p b →
      ((IntrinsicSum Q n n s ∧ CountDvd Q e o p n ∧ Within Q e o s b) ↔
        OPDivisorCycle Q e o n p)) ∧
    (∀ n c s p a b, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → CountPrime Q e o p →
      am_mul Q e o p p a → am_mul Q e o a p b → OPDivisorCycle Q e o n p →
      IntrinsicSum Q n n s ∧ CountDvd Q e o p n ∧ Smaller Q e o s b) ∧
    (∀ g i y n c s p a b j z, IntrinsicSum Q l e g → IntrinsicSum Q t t i →
      IntrinsicSum Q i e y → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
      am_mul Q e o a p b → am_mul Q e o t b j → am_mul Q e o y n z → Smaller Q e o j z) ∧
    (∀ z a t u v b c, rc_count Q e o z → am_mul Q e o z z a → IntrinsicSum Q a e t →
      rc_count Q e o u → Smaller Q e o e u → rc_count Q e o v → Smaller Q e o e v →
      am_mul Q e o u u b → am_mul Q e o v v c → IntrinsicSum Q b c t → ¬ CountCover Q e o t) ∧
    (∀ x a p l h y c v t z g, rc_count Q e o x → (¬ SameRow Q x o) → am_mul Q e o x x a →
      IntrinsicSum Q a e p → rc_count Q e o l → Smaller Q e o e l → am_mul Q e o p l h →
      IntrinsicSum Q x h y → IntrinsicSum Q x y c → am_mul Q e o l c v → IntrinsicSum Q v e t →
      rc_count Q e o z → am_mul Q e o z z g → IntrinsicSum Q g e t → ¬ CountCover Q e o t) ∧
    (∀ x a n, rc_count Q e o x → (¬ SameRow Q x o) → CountDvd Q e o d x → am_mul Q e o x x a →
      IntrinsicSum Q a e n →
      (CountCover Q e o n ↔
        ∀ u v r s, rc_count Q e o u → Smaller Q e o e u → rc_count Q e o v → Smaller Q e o e v →
          am_mul Q e o u u r → am_mul Q e o v v s → ¬ IntrinsicSum Q r s n)) ∧
    (∀ u v b y k, rc_count Q e o u → rc_count Q e o v → rc_count Q e o b → rc_count Q e o y →
      rc_count Q e o k → OPGapStep Q e o u v b y k →
      (OPGapState Q e o u v b ↔ OPGapState Q e o u y k)) ∧
    (∀ u v k, rc_count Q e o u → (¬ SameRow Q u o) → rc_count Q e o v → rc_count Q e o k →
      Within Q e o u v → OPGapState Q e o u v k →
      ∃ c b, rc_count Q e o c ∧ rc_count Q e o b ∧ Smaller Q e o b k ∧
        OPGapState Q e o u c b ∧ OPGapStep Q e o u c b v k) ∧
    (∀ u v k, rc_count Q e o u → rc_count Q e o v → rc_count Q e o k →
      (OPGapState Q e o u v k ↔ OPGapGenerated Q e o u v k)) ∧
    (∀ y c n, rc_count Q e o y → (¬ SameRow Q y o) → CountDvd Q e o d y → am_mul Q e o y y c →
      IntrinsicSum Q c e n → CountCover Q e o n ∨ OPGapHit Q e o y (OPGapState Q e o)) ∧
    (∀ y c n, rc_count Q e o y → (¬ SameRow Q y o) → CountDvd Q e o d y → am_mul Q e o y y c →
      IntrinsicSum Q c e n →
      (CountCover Q e o n ↔ ¬ OPGapHit Q e o y (OPGapState Q e o)) ∧
        (CountCover Q e o n ↔ ¬ OPGapHit Q e o y (OPGapGenerated Q e o))) ∧
    (((∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
      (∀ m, rc_count Q e o m → ∃ x, rc_count Q e o x ∧ Smaller Q e o m x ∧
        CountEven Q e o x ∧ ¬ OPGapHit Q e o x (OPGapGenerated Q e o)))) ∧
    (∀ i l r y u v k a x h, IntrinsicSum Q t t i → rc_count Q e o l → (¬ SameRow Q l o) →
      am_mul Q e o l l r → am_mul Q e o i r y → rc_count Q e o u → (¬ SameRow Q u o) →
      rc_count Q e o v → rc_count Q e o k → IntrinsicSum Q k u a → IntrinsicSum Q a v y →
      OPGapState Q e o u v k → am_mul Q e o u u x → rc_count Q e o h → IntrinsicSum Q h e x →
      (¬ SameRow Q h o) ∧ ¬ CountDvd Q e o h l) ∧
    (∀ i m, IntrinsicSum Q t t i → rc_count Q e o m →
      ∃ l r y b n, rc_count Q e o l ∧ am_mul Q e o l l r ∧ am_mul Q e o i r y ∧
        rc_count Q e o y ∧ Smaller Q e o m y ∧ CountEven Q e o y ∧
        am_mul Q e o y y b ∧ IntrinsicSum Q b e n ∧ (¬ CountCover Q e o n) ∧
        OPGapHit Q e o y (OPGapGenerated Q e o) ∧
        (∀ p, rc_count Q e o p → Within Q e o p m → CountDvd Q e o p n → SameRow Q p e) ∧
        ∀ u v k a, rc_count Q e o u → (¬ SameRow Q u o) → rc_count Q e o v →
          (¬ SameRow Q v o) → rc_count Q e o k → IntrinsicSum Q k u a →
          IntrinsicSum Q a v y → OPGapState Q e o u v k →
          Smaller Q e o m u ∧ Smaller Q e o m v) ∧
    (∀ m b g, rc_count Q e o m → rc_count Q e o b → rc_count Q e o g →
      ∃ x z, rc_count Q e o x ∧ Smaller Q e o b x ∧ IntrinsicSum Q x g z ∧
        OPGapClear Q e o m x z) ∧
    (∀ m b g x, rc_count Q e o m → rc_count Q e o b → rc_count Q e o g → rc_count Q e o x →
      ∃ y z, rc_count Q e o y ∧ Smaller Q e o b y ∧ IntrinsicSum Q y g z ∧
        OPGapClear Q e o m y z ∧
        ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d m →
          CongruentCount Q e o d x y ∧
          ∀ i u v j k p q, rc_count Q e o i →
            IntrinsicSum Q x i u → IntrinsicSum Q y i v →
            am_mul Q e o u u j → am_mul Q e o v v k → IntrinsicSum Q j e p → IntrinsicSum Q k e q →
            (CountDvd Q e o d p ↔ CountDvd Q e o d q)) ∧
    (∀ r k a q j y h b n, CountPrime Q e o r → (¬ CountDvd Q e o r d) → rpow_at Q e o r k a →
      CountPrime Q e o q → rpow_at Q e o q j y → DivisorRead Q e o y h b →
      IntrinsicSum Q j e n → CountDvd Q e o b a → ¬ CountDvd Q e o r n) ∧
    (∀ r k a p x c s, CountPrime Q e o r → (¬ CountDvd Q e o r d) → rpow_at Q e o r k a →
      am_mul Q e o r r p → DivisorRead Q e o x c s → CountDvd Q e o s a →
      OPExactDonor Q e o r x ∨ OPFreePeriod Q e o r p x) ∧
    (∀ r k a h b p x q t, CountPrime Q e o r → (¬ CountDvd Q e o r d) → rpow_at Q e o r k a →
      DivisorRead Q e o a h b → CountPrime Q e o p → SameRow Q b p → rc_count Q e o x →
      IntrinsicSum Q p e q → IntrinsicSum Q x x q → am_mul Q e o r r t →
      CongruentCount Q e o r x e ∧ ¬ CongruentCount Q e o t x e) ∧
    (∀ n c s p a b, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a → am_mul Q e o a p b →
      Within Q e o s b →
      ∃ r k y h g x j u q m, CountPrime Q e o r ∧ rpow_at Q e o r k y ∧
        DivisorRead Q e o y h g ∧ SameRow Q g p ∧ DivisorRead Q e o x j u ∧ SameRow Q u y ∧
        IntrinsicSum Q p e q ∧ IntrinsicSum Q x x q ∧ am_mul Q e o y x m ∧
        am_mul Q e o p m n ∧ OPExactDonor Q e o r x) ∧
    (∀ r k a h b p x c u n, CountPrime Q e o r → (¬ CountDvd Q e o r d) → rpow_at Q e o r k a →
      DivisorRead Q e o a h b → CountPrime Q e o p → SameRow Q b p → DivisorRead Q e o x c u →
      SameRow Q u a → IntrinsicSum Q p e n → IntrinsicSum Q x x n → (¬ CountDvd Q e o d x) →
      OPTwoDonors Q e o r x) ∧
    (∀ n c s p a b, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a → am_mul Q e o a p b →
      Within Q e o s b →
      ∃ r k y h g x j u q m, CountPrime Q e o r ∧ rpow_at Q e o r k y ∧
        DivisorRead Q e o y h g ∧ SameRow Q g p ∧ DivisorRead Q e o x j u ∧ SameRow Q u y ∧
        IntrinsicSum Q p e q ∧ IntrinsicSum Q x x q ∧ am_mul Q e o y x m ∧
        am_mul Q e o p m n ∧ OPTwoDonors Q e o r x) ∧
    (∀ x c s r, DivisorRead Q e o x c s →
      ∃ d u, rc_count Q e o d ∧ rc_count Q e o u ∧ OPWeightScan Q e o r x d u) ∧
    (∀ r k a t x c s i u, CountPrime Q e o r → (¬ CountDvd Q e o r d) → rpow_at Q e o r k a →
      am_mul Q e o r r t → DivisorRead Q e o x c s → CountDvd Q e o s a →
      OPWeightScan Q e o r x i u → OPScaledCorrection Q e o r t x i u) ∧
    (∀ r k a h b p x c s n i u v, CountPrime Q e o r → (¬ CountDvd Q e o r d) →
      rpow_at Q e o r k a → DivisorRead Q e o a h b → CountPrime Q e o p → SameRow Q b p →
      DivisorRead Q e o x c s → SameRow Q s a → IntrinsicSum Q p e n → IntrinsicSum Q x x n →
      (¬ CountDvd Q e o d x) → OPWeightScan Q e o r x i u → IntrinsicSum Q u u v →
      (¬ CountDvd Q e o r i) ∧ CongruentCount Q e o r i v ∧
      ∃ l z, rc_count Q e o l ∧ (¬ SameRow Q l o) ∧ am_mul Q e o r l z ∧
        IntrinsicSum Q i z v ∧ Within Q e o r z) ∧
    (∀ n c s p a b, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a → am_mul Q e o a p b →
      Within Q e o s b →
      ∃ r k y h g x j u q m i v z, CountPrime Q e o r ∧ rpow_at Q e o r k y ∧
        DivisorRead Q e o y h g ∧ SameRow Q g p ∧ DivisorRead Q e o x j u ∧ SameRow Q u y ∧
        IntrinsicSum Q p e q ∧ IntrinsicSum Q x x q ∧ am_mul Q e o y x m ∧
        am_mul Q e o p m n ∧ OPTwoDonors Q e o r x ∧
        OPWeightScan Q e o r x i v ∧ IntrinsicSum Q v v z ∧
        (¬ CountDvd Q e o r i) ∧ CongruentCount Q e o r i z ∧
        ∃ w' b', rc_count Q e o w' ∧ (¬ SameRow Q w' o) ∧ am_mul Q e o r w' b' ∧
          IntrinsicSum Q i b' z ∧ Within Q e o r b') ∧
    (∀ r l x d u, CountPrime Q e o r → rc_count Q e o l → IntrinsicSum Q l e r →
      OPWeightScan Q e o r x d u → CountDvd Q e o d l) ∧
    (∀ r x q j y h b s z, CountPrime Q e o r → (¬ CountDvd Q e o d x) →
      (¬ CountDvd Q e o d r) → OPTwoDonors Q e o r x → CountPrime Q e o q →
      CountDvd Q e o q x → rpow_at Q e o q j y → DivisorRead Q e o y h b → SameRow Q b r →
      IntrinsicSum Q j e s → rpow_at Q e o q l z →
      CountPrime Q e o s ∧ Within Q e o l j ∧ Smaller Q e o z r) ∧
    (∀ i r x v c a, IntrinsicSum Q t t i → CountPrime Q e o r → (¬ CountDvd Q e o d x) →
      (¬ CountDvd Q e o d r) → OPTwoDonors Q e o r x → rpow_at Q e o t i v →
      DivisorRead Q e o v c a → Within Q e o a r) ∧
    (∀ n c s p a b, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a → am_mul Q e o a p b →
      ∃ i v j y g h u z, IntrinsicSum Q t t i ∧ rpow_at Q e o t i v ∧
        DivisorRead Q e o v j y ∧ rc_count Q e o g ∧ IntrinsicSum Q g g h ∧
        IntrinsicSum Q h e y ∧ am_mul Q e o g b u ∧ am_mul Q e o y n z ∧ Smaller Q e o u z) ∧
    (∀ x a p, rc_count Q e o x → (¬ SameRow Q x o) → am_mul Q e o x x a →
      IntrinsicSum Q a e p →
      (CountCover Q e o p ↔ ∀ m, rc_count Q e o m →
        ∃ v, rc_count Q e o v ∧ Smaller Q e o x v ∧ Smaller Q e o m v ∧ CountDvd Q e o p v ∧
          OPOffAgreement Q e o p m x v)) ∧
    (∀ x a p l y g h m b, rc_count Q e o x → (¬ SameRow Q x o) → am_mul Q e o x x a →
      IntrinsicSum Q a e p → CountDvd Q e o d x → rc_count Q e o l → (¬ SameRow Q l o) →
      IntrinsicSum Q x l y → rc_count Q e o g → (¬ SameRow Q g o) → IntrinsicSum Q g e h →
      IntrinsicSum Q g t m → am_mul Q e o g h b → OPOffAgreement Q e o p m x y → Within Q e o b l) ∧
    (∀ x a p, rc_count Q e o x → (¬ SameRow Q x o) → am_mul Q e o x x a →
      IntrinsicSum Q a e p →
      (CountCover Q e o p ↔
        ∃ h y, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧ IntrinsicSum Q x h y ∧ CountDvd Q e o p y ∧
          ∀ r, rc_count Q e o r → (¬ SameRow Q r o) → Within Q e o r x → CountDvd Q e o r h)) ∧
    (∀ m b n a p, rc_count Q e o m → (¬ SameRow Q m o) → am_mul Q e o m m b →
      IntrinsicSum Q b e n → OPRowProduct Q e o (OPResidueBand Q e o m) m a →
      rc_count Q e o p → (¬ SameRow Q p o) → (¬ SameRow Q p e) → Within Q e o p n →
      (CountCoprime Q e o a p ↔ Smaller Q e o m p ∧ CountCover Q e o p)) ∧
    (∀ m, rc_count Q e o m → ∃ v, rc_count Q e o v ∧ OPBandValue Q e o m v) ∧
    (∀ m v x b p, OPBandValue Q e o m v → rc_count Q e o x → (¬ SameRow Q x o) →
      Within Q e o x m → am_mul Q e o x x b → IntrinsicSum Q b e p →
      (CongruentCount Q e o p v e ↔ Smaller Q e o m p ∧ CountCover Q e o p)) ∧
    (∀ m v n u x b p, OPBandValue Q e o m v → OPBandValue Q e o n u → rc_count Q e o x →
      (¬ SameRow Q x o) → Within Q e o x m → Within Q e o x n → am_mul Q e o x x b →
      IntrinsicSum Q b e p → CongruentCount Q e o p v e →
      (CongruentCount Q e o p u e ↔ Smaller Q e o n p)) ∧
    ((∀ j, rc_count Q e o j → ∃ x b p, rc_count Q e o x ∧ Smaller Q e o j x ∧
        am_mul Q e o x x b ∧ IntrinsicSum Q b e p ∧ CountPrime Q e o p) ↔
      (∀ j, rc_count Q e o j → ∃ m v x b p, rc_count Q e o m ∧ Smaller Q e o j m ∧
        OPBandValue Q e o m v ∧ OPResidueBand Q e o m x ∧
        am_mul Q e o x x b ∧ IntrinsicSum Q b e p ∧ CongruentCount Q e o p v e)) ∧
    (∀ r k a q j y c b h, CountPrime Q e o r → (¬ CountDvd Q e o r d) → rpow_at Q e o r k a →
      CountPrime Q e o q → rpow_at Q e o q j y → DivisorRead Q e o y c b → (¬ SameRow Q j o) →
      CountDvd Q e o b a → IntrinsicSum Q j e h → CountPrime Q e o h) ∧
    (∀ r k a x c s q j h, CountPrime Q e o r → (¬ CountDvd Q e o r d) → rpow_at Q e o r k a →
      DivisorRead Q e o x c s → CountDvd Q e o s a → CongruentCount Q e o r x e →
      CountPrime Q e o q → CountDvd Q e o q x → CountMultiplicity Q e o q x j →
      IntrinsicSum Q j e h →
      CountPrime Q e o h ∧ ∃ z, CountPrime Q e o z ∧ CountDvd Q e o z x ∧
        CountMultiplicity Q e o z x j ∧ ¬ SameRow Q q z) ∧
    (∀ r k a t x c s q j y h b, CountPrime Q e o r → (¬ CountDvd Q e o r d) →
      rpow_at Q e o r k a → am_mul Q e o r r t → DivisorRead Q e o x c s → CountDvd Q e o s a →
      CongruentCount Q e o r x e → CountPrime Q e o q → CountDvd Q e o q x →
      CountMultiplicity Q e o q x j → rpow_at Q e o q j y → DivisorRead Q e o y h b →
      SameRow Q b r →
      ∃ z n l v, CountPrime Q e o z ∧ CountDvd Q e o z x ∧ CountMultiplicity Q e o z x j ∧
        Smaller Q e o q z ∧ rpow_at Q e o z j n ∧ DivisorRead Q e o n l v ∧ CountDvd Q e o t v) ∧
    (∀ r k a l x c s z, CountPrime Q e o r → rpow_at Q e o r k a → rc_count Q e o l →
      IntrinsicSum Q l e r → DivisorRead Q e o x c s → CountDvd Q e o s a →
      am_mul Q e o x x z → CongruentCount Q e o l z x) ∧
    (∀ r k a h b p x c s n l g z, CountPrime Q e o r → rpow_at Q e o r k a →
      DivisorRead Q e o a h b → CountPrime Q e o p → SameRow Q b p → DivisorRead Q e o x c s →
      SameRow Q s a → IntrinsicSum Q p e n → IntrinsicSum Q x x n → rc_count Q e o l →
      IntrinsicSum Q l e r → IntrinsicSum Q k e g → am_mul Q e o g g z →
      CountPrime Q e o g ∧ CongruentCount Q e o l z e ∧ Smaller Q e o r z) ∧
    (∀ r k a h b p n g u l q, CountPrime Q e o r → rpow_at Q e o r k a →
      DivisorRead Q e o a h b → SameRow Q b p → IntrinsicSum Q p e n → IntrinsicSum Q k e g →
      IntrinsicSum Q g e u → IntrinsicSum Q l e r → rc_count Q e o q → (¬ SameRow Q q o) →
      CountDvd Q e o q l → (CountDvd Q e o q n ↔ CountDvd Q e o q u)) ∧
    (∀ r k a h b p n x g u l q, CountPrime Q e o r → rpow_at Q e o r k a →
      DivisorRead Q e o a h b → SameRow Q b p → IntrinsicSum Q p e n → IntrinsicSum Q x x n →
      IntrinsicSum Q k e g → IntrinsicSum Q g e u → IntrinsicSum Q l e r →
      OPExactAt Q e o r x q → CountDvd Q e o q l ∧ CountDvd Q e o q u) ∧
    (∀ n c s p a b, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a → am_mul Q e o a p b →
      Within Q e o s b →
      ∃ r k y h g x j u q m i v z f' t', CountPrime Q e o r ∧ rpow_at Q e o r k y ∧
        DivisorRead Q e o y h g ∧ SameRow Q g p ∧ DivisorRead Q e o x j u ∧ SameRow Q u y ∧
        IntrinsicSum Q p e q ∧ IntrinsicSum Q x x q ∧ am_mul Q e o y x m ∧
        am_mul Q e o p m n ∧ OPTwoDonors Q e o r x ∧
        rc_count Q e o i ∧ IntrinsicSum Q i e r ∧ IntrinsicSum Q k e v ∧
        IntrinsicSum Q v e z ∧ am_mul Q e o v v f' ∧ am_mul Q e o r r t' ∧
        CountPrime Q e o v ∧ CongruentCount Q e o i f' e ∧ Smaller Q e o r f' ∧
        ∀ w', OPExactAt Q e o r x w' → CountDvd Q e o w' i ∧ CountDvd Q e o w' z ∧
          ∃ a' b' c' d' j', CountPrime Q e o a' ∧ CountDvd Q e o a' x ∧
            CountMultiplicity Q e o w' x j' ∧ CountMultiplicity Q e o a' x j' ∧
            Smaller Q e o w' a' ∧ rpow_at Q e o a' j' b' ∧
            DivisorRead Q e o b' c' d' ∧ CountDvd Q e o t' d') ∧
    (∀ m, rc_count Q e o m → ∃ v, OPBandProjector Q e o m v) ∧
    (∀ m v, OPBandProjector Q e o m v → rc_count Q e o m ∧ rc_count Q e o v ∧ ¬ SameRow Q v o) ∧
    (∀ m v x c n u z, OPBandProjector Q e o m v → rc_count Q e o x → (¬ SameRow Q x o) →
      Within Q e o x m → am_mul Q e o x x c → IntrinsicSum Q c e n → rc_count Q e o u →
      IntrinsicSum Q u e v → am_mul Q e o v v z →
      CongruentCount Q e o n z v ∧ ∃ p q, am_mul Q e o p q n ∧
        CountGCD Q e o u n p ∧ CountGCD Q e o v n q ∧
        ((SameRow Q p e ∧ SameRow Q q n) ∨
          (CountPrime Q e o p ∧ Smaller Q e o m p ∧ Within Q e o q x))) ∧
    (∀ m v x c n, OPBandProjector Q e o m v → rc_count Q e o x → (¬ SameRow Q x o) →
      Within Q e o x m → am_mul Q e o x x c → IntrinsicSum Q c e n →
      ((¬ CountDvd Q e o n v) ↔
        ∃ p, CountPrime Q e o p ∧ Smaller Q e o m p ∧ CountDvd Q e o p n)) ∧
    (∀ m v x c n, OPBandProjector Q e o m v → rc_count Q e o x → (¬ SameRow Q x o) →
      Within Q e o x m → am_mul Q e o x x c → IntrinsicSum Q c e n →
      (CongruentCount Q e o n v e ↔ Smaller Q e o m n ∧ CountCover Q e o n)) ∧
    (∀ m v x c n p, OPBandProjector Q e o m v → rc_count Q e o x → (¬ SameRow Q x o) →
      Within Q e o x m → am_mul Q e o x x c → IntrinsicSum Q c e n → CountPrime Q e o p →
      Smaller Q e o x p → CountDvd Q e o p n → ((¬ CountDvd Q e o n v) ↔ Smaller Q e o m p)) ∧
    (∀ m v x c n t, OPBandProjector Q e o m v → rc_count Q e o x → (¬ SameRow Q x o) →
      Within Q e o x m → am_mul Q e o x x c → IntrinsicSum Q c e n → rc_count Q e o t →
      (¬ SameRow Q t o) → Smaller Q e o t n → CongruentCount Q e o n v t →
      SameRow Q t e ∨ Smaller Q e o m t) ∧
    (∀ m v j u x c n p, OPBandProjector Q e o m v → OPBandProjector Q e o j u →
      rc_count Q e o x → (¬ SameRow Q x o) → Within Q e o x m → Within Q e o x j →
      am_mul Q e o x x c → IntrinsicSum Q c e n → CountPrime Q e o p → Smaller Q e o m p →
      Smaller Q e o j p → CountDvd Q e o p n → CongruentCount Q e o n v u) ∧
    (∀ b, rc_count Q e o b →
      ∃ s a x c n j v, am_mul Q e o b b s ∧ IntrinsicSum Q s e a ∧
        rc_count Q e o x ∧ Smaller Q e o b x ∧ Smaller Q e o a x ∧ CountDvd Q e o d x ∧
        am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧ IntrinsicSum Q x b j ∧
        (¬ CountPrime Q e o n) ∧ OPBandProjector Q e o x v ∧ (¬ CountDvd Q e o n v) ∧
        ∀ m u, Within Q e o x m → Within Q e o m j → OPBandProjector Q e o m u →
          (¬ CountDvd Q e o n u) ∧ (¬ CongruentCount Q e o n u e) ∧ CongruentCount Q e o n v u) ∧
    (∀ c v x n, OPBandProjector Q e o c v → rc_count Q e o x → (¬ SameRow Q x o) →
      am_mul Q e o x x c → IntrinsicSum Q c e n → ((¬ CountDvd Q e o n v) ↔ CountCover Q e o n)) ∧
    (∀ g m v x c n a, IntrinsicSum Q l e g → OPBandProjector Q e o m v → rc_count Q e o x →
      (¬ SameRow Q x o) → CountDvd Q e o d x → Within Q e o x m → am_mul Q e o x x c →
      IntrinsicSum Q c e n → am_mul Q e o g m a → Within Q e o n a →
      ((¬ CountDvd Q e o n v) ↔ CongruentCount Q e o n v e)) ∧
    ((∀ j, rc_count Q e o j → ∃ x c n, rc_count Q e o x ∧ Smaller Q e o j x ∧
        am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧ CountPrime Q e o n) ↔
      (∀ j, rc_count Q e o j → ∃ x c n, rc_count Q e o x ∧ Smaller Q e o j x ∧
        am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧
        ∀ m v, Within Q e o x m → Within Q e o m c → OPBandProjector Q e o m v →
          ¬ CountDvd Q e o n v)) ∧
    (∀ q z r j x h u y i b a t, CountPrime Q e o q → CountPrime Q e o z → CountPrime Q e o r →
      rpow_at Q e o q j x → DivisorRead Q e o x h u → SameRow Q u r → rpow_at Q e o z j y →
      DivisorRead Q e o y i b → rpow_at Q e o r a b → rpow_at Q e o q a t → Within Q e o t z) ∧
    (∀ q z r j x h u y i b, CountPrime Q e o q → CountPrime Q e o z → CountPrime Q e o r →
      rpow_at Q e o q j x → DivisorRead Q e o x h u → SameRow Q u r → rpow_at Q e o z j y →
      DivisorRead Q e o y i b → CountDvd Q e o r b → Smaller Q e o q z →
      Within Q e o r z ∧ ¬ CongruentCount Q e o z r e) ∧
    (∀ r z g b c a p h, rc_count Q e o r → (¬ SameRow Q r o) → CountPrime Q e o z →
      rpow_at Q e o r g b → IntrinsicSum Q r b c → CongruentCount Q e o z c d →
      (¬ SameRow Q a o) → rpow_at Q e o r a p → CongruentCount Q e o z p e →
      rpow_at Q e o l a h → (¬ CongruentCount Q e o z r e) → Within Q e o z h) ∧
    (∀ q z r j x h u y i b a g p c, CountPrime Q e o q → CountPrime Q e o z →
      CountPrime Q e o r → rpow_at Q e o q j x → DivisorRead Q e o x h u → SameRow Q u r →
      rpow_at Q e o z j y → DivisorRead Q e o y i b → rpow_at Q e o r a b → Smaller Q e o q z →
      rpow_at Q e o r g p → IntrinsicSum Q r p c → CongruentCount Q e o z c d → Within Q e o q l) ∧
    (∀ r k a h b p x c u n q, CountPrime Q e o r → (¬ CountDvd Q e o r d) →
      rpow_at Q e o r k a → DivisorRead Q e o a h b → CountPrime Q e o p → SameRow Q b p →
      DivisorRead Q e o x c u → SameRow Q u a → IntrinsicSum Q p e n → IntrinsicSum Q x x n →
      OPExactAt Q e o r x q → Within Q e o q l) ∧
    (∀ r k a h b p x c u n, CountPrime Q e o r → (¬ CountDvd Q e o r d) → rpow_at Q e o r k a →
      DivisorRead Q e o a h b → CountPrime Q e o p → SameRow Q b p → DivisorRead Q e o x c u →
      SameRow Q u a → IntrinsicSum Q p e n → IntrinsicSum Q x x n → (¬ CountDvd Q e o d x) → False) ∧
    (∀ n p, (¬ CountDvd Q e o d n) → CountPrime Q e o p → ¬ OPDivisorCycle Q e o n p) ∧
    (∀ n c s p a b, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a → am_mul Q e o a p b →
      Smaller Q e o b s) ∧
    (∀ a b n, rc_count Q e o a → rc_count Q e o b → rc_count Q e o n → ∃ u, OPBatch Q e o a b n u) ∧
    (∀ a b n u, rc_count Q e o a → rc_count Q e o b → OPBatch Q e o a b n u →
      rc_count Q e o n ∧ rc_count Q e o u ∧ ¬ SameRow Q u o) ∧
    (∀ a b n u t r z g h, rc_count Q e o a → rc_count Q e o b → OPBatch Q e o a b n u →
      OPResidueBand Q e o n t → am_mul Q e o a t r → IntrinsicSum Q b r z →
      am_mul Q e o z z g → IntrinsicSum Q g e h → CountDvd Q e o h u) ∧
    (∀ a b n u p, rc_count Q e o a → rc_count Q e o b → OPBatch Q e o a b n u →
      CountPrime Q e o p → CountDvd Q e o p u →
      ∃ t r z g h, OPResidueBand Q e o n t ∧ am_mul Q e o a t r ∧ IntrinsicSum Q b r z ∧
        am_mul Q e o z z g ∧ IntrinsicSum Q g e h ∧ CountDvd Q e o p h) ∧
    (∀ a b n u r z p h, rc_count Q e o a → (¬ SameRow Q a o) → CountDvd Q e o d a →
      rc_count Q e o b → CountDvd Q e o d b → OPBatch Q e o a b n u → am_mul Q e o a n r →
      IntrinsicSum Q b r z → CountPrime Q e o p → Smaller Q e o z p → am_mul Q e o p p h →
      ¬ CountDvd Q e o h u) ∧
    (∀ a b n u m v, rc_count Q e o a → rc_count Q e o b → OPBatch Q e o a b n u →
      OPBandProjector Q e o m v →
      ∃ l g, rc_count Q e o l ∧ IntrinsicSum Q l e v ∧ CountGCD Q e o l u g) ∧
    (∀ a b n u r z m v l g p, rc_count Q e o a → rc_count Q e o b → OPBatch Q e o a b n u →
      am_mul Q e o a n r → IntrinsicSum Q b r z → Within Q e o z m →
      OPBandProjector Q e o m v → rc_count Q e o l → IntrinsicSum Q l e v →
      CountGCD Q e o l u g → CountPrime Q e o p →
      (CountDvd Q e o p g ↔ Smaller Q e o m p ∧ CountDvd Q e o p u)) ∧
    (∀ a b n u m v l g j k x c s, rc_count Q e o a → rc_count Q e o b → OPBatch Q e o a b n u →
      OPBandProjector Q e o m v → rc_count Q e o l → IntrinsicSum Q l e v →
      CountGCD Q e o l u g → OPResidueBand Q e o n j → am_mul Q e o a j k →
      IntrinsicSum Q b k x → (¬ SameRow Q x o) → Within Q e o x m → am_mul Q e o x x c →
      IntrinsicSum Q c e s → (CountDvd Q e o s g ↔ Smaller Q e o m s ∧ CountCover Q e o s)) ∧
    (∀ n, rc_count Q e o n → ∃ y, OPDoubleBand Q e o d n y) ∧
    (∀ g n z y, IntrinsicSum Q l e g → rc_count Q e o n → Within Q e o d n →
      am_mul Q e o d n z → OPDoubleBand Q e o d n y → (¬ SameRow Q y e) →
      ∃ x c s, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o n x ∧
        Within Q e o x z ∧ am_mul Q e o x x c ∧ IntrinsicSum Q c e s ∧ CountPrime Q e o s ∧
        CountDvd Q e o s y) ∧
    (∀ n z y x c s, rc_count Q e o n → Within Q e o d n → am_mul Q e o d n z →
      OPDoubleBand Q e o d n y → rc_count Q e o x → CountDvd Q e o d x → Smaller Q e o n x →
      Within Q e o x z → am_mul Q e o x x c → IntrinsicSum Q c e s → CountPrime Q e o s →
      CountDvd Q e o s y ∧ ¬ SameRow Q y e) ∧
    (∀ g, IntrinsicSum Q l e g →
      ((∀ j, rc_count Q e o j → ∃ x c s, rc_count Q e o x ∧ Smaller Q e o j x ∧
        am_mul Q e o x x c ∧ IntrinsicSum Q c e s ∧ CountPrime Q e o s) ↔
      (∀ j, rc_count Q e o j → ∃ n, rc_count Q e o n ∧ Within Q e o d n ∧
        Smaller Q e o j n ∧ ∀ y, OPDoubleBand Q e o d n y → ¬ SameRow Q y e))) ∧
    (∀ n z y x c s, rc_count Q e o n → Within Q e o d n → am_mul Q e o d n z →
      OPDoubleBand Q e o d n y → rc_count Q e o x → CountDvd Q e o d x → am_mul Q e o x x c →
      IntrinsicSum Q c e s → CountPrime Q e o s →
      (CountDvd Q e o s y ↔ Smaller Q e o n x ∧ Within Q e o x z)) ∧
    (∀ n u z k y, OPBatch Q e o d o n u → am_mul Q e o d n z → rc_count Q e o k →
      Within Q e o z k → OPDoubleBand Q e o d k y → CountCoprime Q e o u y) ∧
    (∀ m, rc_count Q e o m →
      ∃ x p, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountEven Q e o x ∧
        rc_count Q e o p ∧ Smaller Q e o x p ∧ ∀ i, Turn Q e o i → OPFirstRow Q e o i x p) ∧
    (∀ m, rc_count Q e o m →
      ∃ x p, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountEven Q e o x ∧
        rc_count Q e o p ∧ Smaller Q e o x p ∧
        ∀ i, Turn Q e o i → OPFirstRow Q e o i x p ∧ ¬ OPColumnReturn Q e i x p) ∧
    (∀ a x b y c z t, OPFact Q e o a x → OPFact Q e o b y → IntrinsicSum Q a b c →
      OPFact Q e o c z → am_mul Q e o x y t → CountDvd Q e o t z) ∧
    (∀ g a m u n b t v, rc_count Q e o g → am_mul Q e o d g a → rc_count Q e o m →
      OPBatch Q e o a o m u → IntrinsicSum Q m m n → OPFact Q e o n b → rpow_at Q e o g m t →
      am_mul Q e o t b v → Within Q e o v u) ∧
    (∀ d m u x a b v, rc_count Q e o d → rc_count Q e o m → OPBatch Q e o d o m u →
      am_mul Q e o d m x → am_mul Q e o x x a → IntrinsicSum Q a e b → rpow_at Q e o b m v →
      Within Q e o u v) ∧
    (∀ d m u z v p, rc_count Q e o d → rc_count Q e o m → OPBatch Q e o d o m u →
      IntrinsicSum Q m m z → OPFact Q e o z v → CountPrime Q e o p → CountDvd Q e o p u →
      ∃ k x b n i a t, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ Within Q e o k m ∧
        am_mul Q e o d k x ∧ am_mul Q e o x x b ∧ IntrinsicSum Q b e n ∧
        rpow_at Q e o p i a ∧ CountDvd Q e o a n ∧ am_mul Q e o v a t ∧
        OPPrimePart Q e o p u t) ∧
    (∀ u v, rc_count Q e o u → (¬ SameRow Q u o) → rc_count Q e o v → (¬ CountDvd Q e o u v) →
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p u ∧ ¬ OPPrimePart Q e o p u v) ∧
    (∀ g h m a z q t y k n v x c j s u, Smaller Q e o d g → rc_count Q e o h →
      (¬ SameRow Q h o) → rc_count Q e o m → am_mul Q e o d g a → am_mul Q e o g g z →
      am_mul Q e o g z q → Smaller Q e o q t → am_mul Q e o t h m → am_mul Q e o d h y →
      am_mul Q e o y y k → IntrinsicSum Q k e n → rpow_at Q e o g g v → Within Q e o n v →
      am_mul Q e o a m x → am_mul Q e o x x c → IntrinsicSum Q c e j → Within Q e o j v →
      OPBatch Q e o d o h s → OPBatch Q e o a o m u →
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p u ∧ ¬ CountDvd Q e o p s) ∧
    (∀ b, rc_count Q e o b →
      ∃ y p c n q, rc_count Q e o y ∧ Smaller Q e o b y ∧ CountEven Q e o y ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e n ∧
        CountPrime Q e o p ∧ Smaller Q e o y p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
        (∀ i, Turn Q e o i → OPFirstRow Q e o i y p) ∧
        (Smaller Q e o b q ∨ SameRow Q n p ∧
          (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i b → CountDvd Q e o i y))) ∧
    (∀ r z g b c a p h, rc_count Q e o r → (¬ SameRow Q r o) → CountPrime Q e o z →
      rpow_at Q e o r g b → IntrinsicSum Q r b c → CongruentCount Q e o z c d →
      (¬ SameRow Q a o) → rpow_at Q e o r a p → CongruentCount Q e o z p e →
      rpow_at Q e o t a h → (¬ CongruentCount Q e o z r e) → Within Q e o z h) ∧
    (∀ q z r j x h u y i b a g p c, CountPrime Q e o q → CountPrime Q e o z →
      CountPrime Q e o r → rpow_at Q e o q j x → DivisorRead Q e o x h u → SameRow Q u r →
      rpow_at Q e o z j y → DivisorRead Q e o y i b → rpow_at Q e o r a b → Smaller Q e o q z →
      rpow_at Q e o r g p → IntrinsicSum Q r p c → CongruentCount Q e o z c d → CountDvd Q e o d q) ∧
    (∀ r k a h b p x c u n, CountPrime Q e o r → (¬ CountDvd Q e o r d) → rpow_at Q e o r k a →
      DivisorRead Q e o a h b → CountPrime Q e o p → SameRow Q b p → DivisorRead Q e o x c u →
      SameRow Q u a → IntrinsicSum Q p e n → IntrinsicSum Q x x n → False) ∧
    (∀ r k a u m j, CountPrime Q e o r → (¬ CountDvd Q e o d r) → (¬ SameRow Q r t) →
      rpow_at Q e o r k a → am_mul Q e o t a u → DivisorRead Q e o m j u →
      (¬ CountDvd Q e o d m) → CountDvd Q e o t m →
      ∃ q y v i x z h b c s g l, CountPrime Q e o q ∧ (¬ CountDvd Q e o d q) ∧
        (¬ SameRow Q q t) ∧ am_mul Q e o q q y ∧ am_mul Q e o y v m ∧
        (¬ CountDvd Q e o q v) ∧ CountDvd Q e o t v ∧ DivisorRead Q e o v c s ∧
        CountDvd Q e o s a ∧ IntrinsicSum Q q e i ∧ am_mul Q e o q i x ∧
        IntrinsicSum Q x e z ∧ DivisorRead Q e o y g z ∧ rpow_at Q e o r h b ∧
        am_mul Q e o t b z ∧ CountDvd Q e o r z ∧ (¬ CongruentCount Q e o r q e) ∧
        am_mul Q e o q y l ∧ CongruentCount Q e o r l e ∧ am_mul Q e o b s a) ∧
    (∀ r k a x c s q u v z j h, CountPrime Q e o r → (¬ CountDvd Q e o r d) →
      rpow_at Q e o r k a → DivisorRead Q e o x c s → CountDvd Q e o s a → CountPrime Q e o q →
      rpow_at Q e o q t u → CongruentCount Q e o r u e → am_mul Q e o t q v →
      CongruentCount Q e o r x v → CountDvd Q e o t x → CountPrime Q e o z →
      CountDvd Q e o z x → CountMultiplicity Q e o z x j → IntrinsicSum Q j e h →
      (¬ SameRow Q h t) →
      CountPrime Q e o h ∧ ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p x ∧
        CountMultiplicity Q e o p x j ∧ ¬ SameRow Q z p) ∧
    (∀ n r z y i b a g u c, am_mul Q e o t t n → CountPrime Q e o r → Smaller Q e o n r →
      CountPrime Q e o z → am_mul Q e o z z y → DivisorRead Q e o y i b → rpow_at Q e o r a b →
      rpow_at Q e o r g u → IntrinsicSum Q r u c → CongruentCount Q e o z c d → SameRow Q b r) ∧
    (∀ r k a h b p x n m j u, CountPrime Q e o r → (¬ CountDvd Q e o r d) →
      rpow_at Q e o r k a → DivisorRead Q e o a h b → CountPrime Q e o p → SameRow Q b p →
      rc_count Q e o x → IntrinsicSum Q x x n → IntrinsicSum Q p e n → am_mul Q e o t x m →
      DivisorRead Q e o m j u → am_mul Q e o t a u → (¬ CountDvd Q e o d m) →
      (¬ SameRow Q r t) → False) ∧
    (∀ l r k a h b p j v q z u c, IntrinsicSum Q t d l → CountPrime Q e o r →
      (¬ CountDvd Q e o d r) → rpow_at Q e o r k a → DivisorRead Q e o a h b →
      (¬ CountDvd Q e o d b) → CountPrime Q e o p → rc_count Q e o j → am_mul Q e o p j b →
      rc_count Q e o v → (¬ CountDvd Q e o d v) → CountDvd Q e o j v → IntrinsicSum Q p e q →
      am_mul Q e o q v z → CountDvd Q e o a z → am_mul Q e o j v u → am_mul Q e o l a c →
      Within Q e o c u ∨ SameRow Q j e ∧
        (SameRow Q v a ∨ ∃ b, am_mul Q e o t a b ∧ SameRow Q v b)) ∧
    (∀ f m c s p v q y g x z i, IntrinsicSum Q t d f → DivisorRead Q e o m c s →
      (¬ CountDvd Q e o d m) → CountPrime Q e o p → rc_count Q e o v → am_mul Q e o p v s →
      IntrinsicSum Q p e q → rc_count Q e o y → am_mul Q e o d y q → am_mul Q e o y v m →
      am_mul Q e o p m g → (¬ CountDvd Q e o d g) → am_mul Q e o f p x → am_mul Q e o d x z →
      am_mul Q e o t v i → Smaller Q e o z i) ∧
    (∀ f n c s p a b j z, IntrinsicSum Q t d f → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p → CountDvd Q e o p n →
      am_mul Q e o p p a → am_mul Q e o a p b → am_mul Q e o f b j → am_mul Q e o t n z →
      Smaller Q e o j z) ∧
    (∀ b, rc_count Q e o b →
      ∃ h x c k l, rc_count Q e o h ∧ Smaller Q e o b h ∧ rc_count Q e o x ∧
        am_mul Q e o x x c ∧ IntrinsicSum Q c e k ∧ rpow_at Q e o k h l ∧
        ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a l →
        ∃ y p u n q, rc_count Q e o y ∧ Smaller Q e o h y ∧ Within Q e o y x ∧
          CountEven Q e o y ∧ am_mul Q e o y y u ∧ IntrinsicSum Q u e n ∧
          CountPrime Q e o p ∧ Smaller Q e o y p ∧ (¬ CountDvd Q e o p a) ∧
          rc_count Q e o q ∧ am_mul Q e o p q n ∧
          (∀ j, Turn Q e o j → OPFirstRow Q e o j y p) ∧
          (Smaller Q e o b q ∨ SameRow Q n p ∧
            (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i b → CountDvd Q e o i y))) ∧
    (∀ b, rc_count Q e o b →
      ∃ h x, rc_count Q e o h ∧ Smaller Q e o b h ∧ rc_count Q e o x ∧
        ∀ (S : X → Prop) a u, OPRowProduct Q e o S a u → Within Q e o a h →
          (∀ t, S t → Within Q e o t x) →
        ∃ y p n r, rc_count Q e o y ∧ Smaller Q e o h y ∧ Within Q e o y x ∧
          CountEven Q e o y ∧ am_mul Q e o p b r ∧ (Smaller Q e o r n ∨ SameRow Q n p) ∧
          ∀ j, Turn Q e o j → OPFirstRow Q e o j y p ∧ OPColumnReturn Q e j y n ∧
            (OPColumnReturn Q e j y p ↔ OPCenterAgreement Q e o y) ∧
            ∀ q A B, OPFirstRow Q e o j y q → pmv_pair Q A B → A e q →
              ∀ t i s, S t → Turn Q e o i → OPColumnReturn Q e i t s →
                ¬ RowMoved Q (rc_count Q e o) A s) ∧
    (∀ f r k a x j u v m y, IntrinsicSum Q t d f → CountPrime Q e o r →
      (¬ CountDvd Q e o d r) → rpow_at Q e o r k a → DivisorRead Q e o x j u → SameRow Q u v →
      (¬ CountDvd Q e o d v) → (¬ CountDvd Q e o d m) → am_mul Q e o a x m →
      am_mul Q e o y v m → rc_count Q e o y → (¬ CountDvd Q e o r x) → am_mul Q e o f a v →
      CongruentCount Q e o f r e ∧ ¬ SameRow Q r t) ∧
    (∀ l r k a h b p j v q z u i c, IntrinsicSum Q t d l → CountPrime Q e o r →
      (¬ CountDvd Q e o d r) → rpow_at Q e o r k a → DivisorRead Q e o a h b →
      (¬ CountDvd Q e o d b) → CountPrime Q e o p → rc_count Q e o j → am_mul Q e o p j b →
      rc_count Q e o v → (¬ CountDvd Q e o d v) → CountDvd Q e o j v → IntrinsicSum Q p e q →
      am_mul Q e o q v z → CountDvd Q e o a z → am_mul Q e o j v u → am_mul Q e o t a i →
      IntrinsicSum Q i i c → Within Q e o c u ∨ SameRow Q j e ∧ CountDvd Q e o a v) ∧
    (∀ f m c s p v q y g z, IntrinsicSum Q t d f → DivisorRead Q e o m c s →
      (¬ CountDvd Q e o d m) → CountPrime Q e o p → rc_count Q e o v → am_mul Q e o p v s →
      IntrinsicSum Q p e q → rc_count Q e o y → am_mul Q e o d y q → am_mul Q e o y v m →
      am_mul Q e o p m g → (¬ CountDvd Q e o d g) → am_mul Q e o l p z → Smaller Q e o z v) ∧
    (∀ f n c s p a b j, IntrinsicSum Q t d f → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p → CountDvd Q e o p n →
      am_mul Q e o p p a → am_mul Q e o a p b → am_mul Q e o d b j → Smaller Q e o j n) ∧
    (∀ k m f a i j s n r x y c, rc_count Q e o k → (¬ CountDvd Q e o d k) →
      am_mul Q e o d k m → OPFact Q e o m f → OPSilent Q e o a → CountDvd Q e o a f →
      am_mul Q e o k a i → IntrinsicSum Q a a j → IntrinsicSum Q j e s → am_mul Q e o k s n →
      am_mul Q e o d n r → rpow_at Q e o a s x → rpow_at Q e o d i y → am_mul Q e o x y c →
      ∃ g b, OPFact Q e o r g ∧ OPSilent Q e o b ∧ CountDvd Q e o b g ∧ Within Q e o c b) ∧
    (∀ h, rc_count Q e o h →
      ∃ k m a f' u l' p, rc_count Q e o k ∧ (¬ CountDvd Q e o d k) ∧
        am_mul Q e o d k m ∧ OPFact Q e o m f' ∧ OPSilent Q e o a ∧ CountDvd Q e o a f' ∧
        am_mul Q e o h k u ∧ rpow_at Q e o a t l' ∧ rpow_at Q e o d u p ∧ Within Q e o p l') ∧
    (∀ k m b a y, rc_count Q e o k → am_mul Q e o d k m → OPFact Q e o m b → OPSilent Q e o a →
      CountDvd Q e o a b → rc_count Q e o y → (¬ SameRow Q y o) → Smaller Q e o y a →
      ∃ j x g n p i h, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o j k ∧
        am_mul Q e o d j x ∧ am_mul Q e o x x g ∧ IntrinsicSum Q g e n ∧
        CountPrime Q e o p ∧ rpow_at Q e o p i h ∧ CountDvd Q e o h n ∧ ¬ CountDvd Q e o h y) ∧
    (∀ a x b y c z t p r, OPFact Q e o a x → OPFact Q e o b y → IntrinsicSum Q a b c →
      OPFact Q e o c z → am_mul Q e o x y t → rpow_at Q e o d c p → am_mul Q e o t p r →
      Within Q e o z r) ∧
    (∀ n j u, rc_count Q e o n → (¬ SameRow Q n o) → am_mul Q e o l n j → rpow_at Q e o d j u →
      ∃ c, rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ Within Q e o c u ∧
        ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a n → CountDvd Q e o a c) ∧
    (∀ n s c y p i h, rc_count Q e o n → am_mul Q e o n n s → rc_count Q e o c →
      rpow_at Q e o c t y →
      (∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a n → CountDvd Q e o a c) →
      rc_count Q e o p → (¬ SameRow Q p o) → Within Q e o p n → rpow_at Q e o p i h →
      Within Q e o h s → CountDvd Q e o h y) ∧
    (∀ m, rc_count Q e o m → (¬ SameRow Q m o) →
      ∃ k i b a n c y, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ am_mul Q e o d k i ∧
        OPFact Q e o i b ∧ OPSilent Q e o a ∧ CountDvd Q e o a b ∧ am_mul Q e o m k n ∧
        rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ rpow_at Q e o c t y ∧ Smaller Q e o y a ∧
        ∀ x, rc_count Q e o x → (¬ SameRow Q x o) → Within Q e o x n → CountDvd Q e o x c) ∧
    (∀ g f r, rc_count Q e o g → (¬ SameRow Q g o) → am_mul Q e o d g f → rc_count Q e o r →
      (¬ SameRow Q r o) → CountDvd Q e o d r →
      ∃ j k x a n p u v, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o j k ∧
        rc_count Q e o k ∧ am_mul Q e o f j x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
        CountPrime Q e o p ∧ CountDvd Q e o p n ∧ am_mul Q e o f k u ∧
        am_mul Q e o r u v ∧ Smaller Q e o v p) ∧
    (∀ g f b r, rc_count Q e o g → (¬ SameRow Q g o) → am_mul Q e o d g f → rc_count Q e o b →
      (¬ SameRow Q b o) → am_mul Q e o f b r →
      ∃ j x a n p q u v, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ am_mul Q e o f j x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o p ∧
        rc_count Q e o q ∧ am_mul Q e o p q n ∧ am_mul Q e o r x u ∧ Smaller Q e o u p ∧
        am_mul Q e o b q v ∧ Within Q e o v j) ∧
    (∀ f r k a h b p x n m j u, IntrinsicSum Q l e f → CountPrime Q e o r →
      (¬ CountDvd Q e o r d) → rpow_at Q e o r k a → DivisorRead Q e o a h b →
      CountPrime Q e o p → SameRow Q b p → rc_count Q e o x → IntrinsicSum Q x x n →
      IntrinsicSum Q p e n → am_mul Q e o f x m → DivisorRead Q e o m j u →
      am_mul Q e o f a u → (¬ CountDvd Q e o d m) → (¬ SameRow Q r f) → False) ∧
    (∀ f r k a h b p x j u v q y m c i z, IntrinsicSum Q t d f → CountPrime Q e o r →
      (¬ CountDvd Q e o r d) → rpow_at Q e o r k a → DivisorRead Q e o a h b →
      CountPrime Q e o p → SameRow Q b p → DivisorRead Q e o x j u → SameRow Q u v →
      IntrinsicSum Q p e q → rc_count Q e o y → am_mul Q e o d y q → rc_count Q e o v →
      am_mul Q e o y v m → am_mul Q e o a x m → (¬ CountDvd Q e o d m) →
      (¬ CountDvd Q e o r x) → CountDvd Q e o a v → am_mul Q e o f a c → IntrinsicSum Q a a i →
      IntrinsicSum Q c i z → Within Q e o z v) ∧
    (∀ f n c s p a b j, IntrinsicSum Q t d f → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p → CountDvd Q e o p n →
      am_mul Q e o p p a → am_mul Q e o a p b → am_mul Q e o t b j → Smaller Q e o j n) ∧
    (∀ a c x y z t u, rc_count Q e o a → rc_count Q e o c → am_mul Q e o a a x →
      am_mul Q e o c c y → am_mul Q e o a c z → IntrinsicSum Q z z t → IntrinsicSum Q x y u →
      Within Q e o u t → SameRow Q a c) ∧
    (∀ m i j u r s v, OPGridDist Q e o m i j u → SameRow Q i r → SameRow Q j s →
      SameRow Q u v → OPGridDist Q e o m r s v) ∧
    (∀ m i r j s u v, rc_count Q e o m → SameRow Q i r → SameRow Q j s →
      OPGridDist Q e o m i j u → OPGridDist Q e o m r s v → SameRow Q u v) ∧
    (∀ p k a v r x, CountPrime Q e o p → rc_count Q e o k → OPFact Q e o k a →
      CountMultiplicity Q e o p a v → rc_count Q e o r → IntrinsicSum Q r e p →
      am_mul Q e o r v x → Within Q e o x k) ∧
    (∀ m l z, rc_count Q e o m → (¬ SameRow Q m o) → am_mul Q e o m m l →
      IntrinsicSum Q l l z →
      ∃ G s a b, OPGridRun Q e o (OPGridDist Q e o m) l G s ∧
        rc_count Q e o s ∧ (¬ SameRow Q s o) ∧ am_mul Q e o l l a ∧
        rpow_at Q e o z a b ∧ Within Q e o s b) ∧
    (∀ h b n k j g i a v x y, IntrinsicSum Q l e h → am_mul Q e o l l b → rc_count Q e o n →
      (¬ SameRow Q n o) → am_mul Q e o n n k → am_mul Q e o b k j → am_mul Q e o d j g →
      am_mul Q e o d k i → OPFact Q e o k a → rc_count Q e o v → (¬ SameRow Q v o) →
      CountDvd Q e o v a →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p v →
      TurnRoot Q e o p ∧ Within Q e o h p) → rpow_at Q e o v t x → rpow_at Q e o g i y →
      Within Q e o x y) ∧
    (∀ a n b k s h q, OPGridScale Q e o d t l a → rc_count Q e o n → (¬ SameRow Q n o) →
      am_mul Q e o n n b → am_mul Q e o l b k → OPFact Q e o k s → rpow_at Q e o b b h →
      rpow_at Q e o a b q →
      ∃ c r u, OPSilent Q e o c ∧ CountDvd Q e o c s ∧ rpow_at Q e o c t r ∧
        am_mul Q e o r q u ∧ Within Q e o h u) ∧
    (∀ h, rc_count Q e o h →
      ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
      ∀ k i s, rc_count Q e o k → Within Q e o z k → am_mul Q e o d k i → OPFact Q e o i s →
        ∃ a u v p, OPSilent Q e o a ∧ CountDvd Q e o a s ∧ am_mul Q e o h k u ∧
          rpow_at Q e o a t v ∧ rpow_at Q e o d u p ∧ Within Q e o p v) ∧
    (∀ g f r, rc_count Q e o g → (¬ SameRow Q g o) → am_mul Q e o d g f → rc_count Q e o r →
      (¬ SameRow Q r o) → CountDvd Q e o d r →
      ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
      ∀ k, rc_count Q e o k → Within Q e o z k →
        ∃ j x a n p u v, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o j k ∧
          am_mul Q e o f j x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
          CountPrime Q e o p ∧ CountDvd Q e o p n ∧ am_mul Q e o f k u ∧
          am_mul Q e o r u v ∧ Smaller Q e o v p) ∧
    (∀ F S T r k a h b p x n m j u, IntrinsicSum Q t d F → IntrinsicSum Q t t S →
      IntrinsicSum Q t l T → CountPrime Q e o r → (¬ CountDvd Q e o r d) →
      rpow_at Q e o r k a → DivisorRead Q e o a h b → CountPrime Q e o p → SameRow Q b p →
      rc_count Q e o x → IntrinsicSum Q x x n → IntrinsicSum Q p e n → am_mul Q e o T x m →
      DivisorRead Q e o m j u → am_mul Q e o T a u → (¬ CountDvd Q e o d m) →
      (¬ SameRow Q r T) → False) ∧
    (∀ F i S r k a h b p x j u v q y m N c, IntrinsicSum Q t d F → IntrinsicSum Q t t i →
      IntrinsicSum Q t l S → CountPrime Q e o r → (¬ CountDvd Q e o r d) →
      rpow_at Q e o r k a → DivisorRead Q e o a h b → CountPrime Q e o p → SameRow Q b p →
      DivisorRead Q e o x j u → SameRow Q u v → IntrinsicSum Q p e q → rc_count Q e o y →
      am_mul Q e o d y q → rc_count Q e o v → am_mul Q e o y v m → am_mul Q e o a x m →
      (¬ CountDvd Q e o d m) → (¬ CountDvd Q e o r x) → CountDvd Q e o a v →
      am_mul Q e o t t N → am_mul Q e o N a c → Within Q e o c v) ∧
    (∀ f i n c s p a b j, IntrinsicSum Q t d f → IntrinsicSum Q t l i →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a → am_mul Q e o a p b →
      am_mul Q e o i b j → Smaller Q e o j s) ∧
    (∀ i h m L z G W x a n p q u v y, Turn Q e o i → IntrinsicSum Q l e h → rc_count Q e o m →
      (¬ SameRow Q m o) → am_mul Q e o m m L → IntrinsicSum Q L L z →
      OPGridRun Q e o (OPGridDist Q e o m) L G W → rc_count Q e o W → (¬ SameRow Q W o) →
      rc_count Q e o x → (¬ SameRow Q x o) → CountDvd Q e o d x → am_mul Q e o x x a →
      IntrinsicSum Q a e n → OPFirstRow Q e o i x p → rc_count Q e o q → am_mul Q e o p q n →
      Smaller Q e o z n → IntrinsicSum Q n n u → am_mul Q e o h L v → Within Q e o u v →
      rpow_at Q e o n z y →
      (CountDvd Q e o p W ↔ CountDvd Q e o y W) ∧
      (CountDvd Q e o y W ↔ ¬ SameRow Q q e)) ∧
    (∀ h m L G W k u x a n s g p q r, IntrinsicSum Q l e h → rc_count Q e o m →
      (¬ SameRow Q m o) → am_mul Q e o m m L → OPGridRun Q e o (OPGridDist Q e o m) L G W →
      rc_count Q e o W → (¬ SameRow Q W o) → OPBatch Q e o d o k u → Within Q e o k m →
      am_mul Q e o d k x → am_mul Q e o x x a → IntrinsicSum Q a e n → am_mul Q e o t n s →
      am_mul Q e o h L g → Within Q e o s g → CountGCD Q e o u W p → rc_count Q e o q →
      am_mul Q e o p q u → CountPrime Q e o r →
      (CountDvd Q e o r q ↔ ∃ j b c v, OPResidueBand Q e o k j ∧ am_mul Q e o d j b ∧
        Within Q e o m b ∧ am_mul Q e o b b c ∧ IntrinsicSum Q c e v ∧ CountPrime Q e o v ∧
        SameRow Q v r) ∧ (CountDvd Q e o r q → ¬ CountDvd Q e o r W)) ∧
    (∀ h m L G W k u x a n s g, IntrinsicSum Q l e h → rc_count Q e o m → (¬ SameRow Q m o) →
      am_mul Q e o m m L → OPGridRun Q e o (OPGridDist Q e o m) L G W → rc_count Q e o W →
      (¬ SameRow Q W o) → OPBatch Q e o d o k u → Within Q e o k m → am_mul Q e o d k x →
      am_mul Q e o x x a → IntrinsicSum Q a e n → am_mul Q e o t n s → am_mul Q e o h L g →
      Within Q e o s g →
      ((¬ CountDvd Q e o u W) ↔ ∃ j b c v, OPResidueBand Q e o k j ∧ am_mul Q e o d j b ∧
        Within Q e o m b ∧ am_mul Q e o b b c ∧ IntrinsicSum Q c e v ∧ CountPrime Q e o v)) ∧
    (∀ h, IntrinsicSum Q l e h →
      ((∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
      (∀ i, rc_count Q e o i → ∃ m L G W k u x a n s g,
        rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ Smaller Q e o i m ∧ am_mul Q e o m m L ∧
        OPGridRun Q e o (OPGridDist Q e o m) L G W ∧ rc_count Q e o W ∧ (¬ SameRow Q W o) ∧
        OPBatch Q e o d o k u ∧ Within Q e o k m ∧ am_mul Q e o d k x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ am_mul Q e o t n s ∧
        am_mul Q e o h L g ∧ Within Q e o s g ∧ ¬ CountDvd Q e o u W))) ∧
    (∀ f n c s p a b j, IntrinsicSum Q t d f → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p → CountDvd Q e o p n →
      am_mul Q e o p p a → am_mul Q e o a p b → am_mul Q e o l b j → Smaller Q e o j n) ∧
    (∀ r k a h b p x n N m j u, CountPrime Q e o r → (¬ CountDvd Q e o r d) →
      rpow_at Q e o r k a → DivisorRead Q e o a h b → CountPrime Q e o p → SameRow Q b p →
      rc_count Q e o x → IntrinsicSum Q x x n → IntrinsicSum Q p e n → am_mul Q e o N x m →
      DivisorRead Q e o m j u → am_mul Q e o N a u → (¬ CountDvd Q e o d m) →
      (¬ SameRow Q r t) → am_mul Q e o t t N → False) ∧
    (∀ k u, rc_count Q e o k → am_mul Q e o d k u →
      ∃ U z g V, OPBatch Q e o d o k U ∧ rc_count Q e o z ∧
        (∀ p h, CountPrime Q e o p → CountDvd Q e o p U → am_mul Q e o p p h →
          CongruentCount Q e o h z p) ∧ IntrinsicSum Q z d g ∧ OPBatch Q e o g o k V ∧
      ∀ p h, CountPrime Q e o p → Smaller Q e o u p → am_mul Q e o p p h → CountDvd Q e o p U →
      ∃ j x a n q, OPResidueBand Q e o k j ∧ am_mul Q e o d j x ∧ am_mul Q e o x x a ∧
        IntrinsicSum Q a e n ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
      CountDvd Q e o p V ∧ (¬ CountDvd Q e o h U) ∧ Smaller Q e o q p ∧
      (CountDvd Q e o h V ↔ SameRow Q q e) ∧ (CountDvd Q e o h V ↔ CountPrime Q e o n) ∧
      ∀ t s F W i j' b, rc_count Q e o t → am_mul Q e o z t s → IntrinsicSum Q s d F →
        OPBatch Q e o F o k W → am_mul Q e o t U i → am_mul Q e o t V j' → IntrinsicSum Q U j' b →
        CountDvd Q e o p W ∧ (CountDvd Q e o h W ↔ CongruentCount Q e o h b i) ∧
        (CongruentCount Q e o h b i ↔ CongruentCount Q e o p t q) ∧
        (Smaller Q e o t p → (CongruentCount Q e o h b i ↔ SameRow Q t q))) ∧
    ((∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
      (∀ i, rc_count Q e o i → ∃ k u U z g V p h,
        rc_count Q e o k ∧ am_mul Q e o d k u ∧ OPBatch Q e o d o k U ∧ rc_count Q e o z ∧
        (∀ p h, CountPrime Q e o p → CountDvd Q e o p U → am_mul Q e o p p h →
          CongruentCount Q e o h z p) ∧ IntrinsicSum Q z d g ∧ OPBatch Q e o g o k V ∧
        CountPrime Q e o p ∧ Smaller Q e o u p ∧ Smaller Q e o i p ∧ am_mul Q e o p p h ∧
        CountDvd Q e o p U ∧ CountDvd Q e o h V)) ∧
    (∀ F S T n c s p k a m j u v, IntrinsicSum Q l e F → IntrinsicSum Q t t S →
      IntrinsicSum Q S e T → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
      rc_count Q e o v → am_mul Q e o a v u → Within Q e o T v) ∧
    (∀ F S T n c s p k a h y, IntrinsicSum Q l e F → IntrinsicSum Q t t S →
      IntrinsicSum Q S e T → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) →
      CountDvd Q e o a n → am_mul Q e o a a h → am_mul Q e o T h y → Smaller Q e o y s) ∧
    (∀ F S T U n c s p k a m j u v, IntrinsicSum Q l e F → IntrinsicSum Q t l S →
      IntrinsicSum Q S e T → IntrinsicSum Q T e U → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → rc_count Q e o v → am_mul Q e o a v u → Within Q e o U v) ∧
    (∀ F S T U n c s p k a h y, IntrinsicSum Q l e F → IntrinsicSum Q t l S →
      IntrinsicSum Q S e T → IntrinsicSum Q T e U → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → (¬ SameRow Q k o) → CountDvd Q e o a n → am_mul Q e o a a h →
      am_mul Q e o U h y → Smaller Q e o y s) ∧
    (∀ s u i j g F r, am_mul Q e o t d s → am_mul Q e o s t u → am_mul Q e o l d i →
      am_mul Q e o i u j → rc_count Q e o g → (¬ SameRow Q g o) → am_mul Q e o d g F →
      rc_count Q e o r → (¬ SameRow Q r o) → CountDvd Q e o d r →
      ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
      ∀ k h y u v D' W E, rc_count Q e o k → Within Q e o z k →
        rc_count Q e o h → am_mul Q e o j h y → Within Q e o y k →
        am_mul Q e o F k u → am_mul Q e o r u v → am_mul Q e o v v D' →
        rpow_at Q e o D' h W → rc_count Q e o E → (¬ SameRow Q E o) → Within Q e o E W →
      ∃ j x a n p q, OPResidueBand Q e o k j ∧ am_mul Q e o F j x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o p ∧
        Smaller Q e o v p ∧ Within Q e o p D' ∧ rc_count Q e o q ∧
        am_mul Q e o p q n ∧ (¬ CountDvd Q e o p E) ∧
        ∃ y, am_mul Q e o r q y ∧ Within Q e o y x) ∧
    (∀ s u i j g F H, am_mul Q e o t d s → am_mul Q e o s t u → am_mul Q e o l d i →
      am_mul Q e o i u j → rc_count Q e o g → (¬ SameRow Q g o) → am_mul Q e o d g F →
      rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ m r z, am_mul Q e o j H m ∧ am_mul Q e o F m r ∧
        rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
      ∀ L h k u v, rc_count Q e o L → Within Q e o z L → am_mul Q e o H L h →
        am_mul Q e o j h k → am_mul Q e o F k u → am_mul Q e o r u v →
      ∃ q S P', OPResidueBand Q e o L q ∧ OPRowProduct Q e o S H P' ∧
        ∀ p, S p → CountPrime Q e o p ∧ Smaller Q e o v p ∧
          ∃ a x b n, OPResidueBand Q e o k a ∧ am_mul Q e o F a x ∧
            am_mul Q e o x x b ∧ IntrinsicSum Q b e n ∧ am_mul Q e o p q n) ∧
    (∀ s u i j J H m g F, am_mul Q e o t d s → am_mul Q e o s t u → am_mul Q e o l d i →
      am_mul Q e o i u j → am_mul Q e o j d J → am_mul Q e o J H m → rc_count Q e o g →
      (¬ SameRow Q g o) → am_mul Q e o d g F → rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ r z, am_mul Q e o F m r ∧
        rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
      ∀ L h k u v, rc_count Q e o L → Within Q e o z L → am_mul Q e o H L h →
        am_mul Q e o J h k → am_mul Q e o F k u → am_mul Q e o r u v →
      ∃ q S P', OPResidueBand Q e o L q ∧ OPRowProduct Q e o S H P' ∧
        ∀ p, S p → (CountPrime Q e o p ∧ Smaller Q e o v p ∧
          ∃ a x b n, OPResidueBand Q e o k a ∧ am_mul Q e o F a x ∧
            am_mul Q e o x x b ∧ IntrinsicSum Q b e n ∧ am_mul Q e o p q n) ∧
          ∃ a R y, OPResidueBand Q e o L a ∧ OPManyBlock Q e o F k v m p a ∧
            OPRowProduct Q e o R H y ∧ ∀ p', R p' → OPManyBlock Q e o F k v m p' a) ∧
    (∀ b H, rc_count Q e o b → rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ m F r Z, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ rc_count Q e o F ∧ Smaller Q e o b F ∧
        CountDvd Q e o d F ∧ am_mul Q e o F m r ∧ rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
        (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m → CountDvd Q e o i F) ∧
        (∀ y z q a c g, IntrinsicSum Q y m z → rc_count Q e o q →
          OPNearHit Q e o F y z q a → OPNearHit Q e o F y z q c → OPNearHit Q e o F y z q g →
          (¬ SameRow Q a c) → (¬ SameRow Q a g) → (¬ SameRow Q c g) → SameRow Q q e) ∧
      ∀ L, rc_count Q e o L → Within Q e o Z L →
      ∃ k u v, am_mul Q e o m L k ∧ am_mul Q e o F k u ∧ am_mul Q e o r u v ∧
      ∃ q S P', OPResidueBand Q e o L q ∧ OPRowProduct Q e o S H P' ∧
        (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y b → SameRow Q y e) ∧
        ∀ p, S p → (CountPrime Q e o p ∧ Smaller Q e o v p ∧
          ∃ a x c n, OPResidueBand Q e o k a ∧ am_mul Q e o F a x ∧
            am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧ am_mul Q e o p q n) ∧
          ∃ a R y, OPResidueBand Q e o L a ∧ OPManyBlock Q e o F k v m p a ∧
            OPRowProduct Q e o R H y ∧ ∀ p', R p' → OPManyBlock Q e o F k v m p' a) ∧
    (∀ F N n c s p k a m j u v, IntrinsicSum Q l e F → am_mul Q e o t t N →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u →
      am_mul Q e o a m n → (¬ CountDvd Q e o p m) → rc_count Q e o v → am_mul Q e o a v u →
      Smaller Q e o N v) ∧
    (∀ F N n c s p k a h y, IntrinsicSum Q l e F → am_mul Q e o t t N →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) → CountDvd Q e o a n →
      am_mul Q e o a a h → am_mul Q e o F h y → Smaller Q e o y n) ∧
    (∀ S n c s p k a m j u L W N x y z, CountPrime Q e o S → (¬ CountDvd Q e o S d) →
      (¬ CountDvd Q e o d S) → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
      am_mul Q e o S a u → IntrinsicSum Q k e L → am_mul Q e o S L W → am_mul Q e o W W N →
      am_mul Q e o N N x → am_mul Q e o p x y → am_mul Q e o l y z →
      Smaller Q e o a m ∧ Within Q e o m z) ∧
    (∀ F S n c s p k a m j u L r, IntrinsicSum Q l e F → CountPrime Q e o S →
      (¬ CountDvd Q e o S d) → (¬ CountDvd Q e o d S) → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → am_mul Q e o S a u → IntrinsicSum Q k e L → am_mul Q e o S S r →
      Smaller Q e o L r ∧ CongruentCount Q e o t p e ∧
      ∃ x i b h, rc_count Q e o x ∧ am_mul Q e o r x m ∧ (¬ CountDvd Q e o S x) ∧
        DivisorRead Q e o r i b ∧ CountDvd Q e o b a ∧ rpow_at Q e o p h b ∧ ¬ SameRow Q h o) ∧
    (∀ b H, rc_count Q e o b → rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ m F r Z, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ rc_count Q e o F ∧ Smaller Q e o b F ∧
        CountDvd Q e o d F ∧ am_mul Q e o F m r ∧ rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
        (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m → CountDvd Q e o i F) ∧
      ∀ L, rc_count Q e o L → Within Q e o Z L →
      ∃ k u v, am_mul Q e o m L k ∧ am_mul Q e o F k u ∧ am_mul Q e o r u v ∧
      ∃ a S V, OPResidueBand Q e o L a ∧ OPRowProduct Q e o S H V ∧
        (∀ p, S p → OPManyBlock Q e o F k v m p a ∧
          ∃ q R W, OPResidueBand Q e o L q ∧ OPNestHit Q e o F k v p q ∧
            OPRowProduct Q e o R H W ∧ ∀ p', R p' → OPNestHit Q e o F k v p' q) ∧
        (∀ p, S p → ∃ q, OPNestEcho Q e o d b H p q) ∧
        ∀ j g, IntrinsicSum Q j j g → Smaller Q e o g H → OPNestAvoid Q e o d b S j) ∧
    (∀ b H, rc_count Q e o b → rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ S v, OPRowProduct Q e o S H v ∧ (∀ p, S p → ∃ q, OPNestEcho Q e o d b H p q) ∧
        ∀ k, Smaller Q e o k H → OPNestAvoid Q e o d b S k) ∧
    (∀ h v b (S : X → Prop), OPRowProduct Q e o S h v →
      (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) →
      ((∀ k, Smaller Q e o k h → OPNestAvoid Q e o d b S k) ↔
        (∃ p, S p ∧ OPNestRead Q e o d b p e) ∨
        (∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
          (¬ SameRow Q p r) → CountCoprime Q e o q i))) ∧
    (∀ h v b (S : X → Prop), OPRowProduct Q e o S h v →
      (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) →
      (OPNestAvoid Q e o d b S h ↔ ∃ p, S p ∧ OPNestRead Q e o d b p e)) ∧
    ((∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
      (∀ b H, rc_count Q e o b → rc_count Q e o H → (¬ SameRow Q H o) →
        ∃ S v, OPRowProduct Q e o S H v ∧ (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) ∧
          OPNestAvoid Q e o d b S H)) ∧
    (∀ S p R i b h L u, CountPrime Q e o S → CountPrime Q e o p → am_mul Q e o S S R →
      DivisorRead Q e o R i b → rpow_at Q e o p h b → rpow_at Q e o p L u →
      CongruentCount Q e o S u e → CountDvd Q e o h L) ∧
    (∀ F n c s p k a m j u v, IntrinsicSum Q l e F → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → am_mul Q e o a v u → ¬ CountPrime Q e o v) ∧
    (∀ F N n c s p k a m j u z, IntrinsicSum Q l e F → am_mul Q e o t t N →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u →
      am_mul Q e o a m n → (¬ CountDvd Q e o p m) → IntrinsicSum Q m m z →
      ∃ v q r, CountGCD Q e o z u v ∧ am_mul Q e o a v u ∧ Smaller Q e o N v ∧
        (¬ CountPrime Q e o v) ∧ CountPrime Q e o q ∧ rc_count Q e o r ∧
        (¬ SameRow Q r o) ∧ (¬ SameRow Q r e) ∧ am_mul Q e o q r v) ∧
    (∀ g F y J z q a b U, rc_count Q e o g → am_mul Q e o d g F →
      (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i J → CountDvd Q e o i F) →
      IntrinsicSum Q y J z → rc_count Q e o q → OPNearHit Q e o F y z q a →
      OPNearHit Q e o F y z q b → (¬ SameRow Q a b) → OPBatch Q e o g o J U → CountDvd Q e o q U) ∧
    (∀ H, rc_count Q e o H →
      ∃ W, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ ∀ b, rc_count Q e o b →
      ∃ A C R V, rc_count Q e o A ∧ IntrinsicSum Q A W C ∧ OPRowProduct Q e o R H V ∧
        (∀ p, R p → ∃ q, OPNestEcho Q e o d b H p q ∧ OPSpaceAt Q e o d b A C p q) ∧
        (∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
          (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧
        ∀ j, Smaller Q e o j H → OPNestAvoid Q e o d b R j) ∧
    (∀ F S n c s p k a m j u, IntrinsicSum Q l e F → IntrinsicSum Q F F S →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u →
      am_mul Q e o a m n → (¬ CountDvd Q e o p m) → am_mul Q e o S a u → False) ∧
    (∀ F N S R n c s p k a m j u v, IntrinsicSum Q l e F → am_mul Q e o t t N →
      IntrinsicSum Q t l S → am_mul Q e o d S R → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → rc_count Q e o v → am_mul Q e o a v u → Within Q e o R v) ∧
    (∀ F N S n c s p k a h y, IntrinsicSum Q l e F → am_mul Q e o t t N →
      IntrinsicSum Q t l S → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) →
      CountDvd Q e o a n → am_mul Q e o a a h → am_mul Q e o S h y → Smaller Q e o y n) ∧
    (∀ H, rc_count Q e o H →
      ∃ W, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧
      ∀ T, rc_count Q e o T → (¬ SameRow Q T o) →
      ∃ r, am_mul Q e o W T r ∧
      ∀ b, rc_count Q e o b →
      ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ L, rc_count Q e o L → Within Q e o Z L →
      ∃ u v, am_mul Q e o r L u ∧ am_mul Q e o r u v ∧
      ∃ j U z l' V, rc_count Q e o j ∧ am_mul Q e o d j u ∧ OPBatch Q e o d o j U ∧
        rc_count Q e o z ∧ (∀ p a, CountPrime Q e o p → CountDvd Q e o p U →
          am_mul Q e o p p a → CongruentCount Q e o a z p) ∧
        IntrinsicSum Q z d l' ∧ OPBatch Q e o l' o j V ∧
      ∃ A C R P', rc_count Q e o A ∧ IntrinsicSum Q A W C ∧ Within Q e o C u ∧
        OPRowProduct Q e o R H P' ∧
        (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q) ∧
        (∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
          (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧
        ∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b R i) ∧
    (∀ d b T A C j L z V v p q, OPChorusEntry Q e o d b T A C j L z V v p q →
      OPChorusHit Q e o d j L z p q ∧
        ∀ t, OPChorusHit Q e o d j L z p t → SameRow Q t q) ∧
    (∀ d b T A C j L z V v p q r h t s, OPChorusEntry Q e o d b T A C j L z V v p q →
      OPChorusEntry Q e o d b T A C j L z V v r h → CountCoprime Q e o q h →
      OPChorusHit Q e o d j L z p t → OPChorusHit Q e o d j L z r s →
      (CountDvd Q e o t s ↔ SameRow Q q e)) ∧
    (∀ z j b T A C L V v p q r i t, rc_count Q e o z → rc_count Q e o j →
      OPChorusEntry Q e o d b T A C j L z V v p q →
      OPChorusEntry Q e o d b T A C j L z V v r i → CountCoprime Q e o q i →
      (¬ SameRow Q p r) → OPChorusHit Q e o d j L z p t → OPChorusHit Q e o d j L z r t →
      ∃ x y a c, rc_count Q e o x ∧ rc_count Q e o y ∧ (¬ SameRow Q x y) ∧
        Smaller Q e o b x ∧ Smaller Q e o b y ∧ CountDvd Q e o d x ∧ CountDvd Q e o d y ∧
        Smaller Q e o x p ∧ Smaller Q e o y r ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e p ∧ CountPrime Q e o p ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ CountPrime Q e o r) ∧
    (∀ b d T A C j L z V v p q r i t s, rc_count Q e o b →
      OPChorusEntry Q e o d b T A C j L z V v p q →
      OPChorusEntry Q e o d b T A C j L z V v r i → CountCoprime Q e o q i →
      OPChorusHit Q e o d j L z p t → OPChorusHit Q e o d j L z r s →
      ∃ S Y, OPRowProduct Q e o S T Y ∧
        ∀ a, S a → CountPrime Q e o a ∧ Smaller Q e o v a ∧
          ∃ x c n, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
            Smaller Q e o x a ∧ am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧ am_mul Q e o a q n ∧
            (CountPrime Q e o n ↔ CountDvd Q e o t s)) ∧
    (∀ F S R n c s p k a m j u, IntrinsicSum Q l e F → IntrinsicSum Q t l S →
      IntrinsicSum Q S S R → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
      am_mul Q e o R a u → False) ∧
    (∀ F N S R n c s p k a m j u v, IntrinsicSum Q l e F → am_mul Q e o t t N →
      IntrinsicSum Q t l S → IntrinsicSum Q S S R → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → rc_count Q e o v → am_mul Q e o a v u → Smaller Q e o R v) ∧
    (∀ F N S R T n c s p k a i b h y, IntrinsicSum Q l e F → am_mul Q e o t t N →
      IntrinsicSum Q t l S → IntrinsicSum Q S S R → IntrinsicSum Q R e T →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) → CountDvd Q e o a n →
      DivisorRead Q e o a i b → am_mul Q e o a b h → am_mul Q e o T h y → Within Q e o y s) ∧
    (∀ F N S R T n c s p k a x z h y, IntrinsicSum Q l e F → am_mul Q e o t t N →
      IntrinsicSum Q t l S → IntrinsicSum Q S S R → IntrinsicSum Q R e T →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) → CountDvd Q e o a n →
      am_mul Q e o p x a → IntrinsicSum Q a x z → am_mul Q e o a z h → am_mul Q e o T h y →
      Within Q e o y s) ∧
    (∀ F N S R T n c s p k a h y, IntrinsicSum Q l e F → am_mul Q e o t t N →
      IntrinsicSum Q t l S → IntrinsicSum Q S S R → IntrinsicSum Q R e T →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) → CountDvd Q e o a n →
      am_mul Q e o a a h → am_mul Q e o T h y → Smaller Q e o y s) ∧
    (∀ F k u v c m B g j i y (S : X → Prop), rc_count Q e o F → (¬ SameRow Q F o) →
      CountDvd Q e o d F → am_mul Q e o F k u → Within Q e o u v → CountPrime Q e o c →
      rc_count Q e o m → (¬ SameRow Q m o) → Smaller Q e o m c → rc_count Q e o B →
      am_mul Q e o m B g → Within Q e o k g → am_mul Q e o d B j → OPRowProduct Q e o S i y →
      (∀ p, S p → ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ CountDvd Q e o c q) →
      Within Q e o i j) ∧
    (∀ m B g k j a y z r (C : X → Prop), rc_count Q e o m → (¬ SameRow Q m o) →
      rc_count Q e o B → am_mul Q e o m B g → Within Q e o k g → am_mul Q e o d B j →
      OPRowProduct Q e o C a y → (∀ c, C c → CountPrime Q e o c ∧ Smaller Q e o m c) →
      am_mul Q e o j a z → Within Q e o z r → OPSiftBudget Q e o d k C r) ∧
    (∀ K W a m B k r y (C : X → Prop), rc_count Q e o K → (¬ SameRow Q K o) →
      am_mul Q e o K d W → am_mul Q e o W a m → rc_count Q e o B → am_mul Q e o m B k →
      am_mul Q e o K r k → OPRowProduct Q e o C a y →
      (∀ c, C c → CountPrime Q e o c ∧ Smaller Q e o m c) → OPSiftBudget Q e o d k C r) ∧
    (∀ H, rc_count Q e o H →
      ∃ s U i j J F m W, am_mul Q e o t d s ∧ am_mul Q e o s t U ∧ am_mul Q e o l d i ∧
      am_mul Q e o i U j ∧ am_mul Q e o j d J ∧ rc_count Q e o F ∧ (¬ SameRow Q F o) ∧
      rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ am_mul Q e o F m W ∧ rc_count Q e o W ∧
      (¬ SameRow Q W o) ∧
      ∀ T, rc_count Q e o T → (¬ SameRow Q T o) →
      ∃ r, am_mul Q e o W T r ∧
      ∀ b, rc_count Q e o b →
      ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ L, rc_count Q e o L → Within Q e o Z L →
      ∃ a k u v, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧ am_mul Q e o J a k ∧
      am_mul Q e o F k u ∧ am_mul Q e o r L u ∧ am_mul Q e o r u v ∧
      (∀ V N A B Y (E : X → Prop), am_mul Q e o J d V → am_mul Q e o V A N →
        rc_count Q e o B → am_mul Q e o N B L → OPRowProduct Q e o E A Y →
        (∀ c, E c → CountPrime Q e o c ∧ Smaller Q e o N c) → OPSiftBudget Q e o d k E a) ∧
      ∀ E, OPSiftBudget Q e o d k E a →
      ∃ j U z l' V, rc_count Q e o j ∧ am_mul Q e o d j u ∧ OPBatch Q e o d o j U ∧
        rc_count Q e o z ∧ (∀ p a, CountPrime Q e o p → CountDvd Q e o p U →
          am_mul Q e o p p a → CongruentCount Q e o a z p) ∧
        IntrinsicSum Q z d l' ∧ OPBatch Q e o l' o j V ∧
      ∃ A C R P', rc_count Q e o A ∧ IntrinsicSum Q A W C ∧ Within Q e o C u ∧
        OPRowProduct Q e o R H P' ∧
        (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
          ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c ∧ ¬ E c) ∧
        (∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
          (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧
        ∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b R i) ∧
    (∀ b T A C j L z V v m i y (E R B : X → Prop), rc_count Q e o b →
      (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
          ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c ∧ ¬ E c) →
      OPNestAvoid Q e o d b R i → OPRowProduct Q e o B i y → (∀ c, B c → CountPrime Q e o c) →
      ∃ p q S Y, R p ∧ OPChorusHit Q e o d j L z p q ∧ OPRowProduct Q e o S T Y ∧
        (∀ c, CountPrime Q e o c → CountDvd Q e o c q →
          Smaller Q e o m c ∧ Within Q e o c L ∧ (¬ E c) ∧ ¬ B c) ∧
        (SameRow Q q e ∨ ∃ c, CountPrime Q e o c ∧ Smaller Q e o m c ∧ Within Q e o c L ∧
          CountDvd Q e o c q ∧ (¬ E c) ∧ ¬ B c) ∧
        ∀ a, S a → CountPrime Q e o a ∧ Smaller Q e o v a ∧
          ∃ x u n, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
            Smaller Q e o x a ∧ am_mul Q e o x x u ∧ IntrinsicSum Q u e n ∧ am_mul Q e o a q n ∧
            (CountPrime Q e o n ↔ SameRow Q q e)) ∧
    (∀ p k a h b L J m i v U z, CountPrime Q e o p → (¬ CountDvd Q e o d p) →
      CongruentCount Q e o t p e → rpow_at Q e o p k a → DivisorRead Q e o a h b →
      IntrinsicSum Q k e L → rc_count Q e o J → (¬ SameRow Q J o) → IntrinsicSum Q J J L →
      CountDvd Q e o t J → DivisorRead Q e o m i v → (¬ CountDvd Q e o d m) →
      (¬ CountDvd Q e o d v) → rc_count Q e o U → am_mul Q e o U b z → IntrinsicSum Q m m z →
      ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q U ∧ (¬ SameRow Q q t) ∧ CongruentCount Q e o t q e ∧
        ∃ r x g c, am_mul Q e o t r J ∧ rpow_at Q e o p r x ∧
          am_mul Q e o x x g ∧ CountDvd Q e o q c ∧
          ∀ u, IntrinsicSum Q g e u → IntrinsicSum Q c x u) ∧
    (∀ F U n c s p k a m j u, rc_count Q e o F → (¬ CountDvd Q e o d F) →
      (¬ CountDvd Q e o t F) → am_mul Q e o t F U → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → am_mul Q e o U a u →
      ∃ r, CountPrime Q e o r ∧ CountDvd Q e o r F ∧ CongruentCount Q e o t r e) ∧
    (∀ F U n c s p k a m j u, IntrinsicSum Q l e F → am_mul Q e o t F U →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u →
      am_mul Q e o a m n → (¬ CountDvd Q e o p m) → am_mul Q e o U a u → False) ∧
    (∀ F N E n c s p k a m j u v, IntrinsicSum Q l e F → am_mul Q e o t t N →
      am_mul Q e o d N E → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
      rc_count Q e o v → am_mul Q e o a v u → Within Q e o E v) ∧
    (∀ F N n c s p k a i b h y, IntrinsicSum Q l e F → am_mul Q e o t t N →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) → CountDvd Q e o a n →
      DivisorRead Q e o a i b → am_mul Q e o a b h → am_mul Q e o N h y → Within Q e o y n) ∧
    (∀ F N n c s p k a h y, IntrinsicSum Q l e F → am_mul Q e o t t N →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) → CountDvd Q e o a n →
      am_mul Q e o a a h → am_mul Q e o N h y → Smaller Q e o y n) ∧
    (∀ F N E n c s p k a m j u, IntrinsicSum Q l e F → am_mul Q e o t t N →
      am_mul Q e o d N E → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
      am_mul Q e o E a u → False) ∧
    (∀ F T J n c s p k a m j u v, IntrinsicSum Q l e F → am_mul Q e o l F T →
      IntrinsicSum Q T e J → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
      rc_count Q e o v → am_mul Q e o a v u → Within Q e o J v) ∧
    (∀ F T J n c s p k a i b h y, IntrinsicSum Q l e F → am_mul Q e o l F T →
      IntrinsicSum Q T e J → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) →
      CountDvd Q e o a n → DivisorRead Q e o a i b → am_mul Q e o a b h → am_mul Q e o J h y →
      Within Q e o y s) ∧
    (∀ F T J n c s p k a h y, IntrinsicSum Q l e F → am_mul Q e o l F T →
      IntrinsicSum Q T e J → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) →
      CountDvd Q e o a n → am_mul Q e o a a h → am_mul Q e o J h y → Smaller Q e o y s) ∧
    (∀ x A B h y z a b r c s q p, rc_count Q e o x → (¬ SameRow Q x o) → CountDvd Q e o d x →
      am_mul Q e o x x A → IntrinsicSum Q A e B → rc_count Q e o h → (¬ SameRow Q h o) →
      IntrinsicSum Q x h y → IntrinsicSum Q y h z → am_mul Q e o h h a → IntrinsicSum Q a e b →
      am_mul Q e o h b r → am_mul Q e o z z c → IntrinsicSum Q c e s → rc_count Q e o q →
      Within Q e o q x → CountDvd Q e o q B → CountPrime Q e o p → am_mul Q e o p q s →
      CountGCD Q e o r s q) ∧
    (∀ t v b q (S : X → Prop), OPRowProduct Q e o S t v → Smaller Q e o e t →
      (∀ p, S p → OPNestRead Q e o d b p q) → ∃ h r s, OPSpacingPair Q e o d b S h r s) ∧
    (∀ b q h r s (S : X → Prop), rc_count Q e o b → rc_count Q e o q →
      (∀ p, S p → OPNestRead Q e o d b p q) → OPSpacingPair Q e o d b S h r s →
      CountGCD Q e o r s q ∧ (CountCoprime Q e o r s ↔ SameRow Q q e) ∧
        (CountPrime Q e o s ↔ SameRow Q q e)) ∧
    (∀ h k q u v y a b l j r, rc_count Q e o h → rc_count Q e o k → rc_count Q e o q →
      rc_count Q e o u → rc_count Q e o v → IntrinsicSum Q u h y → IntrinsicSum Q y k v →
      am_mul Q e o h u a → am_mul Q e o k v b → CountDvd Q e o q a → CountDvd Q e o q b →
      IntrinsicSum Q h k l → am_mul Q e o h k j → am_mul Q e o j l r → CountDvd Q e o q r) ∧
    (∀ t g b q (S : X → Prop), OPRowProduct Q e o S t g → Smaller Q e o d t →
      (∀ p, S p → OPNestRead Q e o d b p q) → ∃ h k r s, OPSpacingTriangle Q e o d b S h k r s) ∧
    (∀ q b h k r s (S : X → Prop), rc_count Q e o q → (∀ p, S p → OPNestRead Q e o d b p q) →
      OPSpacingTriangle Q e o d b S h k r s →
      CountGCD Q e o r s q ∧ (CountCoprime Q e o r s ↔ SameRow Q q e)) ∧
    (∀ b T A C j L z V v m i y (E R B : X → Prop), rc_count Q e o b → Smaller Q e o d T →
      (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
          ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c ∧ ¬ E c) →
      OPNestAvoid Q e o d b R i → OPRowProduct Q e o B i y → (∀ c, B c → CountPrime Q e o c) →
      ∃ p q S Y, R p ∧ OPChorusHit Q e o d j L z p q ∧ OPRowProduct Q e o S T Y ∧
        (∀ a, S a → OPNestRead Q e o d b a q ∧ Smaller Q e o v a) ∧
        OPSpacingFamily Q e o d b S q ∧
        ((SameRow Q q e ∧ ∀ x n, OPSpacingAt Q e o d b S x n → CountPrime Q e o n) ∨
         ∃ c, CountPrime Q e o c ∧ Smaller Q e o m c ∧ Within Q e o c L ∧
          CountDvd Q e o c q ∧ (¬ E c) ∧ (¬ B c) ∧
          (∀ h r s, OPSpacingPair Q e o d b S h r s → CountDvd Q e o c r) ∧
          ∀ h k r s, OPSpacingTriangle Q e o d b S h k r s → CountDvd Q e o c r)) ∧
    (∀ F S I U V n c s p k a m j u, IntrinsicSum Q l e F → IntrinsicSum Q t l S →
      am_mul Q e o t S I → am_mul Q e o I U V → rc_count Q e o U → (¬ CountDvd Q e o t U) →
      (∀ r, CountPrime Q e o r → CountDvd Q e o r U → ¬ CongruentCount Q e o t r e) →
      (¬ CountDvd Q e o d U) → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
      am_mul Q e o V a u → False) ∧
    (∀ F S I n c s p k a m j u, IntrinsicSum Q l e F → IntrinsicSum Q t l S →
      am_mul Q e o t S I → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
      am_mul Q e o I a u → False) ∧
    (∀ F S I E n c s p k a m j u, IntrinsicSum Q l e F → IntrinsicSum Q t l S →
      IntrinsicSum Q S l I → am_mul Q e o d I E → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → am_mul Q e o E a u → False) ∧
    (∀ F J n c s p k a m j u v, IntrinsicSum Q l e F → am_mul Q e o F F J →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u →
      am_mul Q e o a m n → (¬ CountDvd Q e o p m) → rc_count Q e o v → am_mul Q e o a v u →
      Within Q e o J v) ∧
    (∀ F J n c s p k a i b h y, IntrinsicSum Q l e F → am_mul Q e o F F J →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) → CountDvd Q e o a n →
      DivisorRead Q e o a i b → am_mul Q e o a b h → am_mul Q e o J h y → Within Q e o y s) ∧
    (∀ F J n c s p k a h y, IntrinsicSum Q l e F → am_mul Q e o F F J →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) → CountDvd Q e o a n →
      am_mul Q e o a a h → am_mul Q e o J h y → Smaller Q e o y s) ∧
    (∀ q, rc_count Q e o q → (¬ SameRow Q q o) → (¬ SameRow Q q e) →
      ∃ c, CountPrime Q e o c ∧ CountDvd Q e o c q ∧
        ∀ r, CountPrime Q e o r → CountDvd Q e o r q → Within Q e o c r) ∧
    (∀ h v y b (S : X → Prop), OPRowProduct Q e o S h v →
      (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) → rc_count Q e o y →
      OPDivisorContact Q e o d b S y ∨
        ∃ p q, S p ∧ OPNestRead Q e o d b p q ∧ CountCoprime Q e o q y) ∧
    (∀ h v b (S : X → Prop), OPRowProduct Q e o S h v →
      (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) →
      (∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i) →
      (∃ p, S p ∧ OPNestRead Q e o d b p e) ∨
      ∃ m B, OPContactMinimum Q e o d b S m ∧ OPRowProduct Q e o B h m ∧
        ∀ c, B c → OPContactFactor Q e o d b S c) ∧
    (∀ d b m y (S : X → Prop), OPContactMinimum Q e o d b S m →
      OPContactMinimum Q e o d b S y → SameRow Q m y) ∧
    (∀ d b q c (S : X → Prop), OPSpacingFamily Q e o d b S q → rc_count Q e o c →
      ((∀ h r s, OPSpacingPair Q e o d b S h r s → CountDvd Q e o c r ∧ CountDvd Q e o c s) ↔
        CountDvd Q e o c q) ∧
      ((∀ h k r s, OPSpacingTriangle Q e o d b S h k r s →
        CountDvd Q e o c r ∧ CountDvd Q e o c s) ↔ CountDvd Q e o c q)) ∧
    (∀ b T A C j L z V v y (R : X → Prop), rc_count Q e o b → Smaller Q e o d T →
      (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q) →
      (OPDistanceContact Q e o d b T R y ↔ OPDivisorContact Q e o d b R y)) ∧
    (∀ m l h y x z (B : X → Prop), rc_count Q e o m → rc_count Q e o l →
      OPRowProduct Q e o B h y → (∀ c, B c → Within Q e o m c ∧ Within Q e o c l) →
      rpow_at Q e o m h x → rpow_at Q e o l h z → Within Q e o x y ∧ Within Q e o y z) ∧
    (∀ m h y x (B : X → Prop), rc_count Q e o m → (¬ SameRow Q m o) →
      OPRowProduct Q e o B h y → (∀ c, B c → Within Q e o m c) → Smaller Q e o e h →
      rpow_at Q e o m h x → Smaller Q e o x y) ∧
    (∀ h v b m y (R : X → Prop), OPRowProduct Q e o R h v →
      (∀ p, R p → ∃ q, OPNestRead Q e o d b p q) → OPContactMinimum Q e o d b R m →
      rc_count Q e o y → (¬ SameRow Q y o) → Smaller Q e o y m →
      ∃ p q, R p ∧ OPNestRead Q e o d b p q ∧ CountCoprime Q e o q y) ∧
    (∀ b T A C j L z V v m g H Y x u (E R : X → Prop),
      rc_count Q e o b → Smaller Q e o d T → rc_count Q e o L →
      rc_count Q e o m → IntrinsicSum Q m e g → OPRowProduct Q e o R H Y →
      (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
        ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c ∧ ¬ E c) →
      (∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
        (¬ SameRow Q p r) → CountCoprime Q e o q i) →
      rpow_at Q e o g H x → rpow_at Q e o L H u →
      ((∃ p, R p ∧ OPNestRead Q e o d b p e) ↔
        ∀ y, rc_count Q e o y → (¬ SameRow Q y o) → Within Q e o y u →
          ¬ OPDistanceContact Q e o d b T R y) ∧
      ((∃ p, R p ∧ OPNestRead Q e o d b p e) ∨
        ∃ n B, OPContactMinimum Q e o d b R n ∧ OPDistanceContact Q e o d b T R n ∧
          OPRowProduct Q e o B H n ∧
          (∀ c, B c → OPContactFactor Q e o d b R c ∧
            Within Q e o g c ∧ Within Q e o c L ∧ ¬ E c) ∧
          Within Q e o x n ∧ Within Q e o n u ∧ (Smaller Q e o e H → Smaller Q e o x n) ∧
          ∀ y, rc_count Q e o y → (¬ SameRow Q y o) → Smaller Q e o y n →
            ∃ p q, R p ∧ OPNestRead Q e o d b p q ∧ CountCoprime Q e o q y)) ∧
    (∀ F g n c s p k a m j u L, CountPrime Q e o F → CongruentCount Q e o l F e →
      am_mul Q e o F F g → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
      am_mul Q e o g a u → IntrinsicSum Q k e L →
      CongruentCount Q e o l p e ∧ ∃ J, rc_count Q e o J ∧ (¬ SameRow Q J o) ∧
        (¬ CountDvd Q e o d J) ∧ IntrinsicSum Q J J L ∧ CountDvd Q e o F J) ∧
    (∀ F x a, IntrinsicSum Q l e F → rc_count Q e o x → (¬ CountDvd Q e o d x) →
      Within Q e o F x → am_mul Q e o x x a →
      ∃ y z H, rc_count Q e o y ∧ rc_count Q e o z ∧ am_mul Q e o y z H ∧
        OPFifthBlock Q e o a H ∧
        (¬ ∃ u, rc_count Q e o u ∧ am_mul Q e o u u y) ∧
        (¬ ∃ u, rc_count Q e o u ∧ am_mul Q e o u u z) ∧
        ∀ q, CountPrime Q e o q → (¬ CountDvd Q e o q d) →
          CountDvd Q e o q y → CountDvd Q e o q z → False) ∧
    (∀ F q g a H, IntrinsicSum Q l e F → CountPrime Q e o q → rc_count Q e o g →
      IntrinsicSum Q g e a → OPFifthBlock Q e o a H → CountDvd Q e o q H → (¬ SameRow Q q F) →
      CongruentCount Q e o F q e) ∧
    (∀ F p j y i v R a k x h b L H, IntrinsicSum Q l e F → CountPrime Q e o p →
      rpow_at Q e o p j y → DivisorRead Q e o y i v → IntrinsicSum Q j e R →
      am_mul Q e o p y a → rpow_at Q e o p k x → DivisorRead Q e o x h b →
      IntrinsicSum Q k e L → am_mul Q e o R F L → OPFifthBlock Q e o a H → rc_count Q e o H →
      am_mul Q e o v H b) ∧
    (∀ F n c s p k a m j u v L, IntrinsicSum Q l e F → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → rc_count Q e o v → (¬ CountDvd Q e o d v) → am_mul Q e o v a u →
      IntrinsicSum Q k e L → CountDvd Q e o F L →
      ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ (¬ SameRow Q q F) ∧ CongruentCount Q e o F q e) ∧
    (∀ F g n c s p k a m j u, IntrinsicSum Q l e F → am_mul Q e o F F g →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u →
      am_mul Q e o a m n → (¬ CountDvd Q e o p m) → am_mul Q e o g a u → False) ∧
    (∀ F g h n c s p k a m j u v, IntrinsicSum Q l e F → am_mul Q e o F F g →
      IntrinsicSum Q g e h → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → CountDvd Q e o p a →
      DivisorRead Q e o m j u → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
      rc_count Q e o v → am_mul Q e o a v u → Within Q e o h v) ∧
    (∀ F G J n c s p k a i b h y, IntrinsicSum Q l e F → am_mul Q e o F F G →
      IntrinsicSum Q G e J → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) →
      CountDvd Q e o a n → DivisorRead Q e o a i b → am_mul Q e o a b h → am_mul Q e o J h y →
      Within Q e o y s) ∧
    (∀ F G J n c s p k a h y, IntrinsicSum Q l e F → am_mul Q e o F F G →
      IntrinsicSum Q G e J → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) →
      CountDvd Q e o a n → am_mul Q e o a a h → am_mul Q e o J h y → Smaller Q e o y s) ∧
    (∀ p, CountPrime Q e o p → (¬ CountDvd Q e o d p) → TurnRoot Q e o p →
      ∃ x y, OPForkRoot Q e o p x ∧ OPForkRoot Q e o p y ∧ IntrinsicSum Q x y p ∧
        (¬ SameRow Q x y) ∧ ∀ z, OPForkRoot Q e o p z → SameRow Q z x ∨ SameRow Q z y) ∧
    (∀ m n p x y, rc_count Q e o m → rc_count Q e o n → (¬ SameRow Q m o) → (¬ SameRow Q n o) →
      am_mul Q e o m n p → CountCoprime Q e o m n → OPForkRoot Q e o m x →
      OPForkRoot Q e o n y →
      ∃ z, OPForkRoot Q e o p z ∧ CongruentCount Q e o m z x ∧ CongruentCount Q e o n z y ∧
        ∀ u, OPForkRoot Q e o p u → CongruentCount Q e o m u x →
          CongruentCount Q e o n u y → SameRow Q u z) ∧
    (∀ h m i (S : X → Prop), OPRowProduct Q e o S h m →
      (∀ p, S p → CountPrime Q e o p ∧ (¬ CountDvd Q e o d p) ∧ TurnRoot Q e o p) →
      rpow_at Q e o d h i → ∃ u, OPRowProduct Q e o (OPForkRoot Q e o m) i u) ∧
    (∀ m k v j h i, rc_count Q e o m → (¬ SameRow Q m e) → (¬ CountDvd Q e o d m) →
      OPRowProduct Q e o (OPForkRoot Q e o m) k v → IntrinsicSum Q j e h →
      rpow_at Q e o d h k → rpow_at Q e o d j i →
      ∃ u, OPRowProduct Q e o (fun x => OPForkRoot Q e o m x ∧ CountDvd Q e o d x) i u) ∧
    (∀ m x p a b, rc_count Q e o m → (¬ SameRow Q m e) → OPForkRoot Q e o m x →
      CountPrime Q e o p → Smaller Q e o x p → am_mul Q e o x x a → IntrinsicSum Q a e b →
      CountDvd Q e o p b → CountDvd Q e o p m) ∧
    (∀ m x y p a b r c s, rc_count Q e o m → (¬ SameRow Q m e) → OPForkRoot Q e o m x →
      OPForkRoot Q e o m y → CountDvd Q e o d x → CountDvd Q e o d y → CountPrime Q e o p →
      Smaller Q e o x p → am_mul Q e o x x a → IntrinsicSum Q a e b → CountDvd Q e o p b →
      CountPrime Q e o r → Smaller Q e o y r → am_mul Q e o y y c → IntrinsicSum Q c e s →
      CountDvd Q e o r s → SameRow Q x y) ∧
    (∀ m x y a n, rc_count Q e o m → (¬ SameRow Q m e) → OPForkRoot Q e o m x →
      OPForkRoot Q e o m y → CountDvd Q e o d x → CountDvd Q e o d y → Smaller Q e o x y →
      am_mul Q e o y y a → IntrinsicSum Q a e n → OPForkHistory Q e o d y n) ∧
    (∀ h v j k i l b (S : X → Prop), OPRowProduct Q e o S h v →
      (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) →
      (∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i) →
      IntrinsicSum Q j e h → rpow_at Q e o d h k → rpow_at Q e o d j i → IntrinsicSum Q l e i →
      (∃ p, S p ∧ OPNestRead Q e o d b p e) ∨
        ∃ m B u z, OPContactMinimum Q e o d b S m ∧
          OPRowProduct Q e o B h m ∧ (∀ c, B c → OPContactFactor Q e o d b S c) ∧
          OPRowProduct Q e o (OPForkRoot Q e o m) k u ∧
          OPRowProduct Q e o (fun x => OPForkRoot Q e o m x ∧ CountDvd Q e o d x) i z ∧
          ∃ x R v, OPForkRoot Q e o m x ∧ CountDvd Q e o d x ∧
            OPRowProduct Q e o R l v ∧
            (∀ y, R y ↔ (OPForkRoot Q e o m y ∧ CountDvd Q e o d y) ∧ ¬ SameRow Q y x) ∧
            ∀ y, R y → Smaller Q e o x y ∧
              ∃ a n, am_mul Q e o y y a ∧ IntrinsicSum Q a e n ∧ CountDvd Q e o m n ∧
                OPDivisorContact Q e o d b S n ∧ OPForkHistory Q e o d y n) ∧
    (∀ b T A C j L z V v m g H Y U J k i l (E R : X → Prop),
      rc_count Q e o b → Smaller Q e o d T → rc_count Q e o L →
      IntrinsicSum Q m e g → OPRowProduct Q e o R H Y →
      (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
        ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c ∧ ¬ E c) →
      (∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
        (¬ SameRow Q p r) → CountCoprime Q e o q i) →
      rpow_at Q e o L H U → IntrinsicSum Q J e H → rpow_at Q e o d H k →
      rpow_at Q e o d J i → IntrinsicSum Q l e i → (¬ SameRow Q l o) →
      ((∃ p, R p ∧ OPNestRead Q e o d b p e) ↔
        ∀ x a n, rc_count Q e o x → CountDvd Q e o d x → Smaller Q e o x U →
          am_mul Q e o x x a → IntrinsicSum Q a e n → OPForkHistory Q e o d x n →
          ¬ OPDistanceContact Q e o d b T R n) ∧
      ((∃ p, R p ∧ OPNestRead Q e o d b p e) ∨
        ∃ M' S P', OPContactMinimum Q e o d b R M' ∧ Within Q e o M' U ∧
          OPRowProduct Q e o S l P' ∧ ∀ x, S x → rc_count Q e o x ∧
            CountDvd Q e o d x ∧ Smaller Q e o x M' ∧
            ∃ a n, am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountDvd Q e o M' n ∧
              OPForkHistory Q e o d x n ∧ OPDistanceContact Q e o d b T R n)) ∧
    (∀ F m j u, IntrinsicSum Q l e F → DivisorRead Q e o m j u → (¬ CountDvd Q e o d m) →
      (¬ CountDvd Q e o d u) → CountDvd Q e o F u →
      ∃ r, CountPrime Q e o r ∧ CountDvd Q e o r u ∧ CongruentCount Q e o F r e) ∧
    (∀ F p k a m j u v, IntrinsicSum Q l e F → CountPrime Q e o p → rpow_at Q e o p k a →
      DivisorRead Q e o m j u → (¬ CountDvd Q e o d m) → (¬ CountDvd Q e o d u) →
      rc_count Q e o v → CountDvd Q e o F v → am_mul Q e o v a u →
      (∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ CongruentCount Q e o F q e) ∨
        CongruentCount Q e o F p e) ∧
    (∀ F g h q, IntrinsicSum Q l e F → am_mul Q e o F F g → DivisorRead Q e o g h q →
      CountPrime Q e o q ∧ CongruentCount Q e o F q e) ∧
    (∀ F S I g h q, IntrinsicSum Q l e F → IntrinsicSum Q t l S → IntrinsicSum Q S l I →
      rpow_at Q e o F l g → DivisorRead Q e o g h q →
      CountPrime Q e o I ∧ CountDvd Q e o I q ∧ CongruentCount Q e o F I e) ∧
    (∀ F n c s p k a m j u v H, IntrinsicSum Q l e F → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → rc_count Q e o v → (¬ CountDvd Q e o d v) → am_mul Q e o v a u →
      CountDvd Q e o F v → CountMultiplicity Q e o F v H →
      (∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ CongruentCount Q e o F q e) ∨
        (CongruentCount Q e o l p e ∧ CongruentCount Q e o F p e ∧
         CountMultiplicity Q e o F m H ∧ CountDvd Q e o d H ∧
         ∀ i z, DivisorRead Q e o a i z → ¬ CountDvd Q e o F z)) ∧
    (∀ F n c s p k a m j u v H L, IntrinsicSum Q l e F → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → rc_count Q e o v → (¬ CountDvd Q e o d v) → am_mul Q e o v a u →
      CountDvd Q e o F v → CountMultiplicity Q e o F v H → IntrinsicSum Q H e L →
      ((¬ CountDvd Q e o d H) ∨ CountDvd Q e o t L ∨ CountDvd Q e o F L) →
      ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ CongruentCount Q e o F q e) ∧
    (∀ F n c s p k a m j u v G Z, IntrinsicSum Q l e F → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → CountPrime Q e o p →
      rpow_at Q e o p k a → CountDvd Q e o p a → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → rc_count Q e o v → (¬ CountDvd Q e o d v) → am_mul Q e o v a u →
      CountDvd Q e o F v → IntrinsicSum Q t t G → rpow_at Q e o F G Z →
      (∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ CongruentCount Q e o F q e) ∨
        (CountDvd Q e o Z v ∧ CountDvd Q e o Z m ∧ CongruentCount Q e o F p e ∧
          ∃ H L, CountMultiplicity Q e o F v H ∧ CountMultiplicity Q e o F m H ∧
            CountDvd Q e o d H ∧ Within Q e o G H ∧ IntrinsicSum Q H e L ∧
            (¬ CountDvd Q e o t L) ∧ ¬ CountDvd Q e o F L)) ∧
    (∀ h c y z m x g r a b i j k l, rc_count Q e o h → rc_count Q e o c → rc_count Q e o y →
      rc_count Q e o z → (¬ SameRow Q z o) → am_mul Q e o h c m → IntrinsicSum Q z x m →
      rc_count Q e o g → (¬ SameRow Q g o) → IntrinsicSum Q y g x → CountDvd Q e o h g →
      CountPrime Q e o r → (¬ CountDvd Q e o r m) → am_mul Q e o x x a → IntrinsicSum Q a e b →
      CountDvd Q e o r b → am_mul Q e o y y i → IntrinsicSum Q i e j → CountDvd Q e o r j →
      am_mul Q e o z z k → IntrinsicSum Q k e l → CountDvd Q e o r l → Smaller Q e o r c) ∧
    (∀ r u m x z a n c s, CountPrime Q e o r → am_mul Q e o r r u → (¬ CountDvd Q e o d m) →
      CountDvd Q e o r m → (¬ CountDvd Q e o u m) → rc_count Q e o x → rc_count Q e o z →
      IntrinsicSum Q x z m → am_mul Q e o x x a → IntrinsicSum Q a e n → am_mul Q e o z z c →
      IntrinsicSum Q c e s → CountDvd Q e o u n → CountDvd Q e o u s → False) ∧
    (∀ h u c m, rc_count Q e o h → (¬ SameRow Q h o) → (¬ SameRow Q h e) →
      (¬ CountDvd Q e o d h) → OPForkRoot Q e o h u → CountPrime Q e o c →
      (¬ CountDvd Q e o d c) → TurnRoot Q e o c → am_mul Q e o h c m → CountCoprime Q e o h c →
      ∃ x y z g, OPForkRoot Q e o m x ∧ OPForkRoot Q e o m y ∧ OPForkRoot Q e o m z ∧
        (¬ SameRow Q z o) ∧ IntrinsicSum Q z x m ∧ rc_count Q e o g ∧
        (¬ SameRow Q g o) ∧ IntrinsicSum Q y g x ∧ CountDvd Q e o h g ∧
        (¬ SameRow Q y x) ∧ (¬ SameRow Q z x) ∧ (¬ SameRow Q z y)) ∧
    (∀ h m b (S : X → Prop) (B : X → Prop), OPRowProduct Q e o B h m →
      (∀ a, B a → OPContactFactor Q e o d b S a) →
      (∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i) →
      Within Q e o d h → OPDivisorContact Q e o d b S m →
      ∃ x y z i a l j t k, rc_count Q e o x ∧ rc_count Q e o y ∧ rc_count Q e o z ∧
        Smaller Q e o x m ∧ Smaller Q e o y m ∧ Smaller Q e o z m ∧
        (¬ SameRow Q y x) ∧ (¬ SameRow Q z x) ∧ (¬ SameRow Q z y) ∧ IntrinsicSum Q z x m ∧
        am_mul Q e o x x i ∧ IntrinsicSum Q i e a ∧ am_mul Q e o y y l ∧ IntrinsicSum Q l e j ∧
        am_mul Q e o z z t ∧ IntrinsicSum Q t e k ∧
        CountDvd Q e o m a ∧ CountDvd Q e o m j ∧ CountDvd Q e o m k ∧
        ∀ p q, S p → OPNestRead Q e o d b p q →
          ∃ r, CountDvd Q e o r m ∧ OPTrioExact Q e o q a j k r) ∧
    (∀ p x a n q u, CountPrime Q e o p → rc_count Q e o x → Smaller Q e o x p →
      am_mul Q e o x x a → IntrinsicSum Q a e n → rc_count Q e o q → am_mul Q e o p q n →
      rc_count Q e o u → ((Within Q e o u x ∧ CountDvd Q e o u n) ↔ CountDvd Q e o u q)) ∧
    (∀ H v L U b (S : X → Prop), OPRowProduct Q e o S H v → Within Q e o d H →
      rc_count Q e o L → rpow_at Q e o L H U →
      (∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ Within Q e o q L) →
      (∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i) →
      ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPTrioWindow Q e o d U S) ∧
      ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPTrioWindow Q e o d U S)) ∧
    (∀ h v b m (S : X → Prop), OPRowProduct Q e o S h v →
      (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) → OPDivisorContact Q e o d b S m →
      ∃ y, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ Within Q e o y v ∧
        OPDivisorContact Q e o d b S y) ∧
    (∀ H v b (S : X → Prop), OPRowProduct Q e o S H v → Within Q e o d H →
      (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) →
      (∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b S i) →
      ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPTrioWindow Q e o d v S) ∧
      ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPTrioWindow Q e o d v S)) ∧
    (∀ b H, rc_count Q e o b → rc_count Q e o H → Within Q e o d H →
      ∃ S v, OPRowProduct Q e o S H v ∧ (∀ p, S p → ∃ q, OPNestEcho Q e o d b H p q) ∧
        (∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b S i) ∧
        ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPTrioWindow Q e o d v S) ∧
        ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPTrioWindow Q e o d v S)) ∧
    ((∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
      (∀ b H, rc_count Q e o b → rc_count Q e o H → Within Q e o d H →
        ∃ S v, OPRowProduct Q e o S H v ∧ (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) ∧
          (∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b S i) ∧ ¬ OPTrioWindow Q e o d v S)) ∧
    (∀ p k a h b L v z C c s l n, CountPrime Q e o p → (¬ CountDvd Q e o d p) →
      rpow_at Q e o p k a → DivisorRead Q e o a h b → IntrinsicSum Q k e L → rc_count Q e o v →
      am_mul Q e o v b z → DivisorRead Q e o C c s → (¬ CountDvd Q e o d C) →
      CountDvd Q e o s a → CountDvd Q e o C z → am_mul Q e o v L l → am_mul Q e o l l n →
      CountDvd Q e o C n) ∧
    (∀ F G J n c s p k a h b m j u L, IntrinsicSum Q l e F → am_mul Q e o F F G →
      IntrinsicSum Q G e J → DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) →
      DivisorRead Q e o a h b → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → IntrinsicSum Q k e L →
      ∃ v z r y, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ (¬ SameRow Q v e) ∧
        (¬ CountDvd Q e o p v) ∧ Within Q e o J v ∧ am_mul Q e o v a u ∧
        IntrinsicSum Q m m z ∧ am_mul Q e o v b z ∧ am_mul Q e o v L r ∧
        am_mul Q e o r r y ∧ ∀ C i R, CountDvd Q e o C m → DivisorRead Q e o C i R →
          CountDvd Q e o R a → CountDvd Q e o C y) ∧
    (∀ p k A v m c S j t y z, CountPrime Q e o p → rpow_at Q e o p k A → rc_count Q e o v →
      (¬ CountDvd Q e o p v) → (¬ SameRow Q v e) → DivisorRead Q e o m c S →
      am_mul Q e o v A S → IntrinsicSum Q j e t → rpow_at Q e o d j y → rpow_at Q e o d t z →
      Within Q e o v z →
      ∃ q i Y R h W l V g u b a B C, CountPrime Q e o q ∧ CountMultiplicity Q e o q m i ∧
        (¬ SameRow Q i o) ∧ rpow_at Q e o q i Y ∧ am_mul Q e o Y R m ∧
        (¬ CountDvd Q e o q R) ∧ DivisorRead Q e o Y h W ∧ DivisorRead Q e o R l V ∧
        am_mul Q e o W V S ∧ rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ (¬ SameRow Q g e) ∧
        rc_count Q e o u ∧ (¬ CountDvd Q e o p u) ∧ am_mul Q e o g u v ∧
        IntrinsicSum Q a b k ∧ rpow_at Q e o p b B ∧ rpow_at Q e o p a C ∧
        am_mul Q e o g B W ∧ am_mul Q e o u C V ∧ Within Q e o u y) ∧
    (∀ p k A v m c S t z, CountPrime Q e o p → rpow_at Q e o p k A → rc_count Q e o v →
      (¬ CountDvd Q e o p v) → DivisorRead Q e o m c S → am_mul Q e o v A S →
      rpow_at Q e o d t z → Within Q e o v z → OPSharePart Q e o p k A m S v t) ∧
    (∀ n c s p k a h b m j u L, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a → (¬ SameRow Q k o) →
      DivisorRead Q e o a h b → DivisorRead Q e o m j u → am_mul Q e o a m n →
      (¬ CountDvd Q e o p m) → IntrinsicSum Q k e L →
      ∃ v z r y, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ (¬ SameRow Q v e) ∧
        (¬ CountDvd Q e o p v) ∧ am_mul Q e o v a u ∧ IntrinsicSum Q m m z ∧
        am_mul Q e o v b z ∧ am_mul Q e o v L r ∧ am_mul Q e o r r y ∧
        (∃ Z, rpow_at Q e o d v Z ∧ Within Q e o v Z) ∧
        ∀ t Z, rpow_at Q e o d t Z → Within Q e o v Z →
          ∃ C h U i x g l D', CountDvd Q e o C m ∧ DivisorRead Q e o C h U ∧
            CountDvd Q e o U a ∧ rpow_at Q e o p i U ∧ CountDvd Q e o C y ∧
            IntrinsicSum Q C C D' ∧ Within Q e o U D' ∧ rc_count Q e o x ∧
            OPShareSource Q e o p m v x ∧ am_mul Q e o t x g ∧ IntrinsicSum Q i g l ∧
            Within Q e o k l) ∧
    (∀ q, rc_count Q e o q → (¬ SameRow Q q o) →
      ((∃ c s, CountPrime Q e o c ∧ am_mul Q e o c c s ∧ CountDvd Q e o s q) ∨
        OPClean Q e o q)) ∧
    (∀ p q n, CountPrime Q e o p → rc_count Q e o q → am_mul Q e o p q n →
      (¬ CountDvd Q e o p q) → (OPClean Q e o q ↔ OPClean Q e o n)) ∧
    (∀ F k u v c C m B g j i y (S : X → Prop), rc_count Q e o F → (¬ SameRow Q F o) →
      CountDvd Q e o d F → am_mul Q e o F k u → Within Q e o u v → CountPrime Q e o c →
      am_mul Q e o c c C → Smaller Q e o m C → rc_count Q e o m → (¬ SameRow Q m o) →
      rc_count Q e o B → am_mul Q e o m B g → Within Q e o k g → am_mul Q e o d B j →
      OPRowProduct Q e o S i y →
      (∀ p, S p → ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ CountDvd Q e o C q) →
      Within Q e o i j) ∧
    (∀ F k u v l z j i y t (S : X → Prop), rc_count Q e o F → (¬ SameRow Q F o) →
      CountDvd Q e o d F → am_mul Q e o F k u → Within Q e o u v → IntrinsicSum Q d d l →
      rc_count Q e o k → am_mul Q e o l k z → rc_count Q e o j → (¬ SameRow Q j o) →
      OPRowProduct Q e o S i y → am_mul Q e o j i t → (∀ p, S p → OPCleanBad Q e o F k v j p) →
      Within Q e o t z) ∧
    (∀ H, rc_count Q e o H →
      ∃ s U i j J F m W, am_mul Q e o t d s ∧ am_mul Q e o s t U ∧ am_mul Q e o l d i ∧
      am_mul Q e o i U j ∧ am_mul Q e o j d J ∧ rc_count Q e o F ∧ (¬ SameRow Q F o) ∧
      rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ am_mul Q e o F m W ∧ rc_count Q e o W ∧
      (¬ SameRow Q W o) ∧
      ∀ T, rc_count Q e o T → (¬ SameRow Q T o) →
      ∃ r, am_mul Q e o W T r ∧
      ∀ b, rc_count Q e o b →
      ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ L, rc_count Q e o L → Within Q e o Z L →
      ∃ a k u v, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧ am_mul Q e o J a k ∧
      am_mul Q e o F k u ∧ am_mul Q e o r L u ∧ am_mul Q e o r u v ∧
      ∃ j U z l' V, rc_count Q e o j ∧ am_mul Q e o d j u ∧ OPBatch Q e o d o j U ∧
        rc_count Q e o z ∧ (∀ p a, CountPrime Q e o p → CountDvd Q e o p U →
          am_mul Q e o p p a → CongruentCount Q e o a z p) ∧
        IntrinsicSum Q z d l' ∧ OPBatch Q e o l' o j V ∧
      ∃ A C R P', rc_count Q e o A ∧ IntrinsicSum Q A W C ∧ Within Q e o C u ∧
        OPRowProduct Q e o R H P' ∧
        (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
          OPClean Q e o q ∧ ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c) ∧
        (∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
          (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧
        ∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b R i) ∧
    (∀ H, rc_count Q e o H → Within Q e o d H →
      ∃ W, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ ∀ b, rc_count Q e o b →
        ∃ A C S v, rc_count Q e o A ∧ IntrinsicSum Q A W C ∧ OPRowProduct Q e o S H v ∧
          (∀ p, S p → CountPrime Q e o p ∧ ∃ q x a n, rc_count Q e o q ∧ OPClean Q e o q ∧
            rc_count Q e o x ∧ Smaller Q e o b x ∧ Smaller Q e o A x ∧ Within Q e o x C ∧
            CountDvd Q e o d x ∧ Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
            am_mul Q e o p q n ∧ OPClean Q e o n ∧ (CountPrime Q e o n ↔ SameRow Q q e)) ∧
          (∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
            (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧
          ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPTrioWindow Q e o d v S) ∧
          ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPTrioWindow Q e o d v S)) ∧
    (∀ b, rc_count Q e o b →
      ∃ x a n p q, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountEven Q e o x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ OPClean Q e o n ∧
        CountPrime Q e o p ∧ Smaller Q e o x p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
        OPClean Q e o q ∧ (CountPrime Q e o n ↔ SameRow Q q e)) ∧
    (∀ q h j R Y u D' H, CountPrime Q e o q → IntrinsicSum Q h e q → rpow_at Q e o q j R →
      am_mul Q e o q R Y → rpow_at Q e o d u D' → rpow_at Q e o h u H →
      ∃ a b t, rc_count Q e o a ∧ rc_count Q e o b ∧ am_mul Q e o D' R t ∧
        Within Q e o a t ∧ Within Q e o b t ∧
        ∃ s, IntrinsicSum Q H b s ∧ CongruentCount Q e o Y s a) ∧
    (∀ p k A L i B q j Y l W h g x X' G v b u n c d C T H H' t a r s, CountPrime Q e o p →
      rpow_at Q e o p k A → IntrinsicSum Q k e L → DivisorRead Q e o A i B →
      CountPrime Q e o q → rpow_at Q e o q j Y → DivisorRead Q e o Y l W → rc_count Q e o h →
      IntrinsicSum Q h e q → rc_count Q e o g → rpow_at Q e o p x X' → am_mul Q e o g X' W →
      am_mul Q e o g h G → rc_count Q e o v → am_mul Q e o v B b → CountDvd Q e o Y b →
      am_mul Q e o u x n → IntrinsicSum Q n c L → IntrinsicSum Q c d x → rpow_at Q e o p c C →
      rpow_at Q e o p d T → rpow_at Q e o G u H → am_mul Q e o H G H' → am_mul Q e o H' T t →
      am_mul Q e o v C a → am_mul Q e o v H r → am_mul Q e o v t s →
      (CongruentCount Q e o Y a r ∧ (∃ z, IntrinsicSum Q s v z ∧ CountDvd Q e o Y z)) ∨
      ((∃ z, IntrinsicSum Q a r z ∧ CountDvd Q e o Y z) ∧ CongruentCount Q e o Y s v)) ∧
    (∀ p k A L i B q j Y l W h g v x X' G b u n c r C T H H' P' J S, CountPrime Q e o p →
      rpow_at Q e o p k A → IntrinsicSum Q k e L → DivisorRead Q e o A i B →
      CountPrime Q e o q → rpow_at Q e o q j Y → (¬ SameRow Q j o) → DivisorRead Q e o Y l W →
      rc_count Q e o h → IntrinsicSum Q h e q → rc_count Q e o g → (¬ SameRow Q g o) →
      (¬ SameRow Q g e) → CountDvd Q e o g v → rpow_at Q e o p x X' → am_mul Q e o g X' W →
      am_mul Q e o g h G → rc_count Q e o v → (¬ SameRow Q v o) → (¬ CountDvd Q e o p v) →
      am_mul Q e o v B b → CountDvd Q e o Y b → (¬ SameRow Q u o) → am_mul Q e o u x n →
      IntrinsicSum Q n c L → IntrinsicSum Q c r x → (¬ SameRow Q r o) → rpow_at Q e o p c C →
      rpow_at Q e o p r T → rpow_at Q e o G u H → am_mul Q e o H G H' → rpow_at Q e o g u P' →
      rpow_at Q e o d u J → am_mul Q e o P' J S →
      (Within Q e o q v ∨ ∃ s, IntrinsicSum Q S S s ∧ Within Q e o q s) ∧
      (∃ i j, IntrinsicSum Q H e i ∧ am_mul Q e o v i j ∧ Within Q e o T j) ∧
      (∃ i j, IntrinsicSum Q H' e i ∧ am_mul Q e o v i j ∧ Within Q e o C j)) ∧
    (∀ v, rc_count Q e o v → (¬ SameRow Q v o) →
      ∃ D, rc_count Q e o D ∧ ∀ p k i L A U r y Z, CountPrime Q e o p →
        rpow_at Q e o p k A → rpow_at Q e o p i U → IntrinsicSum Q k e L →
        (∃ s, IntrinsicSum Q i i s ∧ Within Q e o k s) →
        am_mul Q e o v L r → am_mul Q e o r r y → IntrinsicSum Q y y Z →
        Within Q e o U Z → Within Q e o A D) ∧
    (∀ v T, rc_count Q e o v → (¬ SameRow Q v o) → rc_count Q e o T →
      ∃ Z, rc_count Q e o Z ∧
        ∀ p k L A i B m b x u c r n, CountPrime Q e o p →
        rpow_at Q e o p k A → IntrinsicSum Q k e L → DivisorRead Q e o A i B →
        (¬ CountDvd Q e o p v) → IntrinsicSum Q m m b → am_mul Q e o v B b →
        OPShareSource Q e o p m v x → rc_count Q e o u → (¬ SameRow Q u o) →
        (¬ SameRow Q r o) → rc_count Q e o r → rc_count Q e o c →
        am_mul Q e o u x n → IntrinsicSum Q n c L → IntrinsicSum Q c r x →
        Within Q e o u T → Within Q e o A Z) ∧
    (∀ v, rc_count Q e o v → (¬ SameRow Q v o) → ∃ Z, rc_count Q e o Z ∧ OPCapAt Q e o d v Z) ∧
    (∀ V, rc_count Q e o V →
      ∃ D', rc_count Q e o D' ∧ ∀ v, OPResidueBand Q e o V v → OPCapAt Q e o d v D') ∧
    (∀ K H n c s p j Q' S R, rc_count Q e o K → IntrinsicSum Q K K H →
      DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rpow_at Q e o p j Q' → (¬ SameRow Q j o) → CountDvd Q e o Q' n →
      am_mul Q e o Q' Q' S → am_mul Q e o K S R → Within Q e o n R →
      ∃ k a h b m i u v z y x, rpow_at Q e o p k a ∧ (¬ SameRow Q k o) ∧
        DivisorRead Q e o a h b ∧ am_mul Q e o a m n ∧ (¬ CountDvd Q e o p m) ∧
        DivisorRead Q e o m i u ∧ rc_count Q e o v ∧ (¬ SameRow Q v o) ∧
        (¬ CountDvd Q e o p v) ∧ am_mul Q e o v a u ∧ IntrinsicSum Q m m z ∧
        am_mul Q e o v b z ∧ Within Q e o v H ∧ am_mul Q e o a a y ∧
        am_mul Q e o H y x ∧ Within Q e o n x) ∧
    (∀ K, rc_count Q e o K →
      ∃ H D' U N, IntrinsicSum Q K K H ∧ rc_count Q e o D' ∧
        (∀ v, OPResidueBand Q e o H v → OPCapAt Q e o d v D') ∧
        am_mul Q e o D' D' U ∧ am_mul Q e o H U N ∧ rc_count Q e o N ∧
        ∀ n c s p j a y z, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
        IntrinsicSum Q n n s → Smaller Q e o N n → CountPrime Q e o p →
        rpow_at Q e o p j a → (¬ SameRow Q j o) → CountDvd Q e o a n →
        am_mul Q e o a a y → am_mul Q e o K y z → Smaller Q e o z n) ∧
    (∀ H, rc_count Q e o H →
      ∃ W C, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ rc_count Q e o C ∧
      ∀ b T, rc_count Q e o b → rc_count Q e o T → Smaller Q e o b T →
      ∃ R D' Z, am_mul Q e o W T R ∧ am_mul Q e o C R D' ∧
        rpow_at Q e o d D' Z ∧ OPLogFamily Q e o d b H W T R Z) ∧
    (∀ H, rc_count Q e o H →
      ∃ W C, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ rc_count Q e o C ∧
      ∀ b, rc_count Q e o b → ∃ T R D' Z, IntrinsicSum Q b e T ∧ am_mul Q e o W T R ∧
        rc_count Q e o R ∧ Smaller Q e o b R ∧ am_mul Q e o C R D' ∧
        rpow_at Q e o d D' Z ∧ OPLogFamily Q e o d b H W T R Z) ∧
    (∀ x b n q c, rc_count Q e o x → am_mul Q e o x x b → IntrinsicSum Q b e n →
      rc_count Q e o q → (¬ SameRow Q q o) → CountDvd Q e o q n → OPClean Q e o q →
      CountPrime Q e o c → CountDvd Q e o c q →
      ∃ z t, rc_count Q e o z ∧ Smaller Q e o z q ∧ rc_count Q e o t ∧
        (¬ SameRow Q t o) ∧ am_mul Q e o c t q ∧
        ∀ y i a, rc_count Q e o y → CongruentCount Q e o q y z →
          am_mul Q e o y y i → IntrinsicSum Q i e a →
          CountGCD Q e o a q c ∧ CountGCD Q e o y q t) ∧
    (∀ h v b (S : X → Prop), OPRowProduct Q e o S h v →
      (∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ OPClean Q e o q) →
      (∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i) →
      ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPSoloWindow Q e o d v S) ∧
      ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPSoloWindow Q e o d v S)) ∧
    (∀ b H W T R Z, OPLogFamily Q e o d b H W T R Z →
      ∃ A B S V, rc_count Q e o A ∧ IntrinsicSum Q A W B ∧ OPRowProduct Q e o S H V ∧
        (∀ p, S p → ∃ q, OPClean Q e o q ∧ OPLogMark Q e o d b R Z A B p q ∧
          ∃ U y, OPRowProduct Q e o U T y ∧ ∀ r, U r → OPLogMark Q e o d b R Z o Z r q) ∧
        (∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
          (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧
        ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPSoloWindow Q e o d V S) ∧
        ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPSoloWindow Q e o d V S)) ∧
    (∃ C, rc_count Q e o C ∧ ∀ b, rc_count Q e o b →
      ∃ R D' Z x a n p q y z, rc_count Q e o R ∧ Smaller Q e o b R ∧
        am_mul Q e o C R D' ∧ rpow_at Q e o d D' Z ∧ rc_count Q e o x ∧
        Smaller Q e o b x ∧ CountDvd Q e o d x ∧ Within Q e o x Z ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o p ∧
        rc_count Q e o q ∧ am_mul Q e o p q n ∧ am_mul Q e o R x y ∧
        Smaller Q e o y p ∧ am_mul Q e o R q z ∧ Within Q e o z x ∧
        OPClean Q e o q ∧ OPClean Q e o n ∧ (CountPrime Q e o n ↔ SameRow Q q e)) ∧
    (∃ C, rc_count Q e o C ∧ (¬ SameRow Q C o) ∧ ∀ b, rc_count Q e o b →
      ∃ x a n p q i j u v y z, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o p ∧ Smaller Q e o x p ∧
        rc_count Q e o q ∧ am_mul Q e o p q n ∧ OPClean Q e o q ∧ OPClean Q e o n ∧
        (CountPrime Q e o n ↔ SameRow Q q e) ∧
        am_mul Q e o C x i ∧ am_mul Q e o C p j ∧
        rpow_at Q e o x q u ∧ rpow_at Q e o x x v ∧ rpow_at Q e o d i y ∧
        rpow_at Q e o d j z ∧ Within Q e o u y ∧ Smaller Q e o v z) ∧
    ((∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
      (∀ b H, rc_count Q e o b → rc_count Q e o H → (¬ SameRow Q H o) →
        ∃ S v, OPRowProduct Q e o S H v ∧
          (∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ OPClean Q e o q) ∧
          (∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
            (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧ ¬ OPSoloWindow Q e o d v S)) ∧
    (∀ K H J p U v r k a h b j q z, rc_count Q e o K → IntrinsicSum Q K e H →
      am_mul Q e o K H J → am_mul Q e o K p U → Within Q e o v U → CountPrime Q e o r →
      (¬ CountDvd Q e o d r) → rpow_at Q e o r k a → DivisorRead Q e o a h b →
      CountPrime Q e o p → rc_count Q e o j → am_mul Q e o p j b → rc_count Q e o v →
      (¬ CountDvd Q e o d v) → CountDvd Q e o j v → IntrinsicSum Q p e q → am_mul Q e o q v z →
      CountDvd Q e o a z → Smaller Q e o j J ∧ (CountDvd Q e o r q → Within Q e o r H)) ∧
    (∀ K J p U v r k a h b j q z V, rc_count Q e o K → am_mul Q e o K d J →
      am_mul Q e o K p U → Within Q e o v U → CountPrime Q e o r → (¬ CountDvd Q e o d r) →
      rpow_at Q e o r k a → DivisorRead Q e o a h b → (¬ CountDvd Q e o d b) →
      CountPrime Q e o p → rc_count Q e o j → am_mul Q e o p j b → rc_count Q e o v →
      (¬ CountDvd Q e o d v) → CountDvd Q e o j v → IntrinsicSum Q p e q → am_mul Q e o q v z →
      CountDvd Q e o a z → am_mul Q e o d v V →
      Smaller Q e o b V ∧ Smaller Q e o j J ∧ (CountDvd Q e o r q → Within Q e o r K)) ∧
    (∀ K J p U v r k a h b j i q z, rc_count Q e o K → am_mul Q e o K d J →
      am_mul Q e o K p U → Within Q e o v U → CountPrime Q e o r → (¬ CountDvd Q e o d r) →
      rpow_at Q e o r k a → DivisorRead Q e o a h b → CountPrime Q e o p → rc_count Q e o j →
      am_mul Q e o p j b → rc_count Q e o v → (¬ CountDvd Q e o d v) → rc_count Q e o i →
      am_mul Q e o j i v → IntrinsicSum Q p e q → am_mul Q e o q v z → CountDvd Q e o a z →
      ∃ x Y T C, CountMultiplicity Q e o r i x ∧ rpow_at Q e o r x Y ∧
        rc_count Q e o T ∧ (¬ SameRow Q T o) ∧ am_mul Q e o Y T i ∧
        (¬ CountDvd Q e o r T) ∧ am_mul Q e o a T C ∧ Smaller Q e o T J ∧
        ((¬ CountDvd Q e o r q) → CountDvd Q e o C v) ∧
        (CountDvd Q e o r q → Smaller Q e o T K ∧ ∃ l n g, rc_count Q e o l ∧
          IntrinsicSum Q l e r ∧ am_mul Q e o l v n ∧ IntrinsicSum Q i g n ∧
          (¬ SameRow Q g o) ∧ CountDvd Q e o C g)) ∧
    (∀ n c s, DivisorRead Q e o n c s →
      ∃ i y, OPRowProduct Q e o (fun p => CountPrime Q e o p ∧ CountDvd Q e o p n) i y) ∧
    (∀ n c s k l, DivisorRead Q e o n c s → rc_count Q e o k → IntrinsicSum Q k e l →
      OPFew Q e o n k ∨ ∃ S y, OPRowProduct Q e o S l y ∧
        ∀ p, S p → CountPrime Q e o p ∧ CountDvd Q e o p n) ∧
    (∀ k B, rc_count Q e o k → rc_count Q e o B →
      ∃ L, rc_count Q e o L ∧ ∀ n c s r u,
        DivisorRead Q e o n c s → OPFew Q e o n k →
        am_mul Q e o B n r → am_mul Q e o B s u →
        (∃ i, IntrinsicSum Q r n i ∧ Within Q e o i u) →
        ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ Within Q e o p L) ∧
    (∀ n c s k t l r x, DivisorRead Q e o n c s → OPFew Q e o n k → rc_count Q e o t →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p n → Smaller Q e o t p) →
      IntrinsicSum Q t k l → am_mul Q e o t s r → am_mul Q e o l n x →
      Within Q e o r x ∧ ((¬ SameRow Q n e) → Smaller Q e o r x)) ∧
    (∀ n c s k B t r u, DivisorRead Q e o n c s → OPFew Q e o n k → rc_count Q e o B →
      am_mul Q e o B k t → am_mul Q e o B n r → am_mul Q e o B s u →
      (∃ i, IntrinsicSum Q r n i ∧ Within Q e o i u) →
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ Within Q e o p t ∧
        ∀ q, CountPrime Q e o q → CountDvd Q e o q n → Within Q e o p q) ∧
    (∀ n c s k, DivisorRead Q e o n c s → IntrinsicSum Q n n s → OPFew Q e o n k →
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ Within Q e o p k ∧
        ∀ q, CountPrime Q e o q → CountDvd Q e o q n → Within Q e o p q) ∧
    (∀ k B, rc_count Q e o k → rc_count Q e o B → ∃ L, OPIsolate Q e o d l k B L) ∧
    (∀ k B, rc_count Q e o k → rc_count Q e o B →
      ∃ L, OPIsolate Q e o d l k B L ∧
        ∀ n c s u v r z g y, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → OPFew Q e o n k →
          rc_count Q e o u → Within Q e o u B → CountDvd Q e o l u →
          rc_count Q e o v → (¬ SameRow Q v o) → am_mul Q e o u n r → am_mul Q e o v s z →
          (¬ CountDvd Q e o l z) → rc_count Q e o g → IntrinsicSum Q r g z →
          am_mul Q e o L g y → Within Q e o n y) ∧
    (∀ k, rc_count Q e o k →
      ∃ L, rc_count Q e o L ∧ (¬ SameRow Q L o) ∧
        ∀ n c s, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
          OPFew Q e o n k → Within Q e o n L) ∧
    (∀ k, rc_count Q e o k →
      ∃ L, rc_count Q e o L ∧ ∀ n c s j, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o L n →
        IntrinsicSum Q k e j → ∃ S y, OPRowProduct Q e o S j y ∧
          ∀ p, S p → CountPrime Q e o p ∧ CountDvd Q e o p n) ∧
    (∀ r k a v m c s t z h g, CountPrime Q e o r → rpow_at Q e o r k a → rc_count Q e o v →
      (¬ CountDvd Q e o r v) → DivisorRead Q e o m c s → am_mul Q e o a v s →
      rpow_at Q e o d t z → Within Q e o v z → rc_count Q e o h → IntrinsicSum Q h t g →
      (¬ OPFew Q e o m g) →
      ∃ C l U i, CountDvd Q e o C m ∧ DivisorRead Q e o C l U ∧ CountDvd Q e o U a ∧
        rpow_at Q e o r i U ∧ ¬ OPFew Q e o C h) ∧
    (∀ K J p U v s q z m r k a h b n c i, rc_count Q e o K → am_mul Q e o K d J →
      am_mul Q e o K p U → Within Q e o v U → CountPrime Q e o p → (¬ CountDvd Q e o d p) →
      rc_count Q e o v → (¬ CountDvd Q e o d v) → am_mul Q e o p v s → IntrinsicSum Q p e q →
      am_mul Q e o q v z → IntrinsicSum Q m m z → CountPrime Q e o r → (¬ CountDvd Q e o d r) →
      rpow_at Q e o r k a → DivisorRead Q e o a h b → CountDvd Q e o p b →
      DivisorRead Q e o n c i → am_mul Q e o a n m → am_mul Q e o b i s →
      ∃ j x Y T C D', rc_count Q e o j ∧ am_mul Q e o p j b ∧ am_mul Q e o j i v ∧
        am_mul Q e o d v D' ∧ Smaller Q e o b D' ∧ Smaller Q e o j J ∧
        CountMultiplicity Q e o r i x ∧ rpow_at Q e o r x Y ∧
        rc_count Q e o T ∧ (¬ SameRow Q T o) ∧ am_mul Q e o Y T i ∧
        (¬ CountDvd Q e o r T) ∧ am_mul Q e o a T C ∧ Smaller Q e o T J ∧
        ((¬ CountDvd Q e o r q) → CountDvd Q e o C v) ∧
        (CountDvd Q e o r q → Within Q e o r K ∧ Smaller Q e o T K ∧
          ∃ l f' g, rc_count Q e o l ∧ IntrinsicSum Q l e r ∧ am_mul Q e o l v f' ∧
            IntrinsicSum Q i g f' ∧ (¬ SameRow Q g o) ∧ CountDvd Q e o C g)) ∧
    (∀ K h, rc_count Q e o K → rc_count Q e o h →
      ∃ L W J H, rc_count Q e o L ∧ am_mul Q e o K d W ∧ am_mul Q e o W d J ∧
        IntrinsicSum Q h e H ∧ ∀ n c s p a y x, DivisorRead Q e o n c s →
          (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o L n →
          CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
          am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
          ∃ m q v b i z, rc_count Q e o m ∧ am_mul Q e o p m n ∧ (¬ CountDvd Q e o p m) ∧
            IntrinsicSum Q p e q ∧ DivisorRead Q e o m b i ∧ am_mul Q e o p v i ∧
            IntrinsicSum Q m m z ∧ am_mul Q e o q v z ∧ OPFocus Q e o d p m q v W J H) ∧
    (∀ K, rc_count Q e o K →
      ∃ L, rc_count Q e o L ∧ ∀ n c s p a y x, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o L n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
        ∃ r k A i b m g h, CountPrime Q e o r ∧ rpow_at Q e o r k A ∧
          am_mul Q e o A m n ∧ (¬ CountDvd Q e o r m) ∧ DivisorRead Q e o A i b ∧
          CountDvd Q e o p b ∧ IntrinsicSum Q g e r ∧ CountPrime Q e o h ∧
          (¬ CountDvd Q e o d h) ∧ CountDvd Q e o h g ∧ ∀ j, ¬ rpow_at Q e o d j g) ∧
    (∀ r k a h b p j J U L, CountPrime Q e o r → rpow_at Q e o r k a →
      DivisorRead Q e o a h b → CountPrime Q e o p → rc_count Q e o j → am_mul Q e o p j b →
      rc_count Q e o J → Smaller Q e o j J → am_mul Q e o J J U → Within Q e o U k →
      IntrinsicSum Q k e L → CountPrime Q e o L) ∧
    (∀ r k a h b j L, CountPrime Q e o r → rpow_at Q e o r k a → DivisorRead Q e o a h b →
      rc_count Q e o j → CountDvd Q e o j b → IntrinsicSum Q k e L → CountPrime Q e o L →
      Smaller Q e o j L → SameRow Q j e) ∧
    (∀ K h, rc_count Q e o K → rc_count Q e o h →
      ∃ N W J H, rc_count Q e o N ∧ am_mul Q e o K d W ∧ am_mul Q e o W d J ∧
        Smaller Q e o h H ∧ ∀ n c s p a y x, DivisorRead Q e o n c s →
          (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
          CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
          am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
          ∃ m q r k A f' b R j i L u g C c' U z, rc_count Q e o m ∧ am_mul Q e o p m n ∧
            (¬ CountDvd Q e o p m) ∧ IntrinsicSum Q p e q ∧ CountPrime Q e o r ∧
            CountDvd Q e o r m ∧ rpow_at Q e o r k A ∧ DivisorRead Q e o A f' b ∧
            SameRow Q b p ∧ Smaller Q e o h k ∧ IntrinsicSum Q k e L ∧ CountPrime Q e o L ∧
            am_mul Q e o A R m ∧ (¬ CountDvd Q e o r R) ∧ DivisorRead Q e o R j i ∧
            rc_count Q e o u ∧ (¬ SameRow Q u e) ∧ (¬ CountDvd Q e o d u) ∧
            Smaller Q e o u J ∧ am_mul Q e o A u i ∧ IntrinsicSum Q R R g ∧ am_mul Q e o q u g ∧
            CountDvd Q e o C R ∧ DivisorRead Q e o C c' U ∧ rpow_at Q e o r z U ∧
            OPFocusRows Q e o d r C H) ∧
    (∃ C, rc_count Q e o C ∧ (¬ SameRow Q C o) ∧
      ∀ b, rc_count Q e o b → ∃ B i Y U, IntrinsicSum Q b e B ∧ am_mul Q e o l B i ∧
        rpow_at Q e o d i Y ∧ am_mul Q e o Y Y U ∧ Smaller Q e o b Y ∧
      ∀ T, rc_count Q e o T → (¬ SameRow Q T o) →
      ∃ V W Z R q S z, am_mul Q e o U T V ∧ am_mul Q e o C V W ∧ rpow_at Q e o d W Z ∧
        rc_count Q e o R ∧ Within Q e o T R ∧ rc_count Q e o q ∧ (¬ SameRow Q q o) ∧
        OPClean Q e o q ∧
        (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y B → SameRow Q y e) ∧
        OPRowProduct Q e o S T z ∧ ∀ p, S p → OPLogMark Q e o d b R Z o Z p q) ∧
    (∃ C, rc_count Q e o C ∧ (¬ SameRow Q C o) ∧
      ∀ b, rc_count Q e o b → ∃ t l B i Y U V W Z R q S z, IntrinsicSum Q d e t ∧
        IntrinsicSum Q t e l ∧ IntrinsicSum Q b e B ∧ am_mul Q e o l B i ∧
        rpow_at Q e o d i Y ∧ am_mul Q e o Y Y U ∧ am_mul Q e o U Y V ∧
        am_mul Q e o C V W ∧ rpow_at Q e o d W Z ∧
        rc_count Q e o R ∧ Smaller Q e o b Y ∧ Within Q e o Y R ∧
        rc_count Q e o q ∧ (¬ SameRow Q q o) ∧ OPClean Q e o q ∧
        (SameRow Q q e ∨ Smaller Q e o B q) ∧
        (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y B → SameRow Q y e) ∧
        OPRowProduct Q e o S Y z ∧ ∀ p, S p → OPLogMark Q e o d b R Z o Z p q) ∧
    (∀ r k a n c s u x, CountPrime Q e o r → rpow_at Q e o r k a → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → (¬ CountDvd Q e o d s) → rc_count Q e o u → (¬ SameRow Q u e) →
      am_mul Q e o a u s → rc_count Q e o x → CongruentCount Q e o r x e → am_mul Q e o u x n →
      ∃ y b i f' j v, am_mul Q e o y b n ∧ DivisorRead Q e o y i f' ∧
        DivisorRead Q e o b j v ∧ am_mul Q e o f' v s ∧
        (¬ CountDvd Q e o r f') ∧ OPResiduePart Q e o r b ∧ CountDvd Q e o f' u ∧
        Smaller Q e o y u ∧ ∀ l t Z h, IntrinsicSum Q l e r → rpow_at Q e o d t Z →
          am_mul Q e o Z h l → rc_count Q e o h →
          ∃ A B C g, rpow_at Q e o y h A ∧ rpow_at Q e o u h B ∧ rpow_at Q e o b h C ∧
            CongruentCount Q e o r C e ∧ CongruentCount Q e o r A B ∧
            rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ IntrinsicSum Q A g B ∧
            CountDvd Q e o r g ∧ Smaller Q e o r B) ∧
    (∀ r k a n c s u x, CountPrime Q e o r → rpow_at Q e o r k a → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → (¬ CountDvd Q e o d s) → rc_count Q e o u → (¬ SameRow Q u e) →
      am_mul Q e o a u s → rc_count Q e o x → CongruentCount Q e o r x e → am_mul Q e o u x n →
      OPResidueBound Q e o d r u n) ∧
    (∀ r k a h b p n c s u q g, CountPrime Q e o r → (¬ CountDvd Q e o d r) →
      rpow_at Q e o r k a → DivisorRead Q e o a h b → CountPrime Q e o p →
      (¬ CountDvd Q e o d p) → SameRow Q b p → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → rc_count Q e o u → (¬ SameRow Q u e) → (¬ CountDvd Q e o d u) →
      am_mul Q e o a u s → IntrinsicSum Q p e q → IntrinsicSum Q n n g → am_mul Q e o q u g →
      OPResidueBound Q e o d r u n) ∧
    (∀ r q s t L v x y K N l T R W, CountPrime Q e o r → CountPrime Q e o q →
      rc_count Q e o s → Smaller Q e o e s → (¬ CountDvd Q e o r s) → am_mul Q e o r r t →
      Within Q e o s t → rpow_at Q e o r L v → CongruentCount Q e o q s v → (¬ SameRow Q x o) →
      rpow_at Q e o r x y → CongruentCount Q e o q y e → rc_count Q e o K → rc_count Q e o N →
      (¬ SameRow Q N o) → IntrinsicSum Q K K l → IntrinsicSum Q l N T → rpow_at Q e o r T R →
      Within Q e o R q → am_mul Q e o K N W → Within Q e o W x) ∧
    (∀ r q s t L v j a i b x l m K T V W, CountPrime Q e o r → CountPrime Q e o q →
      rc_count Q e o s → Smaller Q e o e s → (¬ CountDvd Q e o r s) → am_mul Q e o r r t →
      Within Q e o s t → rpow_at Q e o r L v → CongruentCount Q e o q s v →
      rpow_at Q e o q j a → DivisorRead Q e o a i b → rpow_at Q e o r x b →
      IntrinsicSum Q j e l → (¬ SameRow Q j o) → Within Q e o l m → rc_count Q e o m →
      (¬ SameRow Q m o) → IntrinsicSum Q m m K → IntrinsicSum Q K K T → IntrinsicSum Q T e V →
      am_mul Q e o V K W → Smaller Q e o x W) ∧
    (∀ r g k A h B Y z q j a i b x l m K T V W, CountPrime Q e o r → rc_count Q e o g →
      Smaller Q e o e g → IntrinsicSum Q d g r → rpow_at Q e o r k A →
      DivisorRead Q e o A h B → IntrinsicSum Q B e Y → IntrinsicSum Q z z Y →
      CountPrime Q e o q → CountDvd Q e o q z → rpow_at Q e o q j a → DivisorRead Q e o a i b →
      rpow_at Q e o r x b → IntrinsicSum Q j e l → (¬ SameRow Q j o) → Within Q e o l m →
      rc_count Q e o m → (¬ SameRow Q m o) → IntrinsicSum Q m m K → IntrinsicSum Q K K T →
      IntrinsicSum Q T e V → am_mul Q e o V K W → Smaller Q e o x W) ∧
    (∀ K h, rc_count Q e o K → rc_count Q e o h →
      ∃ N W J H E I, rc_count Q e o N ∧ am_mul Q e o K d W ∧ am_mul Q e o W d J ∧
        IntrinsicSum Q h e E ∧ IntrinsicSum Q J E I ∧ Smaller Q e o E H ∧
        ∀ n c s p a y x, DivisorRead Q e o n c s →
          (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
          CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
          am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
          ∃ m q r k A f' b R j i L u g C c' U z Z, rc_count Q e o m ∧ am_mul Q e o p m n ∧
            (¬ CountDvd Q e o p m) ∧ IntrinsicSum Q p e q ∧ CountPrime Q e o r ∧
            CountDvd Q e o r m ∧ rpow_at Q e o r k A ∧ DivisorRead Q e o A f' b ∧
            SameRow Q b p ∧ Smaller Q e o h k ∧ IntrinsicSum Q k e L ∧ CountPrime Q e o L ∧
            am_mul Q e o A R m ∧ (¬ CountDvd Q e o r R) ∧ DivisorRead Q e o R j i ∧
            rc_count Q e o u ∧ (¬ SameRow Q u e) ∧ (¬ CountDvd Q e o d u) ∧
            Smaller Q e o u J ∧ am_mul Q e o A u i ∧ IntrinsicSum Q R R g ∧ am_mul Q e o q u g ∧
            CountDvd Q e o C R ∧ DivisorRead Q e o C c' U ∧ rpow_at Q e o r z U ∧
            OPFocusRows Q e o d r C H ∧ rc_count Q e o Z ∧ am_mul Q e o u Z R ∧
            IntrinsicSum Q Z Z q ∧ OPResidueBound Q e o d r u R ∧ OPOrbitLarge Q e o d r C Z I E) ∧
    (∀ b u B x a n q c, rc_count Q e o b → am_mul Q e o b b u → IntrinsicSum Q u e B →
      rc_count Q e o x → CountDvd Q e o d x → am_mul Q e o x x a → IntrinsicSum Q a e n →
      rc_count Q e o q → CountDvd Q e o q n → CountPrime Q e o c → CountDvd Q e o c q →
      (∀ r, CountPrime Q e o r → CountDvd Q e o r q → Within Q e o c r) →
      (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y B → SameRow Q y e) →
      ∃ y i m t, rc_count Q e o y ∧ Smaller Q e o b y ∧ CountDvd Q e o d y ∧
        Smaller Q e o y c ∧ am_mul Q e o y y i ∧ IntrinsicSum Q i e m ∧ rc_count Q e o t ∧
        am_mul Q e o c t m ∧ Within Q e o t y ∧ CountCoprime Q e o t q ∧
        CountGCD Q e o m q c ∧ (CountPrime Q e o m ↔ SameRow Q t e) ∧
        ∀ z j s, rc_count Q e o z → CountDvd Q e o d z → Smaller Q e o z c →
          am_mul Q e o z z j → IntrinsicSum Q j e s → CountDvd Q e o c s → SameRow Q z y) ∧
    (∀ c q t m y p x n, CountPrime Q e o c → rc_count Q e o q → (¬ SameRow Q q o) →
      CountDvd Q e o c q → rc_count Q e o t → am_mul Q e o c t m → Within Q e o t y →
      Smaller Q e o y c → CountCoprime Q e o t q → CountPrime Q e o p → Smaller Q e o x p →
      am_mul Q e o p q n → Within Q e o q x → CountGCD Q e o m n c) ∧
    (∀ b T, rc_count Q e o b → rc_count Q e o T → (¬ SameRow Q T o) →
      ∃ u B R Z q S z, am_mul Q e o b b u ∧ IntrinsicSum Q u e B ∧
        rc_count Q e o R ∧ Within Q e o T R ∧ rc_count Q e o q ∧ (¬ SameRow Q q o) ∧
        OPClean Q e o q ∧
        (∀ a, rc_count Q e o a → CountDvd Q e o a q → Within Q e o a B → SameRow Q a e) ∧
        OPRowProduct Q e o S T z ∧ (∀ p, S p → OPLogMark Q e o d b R Z o Z p q) ∧
        (SameRow Q q e ∨ ∃ c y i m t, CountPrime Q e o c ∧ CountDvd Q e o c q ∧
          (∀ r, CountPrime Q e o r → CountDvd Q e o r q → Within Q e o c r) ∧
          rc_count Q e o y ∧ Smaller Q e o b y ∧ CountDvd Q e o d y ∧
          Smaller Q e o y c ∧ am_mul Q e o y y i ∧ IntrinsicSum Q i e m ∧ rc_count Q e o t ∧
          am_mul Q e o c t m ∧ Within Q e o t y ∧ CountCoprime Q e o t q ∧
          CountGCD Q e o m q c ∧ (CountPrime Q e o m ↔ SameRow Q t e) ∧
          (∀ v j s, rc_count Q e o v → CountDvd Q e o d v → Smaller Q e o v c →
            am_mul Q e o v v j → IntrinsicSum Q j e s → CountDvd Q e o c s → SameRow Q v y) ∧
          ∀ p, S p → ∃ x a n j k h, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
            Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ am_mul Q e o p q n ∧
            am_mul Q e o R x j ∧ Smaller Q e o j p ∧ am_mul Q e o R q k ∧ Within Q e o k x ∧
            am_mul Q e o R y h ∧ Smaller Q e o h x ∧ Within Q e o x Z ∧ OPClean Q e o n ∧
            CountGCD Q e o m n c)) ∧
    (∀ g F b k u m B t v, rc_count Q e o g → am_mul Q e o d g F → rc_count Q e o b →
      rc_count Q e o k → OPBatch Q e o F b k u → IntrinsicSum Q k k m → OPFact Q e o m B →
      rpow_at Q e o g k t → am_mul Q e o t B v → Within Q e o v u) ∧
    (∀ F a p Y V m u v B y, rc_count Q e o F → rc_count Q e o a → (¬ SameRow Q a o) →
      CountPrime Q e o p → (¬ CountDvd Q e o p F) → rc_count Q e o Y → am_mul Q e o Y Y V →
      OPBatch Q e o F a m u → IntrinsicSum Q m m v → OPFact Q e o v B → am_mul Q e o B V y →
      (∀ j d z g n, rc_count Q e o j → Within Q e o j m → am_mul Q e o F j d →
      IntrinsicSum Q a d z → am_mul Q e o z z g → IntrinsicSum Q g e n →
      OPPrimePart Q e o p n Y) → OPPrimePart Q e o p u y) ∧
    (∀ a s b g F B r, rc_count Q e o a → (¬ SameRow Q a o) → am_mul Q e o a a s →
      IntrinsicSum Q s e b → rc_count Q e o g → (¬ SameRow Q g o) → am_mul Q e o d g F →
      am_mul Q e o b b B → (CountDvd Q e o B g ∨ CountCoprime Q e o b F) → rc_count Q e o r →
      (¬ SameRow Q r o) → CountDvd Q e o d r →
      ∃ U m Z, IntrinsicSum Q a F U ∧ am_mul Q e o r U m ∧
        rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
        ∀ k, rc_count Q e o k → Within Q e o Z k →
          ∃ n j h x u z p, am_mul Q e o m k n ∧ OPResidueBand Q e o k j ∧
            am_mul Q e o F j h ∧ IntrinsicSum Q a h x ∧ am_mul Q e o x x u ∧
            IntrinsicSum Q u e z ∧ CountPrime Q e o p ∧ CountDvd Q e o p z ∧ Smaller Q e o n p) ∧
    (∀ a s b g F B r, rc_count Q e o a → (¬ SameRow Q a o) → am_mul Q e o a a s →
      IntrinsicSum Q s e b → rc_count Q e o g → (¬ SameRow Q g o) → am_mul Q e o d g F →
      am_mul Q e o b b B → (CountDvd Q e o B g ∨ CountCoprime Q e o b F) → rc_count Q e o r →
      (¬ SameRow Q r o) → CountDvd Q e o d r →
      ∃ h x u n p q y z, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
        CountDvd Q e o F h ∧ IntrinsicSum Q a h x ∧ rc_count Q e o x ∧
        am_mul Q e o x x u ∧ IntrinsicSum Q u e n ∧ CountPrime Q e o p ∧
        Smaller Q e o x p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
        am_mul Q e o r x y ∧ Smaller Q e o y p ∧ am_mul Q e o r q z ∧
        Within Q e o z x ∧ (CountPrime Q e o n ↔ SameRow Q q e)) ∧
    (∀ a s b m r, rc_count Q e o a → (¬ SameRow Q a o) → CountDvd Q e o d a →
      am_mul Q e o a a s → IntrinsicSum Q s e b → rc_count Q e o m → rc_count Q e o r →
      (¬ SameRow Q r o) → CountDvd Q e o d r →
      ∃ h x u n p q y z, rc_count Q e o h ∧ CountDvd Q e o b h ∧ IntrinsicSum Q a h x ∧
        rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o a x ∧ Smaller Q e o m x ∧
        am_mul Q e o x x u ∧ IntrinsicSum Q u e n ∧ CountPrime Q e o p ∧
        Smaller Q e o x p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
        am_mul Q e o r x y ∧ Smaller Q e o y p ∧ am_mul Q e o r q z ∧
        Within Q e o z x ∧ CountDvd Q e o b q ∧
        ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m →
          CountDvd Q e o i h ∧ (CountDvd Q e o i b ↔ CountDvd Q e o i q) ∧
            (CountDvd Q e o i b ↔ CountDvd Q e o i n)) ∧
    (∀ y x, OPShiftEdge Q e o d y x →
      OPShiftNode Q e o d y ∧
      ∀ c r a b, am_mul Q e o y y c → IntrinsicSum Q c e r →
        am_mul Q e o x x a → IntrinsicSum Q a e b →
        (CountDvd Q e o r b ↔ CountPrime Q e o r)) ∧
    (∀ y c r p m R, rc_count Q e o y → CountDvd Q e o d y → am_mul Q e o y y c →
      IntrinsicSum Q c e r → CountPrime Q e o p → Smaller Q e o y p → CountDvd Q e o p r →
      rc_count Q e o m → rc_count Q e o R → (¬ SameRow Q R o) → CountDvd Q e o d R →
      ∃ x a b l q v z, OPShiftEdge Q e o d y x ∧ Smaller Q e o m x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
        CountPrime Q e o l ∧ Smaller Q e o x l ∧ rc_count Q e o q ∧ am_mul Q e o l q b ∧
        am_mul Q e o R x v ∧ Smaller Q e o v l ∧ am_mul Q e o R q z ∧ Within Q e o z x ∧
        CountDvd Q e o p q ∧ CountGCD Q e o b r p ∧
        (∀ i, CountPrime Q e o i → Within Q e o i m → CountDvd Q e o i q → SameRow Q i p) ∧
        ∀ i, CountPrime Q e o i → CountDvd Q e o i q → Within Q e o p i) ∧
    (∀ y x j z, OPShiftEdge Q e o d y x → OPShiftEdge Q e o d j z → SameRow Q x z → SameRow Q y j) ∧
    (∀ y c r, OPShiftNode Q e o d y → am_mul Q e o y y c → IntrinsicSum Q c e r →
      ((¬ ∃ t, OPShiftEdge Q e o d t y) ↔ CountPrime Q e o r)) ∧
    (∀ y m k, OPShiftNode Q e o d y → rc_count Q e o m → rc_count Q e o k →
      ∃ x, OPShiftPath Q e o d m y x k ∧ OPShiftNode Q e o d x ∧
        (SameRow Q k o ∨ Smaller Q e o m x)) ∧
    (∀ y c r a g b m x k n z l, am_mul Q e o y y c → IntrinsicSum Q c e r →
      CountPrime Q e o r → am_mul Q e o a a g → IntrinsicSum Q g e b → CountPrime Q e o b →
      OPShiftPath Q e o d m y x k → OPShiftPath Q e o d n a z l → SameRow Q x z →
      SameRow Q y a ∧ SameRow Q k l) ∧
    (∀ x, OPShiftNode Q e o d x →
      ∃ y c r k, OPShiftNode Q e o d y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧
        CountPrime Q e o r ∧ rc_count Q e o k ∧ OPShiftPath Q e o d o y x k) ∧
    ((∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
      (∀ b, rc_count Q e o b → ∃ x, OPShiftNode Q e o d x ∧
        ∀ y k, rc_count Q e o y → Within Q e o y b → rc_count Q e o k →
          ¬ OPShiftPath Q e o d o y x k)) ∧
    (∀ r g k A i P' n z q j Y l b x L h u v c C H T, CountPrime Q e o r → rc_count Q e o g →
      IntrinsicSum Q d g r → rpow_at Q e o r k A → DivisorRead Q e o A i P' →
      IntrinsicSum Q P' e n → IntrinsicSum Q z z n → CountPrime Q e o q → rpow_at Q e o q j Y →
      DivisorRead Q e o Y l b → rpow_at Q e o r x b → CountDvd Q e o Y z →
      IntrinsicSum Q k e L → rc_count Q e o h → IntrinsicSum Q h e q → am_mul Q e o u x v →
      IntrinsicSum Q v c L → rpow_at Q e o r c C → rpow_at Q e o h u H → am_mul Q e o g H T →
      CongruentCount Q e o Y C T ∨ ∃ s, IntrinsicSum Q C T s ∧ CountDvd Q e o Y s) ∧
    (∀ r q g j Y l b x c C h u H U' T s, CountPrime Q e o r → CountPrime Q e o q →
      rc_count Q e o g → Smaller Q e o e g → IntrinsicSum Q d g r → rpow_at Q e o q j Y →
      DivisorRead Q e o Y l b → rpow_at Q e o r x b → Smaller Q e o c x → rpow_at Q e o r c C →
      Within Q e o d x → rc_count Q e o h → IntrinsicSum Q h e q → rpow_at Q e o h u H →
      IntrinsicSum Q u u U' → am_mul Q e o g H T → IntrinsicSum Q C T s → Within Q e o Y s →
      Within Q e o j U') ∧
    (∀ r q k A i p n z j Y l b, CountPrime Q e o r → CountPrime Q e o q → rpow_at Q e o r k A →
      DivisorRead Q e o A i p → IntrinsicSum Q p e n → IntrinsicSum Q z z n →
      rpow_at Q e o q j Y → DivisorRead Q e o Y l b → SameRow Q b r → CountDvd Q e o Y z →
      Within Q e o j k) ∧
    (∀ r q g k A i P' n z j Y l b x L, CountPrime Q e o r → CountPrime Q e o q →
      rc_count Q e o g → Smaller Q e o e g → IntrinsicSum Q d g r → rpow_at Q e o r k A →
      DivisorRead Q e o A i P' → IntrinsicSum Q P' e n → IntrinsicSum Q z z n →
      rpow_at Q e o q j Y → DivisorRead Q e o Y l b → rpow_at Q e o r x b → (¬ SameRow Q j o) →
      CountDvd Q e o Y z → IntrinsicSum Q k e L →
      SameRow Q x e ∧ Within Q e o j k ∨ (¬ SameRow Q x e) ∧
        ∃ u v U', rc_count Q e o u ∧ am_mul Q e o u x v ∧ IntrinsicSum Q u u U' ∧
          Within Q e o j U' ∧ Within Q e o v L) ∧
    (∀ m, rc_count Q e o m → (¬ SameRow Q m o) →
      ∃ D' F B, IntrinsicSum Q m m D' ∧ IntrinsicSum Q D' D' F ∧
        rc_count Q e o B ∧ Within Q e o F B ∧
        ∀ r g k A i p n z q j Y l b x y, CountPrime Q e o r → rc_count Q e o g →
          Smaller Q e o e g → IntrinsicSum Q d g r → Smaller Q e o B k →
          rpow_at Q e o r k A → DivisorRead Q e o A i p → IntrinsicSum Q p e n →
          IntrinsicSum Q z z n → CountPrime Q e o q → rpow_at Q e o q j Y →
          (¬ SameRow Q j o) → CountDvd Q e o Y z → DivisorRead Q e o Y l b →
          rpow_at Q e o r x b → am_mul Q e o m x y → Within Q e o y k) ∧
    (∀ K h, rc_count Q e o K → rc_count Q e o h → (¬ SameRow Q h o) →
      ∃ D' F B N W J H E I, IntrinsicSum Q h h D' ∧ IntrinsicSum Q D' D' F ∧
        rc_count Q e o B ∧ Within Q e o F B ∧ rc_count Q e o N ∧ am_mul Q e o K d W ∧ am_mul Q e o W d J ∧
        IntrinsicSum Q B e E ∧ IntrinsicSum Q J E I ∧ Smaller Q e o E H ∧
        ∀ n c s p a y x, DivisorRead Q e o n c s →
          (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
          CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
          am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
          ∃ m q r k A f' b R j i L u g C c' U z Z, rc_count Q e o m ∧ am_mul Q e o p m n ∧
            (¬ CountDvd Q e o p m) ∧ IntrinsicSum Q p e q ∧ CountPrime Q e o r ∧
            CountDvd Q e o r m ∧ rpow_at Q e o r k A ∧ DivisorRead Q e o A f' b ∧
            SameRow Q b p ∧ Smaller Q e o B k ∧ IntrinsicSum Q k e L ∧ CountPrime Q e o L ∧
            am_mul Q e o A R m ∧ (¬ CountDvd Q e o r R) ∧ DivisorRead Q e o R j i ∧
            rc_count Q e o u ∧ (¬ SameRow Q u e) ∧ (¬ CountDvd Q e o d u) ∧
            Smaller Q e o u J ∧ am_mul Q e o A u i ∧ IntrinsicSum Q R R g ∧ am_mul Q e o q u g ∧
            CountDvd Q e o C R ∧ DivisorRead Q e o C c' U ∧ rpow_at Q e o r z U ∧
            OPFocusRows Q e o d r C H ∧ rc_count Q e o Z ∧ am_mul Q e o u Z R ∧
            IntrinsicSum Q Z Z q ∧ OPResidueBound Q e o d r u R ∧
            (∀ Q' j' Y i' b' x' y', CountPrime Q e o Q' → rpow_at Q e o Q' j' Y →
              (¬ SameRow Q j' o) → CountDvd Q e o Y Z → DivisorRead Q e o Y i' b' →
              rpow_at Q e o r x' b' → am_mul Q e o h x' y' → Within Q e o y' k) ∧
            ∃ a' Q' j' Y i' b' x' L' y', rc_count Q e o a' ∧ IntrinsicSum Q a' e r ∧
              CountPrime Q e o Q' ∧ Within Q e o I Q' ∧ CountDvd Q e o Q' C ∧
              CountMultiplicity Q e o Q' C j' ∧ rpow_at Q e o Q' j' Y ∧ CountDvd Q e o Y Z ∧
              DivisorRead Q e o Y i' b' ∧ rpow_at Q e o r x' b' ∧
              IntrinsicSum Q j' e L' ∧ CountPrime Q e o L' ∧ (¬ CountDvd Q e o d L') ∧
              CountDvd Q e o L' a' ∧ Smaller Q e o E L' ∧ Smaller Q e o L' L ∧
              am_mul Q e o h x' y' ∧ Within Q e o y' k) ∧
    (∀ r G k A i P' n z q j Y l b x B g m L h a u v c C H T, CountPrime Q e o r →
      rc_count Q e o G → IntrinsicSum Q d G r → rpow_at Q e o r k A →
      DivisorRead Q e o A i P' → IntrinsicSum Q P' e n → IntrinsicSum Q z z n →
      CountPrime Q e o q → rpow_at Q e o q j Y → DivisorRead Q e o Y l b →
      rpow_at Q e o r x B → rc_count Q e o g → am_mul Q e o g B b → rc_count Q e o m →
      (¬ SameRow Q m o) → CountDvd Q e o m Y → CountDvd Q e o m z → IntrinsicSum Q k e L →
      rc_count Q e o h → IntrinsicSum Q h e q → am_mul Q e o g h a → am_mul Q e o u x v →
      IntrinsicSum Q v c L → rpow_at Q e o r c C → rpow_at Q e o a u H → am_mul Q e o G H T →
      CongruentCount Q e o m C T ∨ ∃ s, IntrinsicSum Q C T s ∧ CountDvd Q e o m s) ∧
    (∀ q h j R Y B u J H T S c i z, CountPrime Q e o q → rc_count Q e o h →
      IntrinsicSum Q h e q → rpow_at Q e o q j R → am_mul Q e o q R Y → rc_count Q e o B →
      rpow_at Q e o d u J → rpow_at Q e o h u H → am_mul Q e o B H T → am_mul Q e o B J S →
      rc_count Q e o c → IntrinsicSum Q c c i → Within Q e o i Y → (¬ CountDvd Q e o B c) →
      (CongruentCount Q e o Y c T ∨ ∃ z, IntrinsicSum Q c T z ∧ CountDvd Q e o Y z) →
      IntrinsicSum Q S S z → Within Q e o q z) ∧
    (∀ r a q j Y l W g x X' c C h G u H T z D' P' S, CountPrime Q e o r → rc_count Q e o a →
      Smaller Q e o e a → IntrinsicSum Q d a r → CountPrime Q e o q → rpow_at Q e o q j Y →
      (¬ SameRow Q j o) → DivisorRead Q e o Y l W → rc_count Q e o g → rpow_at Q e o r x X' →
      am_mul Q e o g X' W → Smaller Q e o c x → rpow_at Q e o r c C → rc_count Q e o h →
      IntrinsicSum Q h e q → am_mul Q e o g h G → rpow_at Q e o G u H → am_mul Q e o a H T →
      (CongruentCount Q e o Y C T ∨ ∃ z, IntrinsicSum Q C T z ∧ CountDvd Q e o Y z) →
      am_mul Q e o d g D' → rpow_at Q e o D' u P' → am_mul Q e o a P' S →
      IntrinsicSum Q S S z → Within Q e o q z) ∧
    (∀ r q G j Y i b g x R c C H T u L V m n A B, CountPrime Q e o r → CountPrime Q e o q →
      rc_count Q e o G → Smaller Q e o e G → IntrinsicSum Q d G r → rpow_at Q e o q j Y →
      DivisorRead Q e o Y i b → rc_count Q e o g → (¬ SameRow Q g o) → rpow_at Q e o r x R →
      am_mul Q e o g R b → Smaller Q e o c x → rpow_at Q e o r c C → rc_count Q e o H →
      am_mul Q e o G H T → rc_count Q e o u → IntrinsicSum Q u u L → IntrinsicSum Q L L V →
      Within Q e o V r → rc_count Q e o m → am_mul Q e o u m n → Within Q e o Y n →
      (CongruentCount Q e o m C T ∨ ∃ z, IntrinsicSum Q C T z ∧ CountDvd Q e o m z) →
      am_mul Q e o L r A → am_mul Q e o A H B → Within Q e o Y B) ∧
    (∀ u Y Z z, rc_count Q e o u → (¬ SameRow Q u o) → rc_count Q e o Y → (¬ SameRow Q Y o) →
      rc_count Q e o Z → am_mul Q e o u Z z → CountDvd Q e o Y z →
      ∃ m n, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ CountDvd Q e o m Y ∧
        CountDvd Q e o m Z ∧ am_mul Q e o u m n ∧ Within Q e o Y n) ∧
    (∀ r G k A i P' n z u Z U V q j Y l b x B g L v y c m D' I E J T, CountPrime Q e o r →
      rc_count Q e o G → Smaller Q e o e G → IntrinsicSum Q d G r → rpow_at Q e o r k A →
      DivisorRead Q e o A i P' → IntrinsicSum Q P' e n → IntrinsicSum Q z z n →
      rc_count Q e o u → (¬ SameRow Q u o) → rc_count Q e o z → am_mul Q e o u z Z →
      IntrinsicSum Q u u U → IntrinsicSum Q U U V → Within Q e o V r → CountPrime Q e o q →
      rpow_at Q e o q j Y → (¬ SameRow Q j o) → CountDvd Q e o Y Z → DivisorRead Q e o Y l b →
      rpow_at Q e o r x B → rc_count Q e o g → (¬ SameRow Q g o) → Within Q e o g u →
      am_mul Q e o g B b → IntrinsicSum Q k e L → rc_count Q e o v → am_mul Q e o v x y →
      IntrinsicSum Q y c L → rc_count Q e o c → Smaller Q e o c x → rc_count Q e o m →
      IntrinsicSum Q m e D' → IntrinsicSum Q D' e I → IntrinsicSum Q I e E →
      am_mul Q e o E m J → IntrinsicSum Q t J T → Within Q e o v m → Smaller Q e o x T) ∧
    (∀ r G k A i P' n z u Z U V q j Y l b x B g m D' I E J T F y, CountPrime Q e o r →
      rc_count Q e o G → Smaller Q e o e G → IntrinsicSum Q d G r → rpow_at Q e o r k A →
      DivisorRead Q e o A i P' → IntrinsicSum Q P' e n → IntrinsicSum Q z z n →
      rc_count Q e o u → (¬ SameRow Q u o) → rc_count Q e o z → am_mul Q e o u z Z →
      IntrinsicSum Q u u U → IntrinsicSum Q U U V → Within Q e o V r → CountPrime Q e o q →
      rpow_at Q e o q j Y → (¬ SameRow Q j o) → CountDvd Q e o Y Z → DivisorRead Q e o Y l b →
      rpow_at Q e o r x B → rc_count Q e o g → (¬ SameRow Q g o) → Within Q e o g u →
      am_mul Q e o g B b → rc_count Q e o m → IntrinsicSum Q m e D' → IntrinsicSum Q D' e I →
      IntrinsicSum Q I e E → am_mul Q e o E m J → IntrinsicSum Q t J T → am_mul Q e o m T F →
      Within Q e o F k → am_mul Q e o m x y → Within Q e o y k) ∧
    (∀ r k A x B g b h m y W, CountPrime Q e o r → rpow_at Q e o r k A → rpow_at Q e o r x B →
      rc_count Q e o g → Within Q e o g r → am_mul Q e o g B b → rc_count Q e o h →
      IntrinsicSum Q h h m → Smaller Q e o m k → am_mul Q e o m x y → Within Q e o y k →
      rpow_at Q e o b h W → Smaller Q e o W A) ∧
    (∀ r G k A i P' n z u Z U V c s h m D' I E J T F q, CountPrime Q e o r → rc_count Q e o G →
      Smaller Q e o e G → IntrinsicSum Q d G r → rpow_at Q e o r k A →
      DivisorRead Q e o A i P' → IntrinsicSum Q P' e n → IntrinsicSum Q z z n →
      rc_count Q e o u → (¬ SameRow Q u o) → rc_count Q e o z → am_mul Q e o u z Z →
      IntrinsicSum Q u u U → IntrinsicSum Q U U V → Within Q e o V r →
      DivisorRead Q e o Z c s → am_mul Q e o A u s → rc_count Q e o h → IntrinsicSum Q h h m →
      Smaller Q e o m k → rc_count Q e o m → IntrinsicSum Q m e D' → IntrinsicSum Q D' e I →
      IntrinsicSum Q I e E → am_mul Q e o E m J → IntrinsicSum Q t J T → am_mul Q e o m T F →
      Within Q e o F k → CountPrime Q e o q → CountDvd Q e o q Z →
      ∃ j Y l b x B g y W, CountMultiplicity Q e o q Z j ∧ rpow_at Q e o q j Y ∧
        DivisorRead Q e o Y l b ∧ CountMultiplicity Q e o r b x ∧
        rpow_at Q e o r x B ∧ rc_count Q e o g ∧ (¬ CountDvd Q e o r g) ∧
        am_mul Q e o g B b ∧ CountDvd Q e o g u ∧ am_mul Q e o m x y ∧
        Within Q e o y k ∧ rpow_at Q e o b h W ∧ Smaller Q e o W A ∧
        ∀ j' Y' l' b' W', rpow_at Q e o q j' Y' → CountDvd Q e o Y' Z →
          DivisorRead Q e o Y' l' b' → rpow_at Q e o b' h W' → Smaller Q e o W' A) ∧
    (∀ K h, rc_count Q e o K → rc_count Q e o h →
      ∃ N M', rc_count Q e o N ∧ IntrinsicSum Q h h M' ∧
        ∀ n c s p a y x, DivisorRead Q e o n c s →
          (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
          CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
          am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
          ∃ m q r k A f' b R j i L u g Z W J, rc_count Q e o m ∧ am_mul Q e o p m n ∧
            (¬ CountDvd Q e o p m) ∧ IntrinsicSum Q p e q ∧ CountPrime Q e o r ∧
            CountDvd Q e o r m ∧ rpow_at Q e o r k A ∧ DivisorRead Q e o A f' b ∧
            SameRow Q b p ∧ Smaller Q e o M' k ∧ IntrinsicSum Q k e L ∧ CountPrime Q e o L ∧
            am_mul Q e o A R m ∧ (¬ CountDvd Q e o r R) ∧ DivisorRead Q e o R j i ∧
            rc_count Q e o u ∧ (¬ SameRow Q u e) ∧ (¬ CountDvd Q e o d u) ∧
            am_mul Q e o K d W ∧ am_mul Q e o W d J ∧ Smaller Q e o u J ∧
            am_mul Q e o A u i ∧ IntrinsicSum Q R R g ∧ am_mul Q e o q u g ∧
            rc_count Q e o Z ∧ am_mul Q e o u Z R ∧ IntrinsicSum Q Z Z q ∧
            Within Q e o h r ∧ OPMixedRows Q e o r k A u R h M') ∧
    (∀ K h, rc_count Q e o K → rc_count Q e o h →
      ∃ N M', rc_count Q e o N ∧ IntrinsicSum Q h h M' ∧
        ∀ n c s p a y x, DivisorRead Q e o n c s →
          (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
          CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
          am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
          ∃ r k A i b, CountPrime Q e o r ∧ (¬ SameRow Q p r) ∧
            CountDvd Q e o A n ∧ rpow_at Q e o r k A ∧ Smaller Q e o M' k ∧
            DivisorRead Q e o A i b ∧ SameRow Q b p ∧ Smaller Q e o A p ∧
            ∀ q, CountPrime Q e o q → CountDvd Q e o q n → (¬ SameRow Q p q) →
              (∀ z, rpow_at Q e o q h z → Smaller Q e o z A) ∧
              ((¬ SameRow Q r q) → ∀ j Y W, rpow_at Q e o q j Y → CountDvd Q e o Y n →
                rpow_at Q e o Y h W → Smaller Q e o W A)) ∧
    (∀ y c r g b s, rc_count Q e o y → CountDvd Q e o d y → am_mul Q e o y y c →
      IntrinsicSum Q c e r → rc_count Q e o g → (¬ SameRow Q g o) → rc_count Q e o b →
      am_mul Q e o g b r → am_mul Q e o g g s →
      ∃ z a n, rc_count Q e o z ∧ CongruentCount Q e o g z y ∧
        am_mul Q e o z z a ∧ IntrinsicSum Q a e n ∧ CongruentCount Q e o s n g) ∧
    (∀ g s z i b m, rc_count Q e o g → (¬ SameRow Q g o) → (¬ CountDvd Q e o d g) →
      am_mul Q e o g g s → rc_count Q e o z → am_mul Q e o z z i → IntrinsicSum Q i e b →
      CongruentCount Q e o s b g → rc_count Q e o m →
      ∃ a u n t, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧ Smaller Q e o m a ∧
        CountDvd Q e o d a ∧ CongruentCount Q e o s a z ∧
        am_mul Q e o a a u ∧ IntrinsicSum Q u e n ∧ rc_count Q e o t ∧
        (¬ SameRow Q t o) ∧ am_mul Q e o g t n ∧ CountCoprime Q e o t g ∧
        ∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p t) ∧
    (∀ g t q m i, rc_count Q e o g → (¬ SameRow Q g o) → rc_count Q e o t → (¬ SameRow Q t o) →
      am_mul Q e o g t q → rc_count Q e o m →
      (∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p t) → rc_count Q e o i →
      Within Q e o i m → (CountDvd Q e o i q ↔ CountDvd Q e o i g)) ∧
    (∀ g t q m i c, rc_count Q e o g → (¬ SameRow Q g o) → rc_count Q e o t →
      (¬ SameRow Q t o) → am_mul Q e o g t q → rc_count Q e o m →
      (∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p t) → rc_count Q e o i →
      (¬ SameRow Q i o) → Within Q e o i m → rc_count Q e o c → CountGCD Q e o i g c →
      CountGCD Q e o i q c) ∧
    (∀ y c r g m R, rc_count Q e o y → CountDvd Q e o d y → am_mul Q e o y y c →
      IntrinsicSum Q c e r → rc_count Q e o g → CountDvd Q e o g r → rc_count Q e o m →
      rc_count Q e o R → (¬ SameRow Q R o) → CountDvd Q e o d R →
      ∃ x u n p q v z l, rc_count Q e o x ∧ CountDvd Q e o d x ∧
        Smaller Q e o m x ∧ Smaller Q e o y x ∧ CongruentCount Q e o g x y ∧
        am_mul Q e o x x u ∧ IntrinsicSum Q u e n ∧ CountPrime Q e o p ∧
        Smaller Q e o x p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
        am_mul Q e o R x v ∧ Smaller Q e o v p ∧ am_mul Q e o R q z ∧ Within Q e o z x ∧
        rc_count Q e o l ∧ am_mul Q e o g l q ∧ Smaller Q e o m l ∧
        (¬ CountPrime Q e o n) ∧ CountGCD Q e o r q g ∧ CountGCD Q e o r n g ∧
        (∀ i, CountPrime Q e o i → Within Q e o i m → ¬ CountDvd Q e o i l) ∧
        ∀ i, rc_count Q e o i → Within Q e o i m →
          (CountDvd Q e o i q ↔ CountDvd Q e o i g) ∧
          (CountDvd Q e o i n ↔ CountDvd Q e o i g) ∧
          ∀ a, (¬ SameRow Q i o) → CountGCD Q e o i g a →
            CountGCD Q e o i q a ∧ CountGCD Q e o i n a) ∧
    (∀ y c r g h m R, rc_count Q e o y → CountDvd Q e o d y → am_mul Q e o y y c →
      IntrinsicSum Q c e r → rc_count Q e o g → CountDvd Q e o g r → rc_count Q e o h →
      CountDvd Q e o h r → rc_count Q e o m → rc_count Q e o R → (¬ SameRow Q R o) →
      CountDvd Q e o d R →
      ∃ x n q z b s, OPExactLater Q e o d R m x n q ∧ OPExactLater Q e o d R m z b s ∧
        Smaller Q e o y x ∧ Smaller Q e o x z ∧ CongruentCount Q e o g x y ∧
        CongruentCount Q e o h z y ∧ CountGCD Q e o r q g ∧ CountGCD Q e o r n g ∧
        CountGCD Q e o r s h ∧ CountGCD Q e o r b h ∧
        ∀ a, CountGCD Q e o g h a → CountGCD Q e o q s a ∧ CountGCD Q e o q b a ∧
          CountGCD Q e o n s a ∧ CountGCD Q e o n b a) ∧
    (∀ y c r m R, rc_count Q e o y → (¬ SameRow Q y o) → CountDvd Q e o d y →
      am_mul Q e o y y c → IntrinsicSum Q c e r → (¬ CountPrime Q e o r) → rc_count Q e o m →
      rc_count Q e o R → (¬ SameRow Q R o) → CountDvd Q e o d R →
      ∃ x n q z b s u v a, OPExactLater Q e o d R m x n q ∧ OPExactLater Q e o d R m z b s ∧
        Smaller Q e o y x ∧ Smaller Q e o x z ∧ am_mul Q e o q s u ∧ am_mul Q e o n b v ∧
        CountDvd Q e o r u ∧ CountDvd Q e o r v ∧
        (¬ CountDvd Q e o r q) ∧ (¬ CountDvd Q e o r s) ∧
        (¬ CountDvd Q e o r n) ∧ (¬ CountDvd Q e o r b) ∧
        CountDvd Q e o a r ∧ CountGCD Q e o q s a ∧ CountGCD Q e o q b a ∧
          CountGCD Q e o n s a ∧ CountGCD Q e o n b a) ∧
    (∀ y c r m R, rc_count Q e o y → (¬ SameRow Q y o) → CountDvd Q e o d y →
      am_mul Q e o y y c → IntrinsicSum Q c e r → rc_count Q e o m → rc_count Q e o R →
      (¬ SameRow Q R o) → CountDvd Q e o d R → (CountPrime Q e o r ↔ OPExactJoint Q e o d R m y r)) ∧
    ((∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
      (∀ b, rc_count Q e o b → ∃ y c r R m, rc_count Q e o y ∧ CountDvd Q e o d y ∧
        Smaller Q e o b y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧
        rc_count Q e o R ∧ (¬ SameRow Q R o) ∧ CountDvd Q e o d R ∧ rc_count Q e o m ∧
        OPExactJoint Q e o d R m y r)) ∧
    (∀ K H, rc_count Q e o K → rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ N, rc_count Q e o N ∧
        ∀ n c s p a b x, DivisorRead Q e o n c s →
          (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
          CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
          am_mul Q e o p a b → am_mul Q e o K b x → Within Q e o n x →
          ∃ u y z i j k v, rc_count Q e o u ∧ (¬ CountDvd Q e o d u) ∧
            IntrinsicSum Q l l y ∧ Smaller Q e o y u ∧ IntrinsicSum Q K K z ∧ Smaller Q e o u z ∧
            IntrinsicSum Q n n i ∧ am_mul Q e o u b j ∧ rc_count Q e o k ∧
            (¬ SameRow Q k o) ∧ IntrinsicSum Q i k j ∧ am_mul Q e o H k v ∧ Smaller Q e o v b) ∧
    (∀ H, rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ N y z, rc_count Q e o N ∧ IntrinsicSum Q l l y ∧ IntrinsicSum Q y e z ∧
        ∀ n c s p a b i j x u v, DivisorRead Q e o n c s →
          (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
          CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
          am_mul Q e o p a b → am_mul Q e o z b i → am_mul Q e o H i j →
          IntrinsicSum Q n n x → am_mul Q e o H x u → IntrinsicSum Q u b v →
          Smaller Q e o j v) ∧
    (∀ r k A h b p Z q u R j i y z x, CountPrime Q e o r → rpow_at Q e o r k A →
      DivisorRead Q e o A h b → CountPrime Q e o p → SameRow Q b p → rc_count Q e o Z →
      IntrinsicSum Q Z Z q → IntrinsicSum Q p e q → am_mul Q e o u Z R →
      DivisorRead Q e o R j i → am_mul Q e o A u i → (¬ CountDvd Q e o d R) →
      (¬ CountDvd Q e o d r) → (¬ CountDvd Q e o r R) → rc_count Q e o u →
      (¬ CountDvd Q e o d u) → IntrinsicSum Q l l y → Smaller Q e o y u → am_mul Q e o t t z →
      IntrinsicSum Q z d x → Within Q e o x u) ∧
    (∀ E F D' S P' r k a u q J y i z, CountPrime Q e o E → CountPrime Q e o F →
      IntrinsicSum Q D' e E → IntrinsicSum Q E E S → IntrinsicSum Q S e F →
      rpow_at Q e o t D' P' → Smaller Q e o F P' → CountPrime Q e o r →
      (¬ CountDvd Q e o d r) → (¬ SameRow Q r F) → (¬ CountDvd Q e o r E) →
      rpow_at Q e o r k a → am_mul Q e o F a u → CountPrime Q e o q → (¬ CountDvd Q e o d q) →
      (¬ SameRow Q q F) → rpow_at Q e o q J y → DivisorRead Q e o y i z → CountDvd Q e o d J →
      CountDvd Q e o F z → CountDvd Q e o z u → (SameRow Q J D' ∨ SameRow Q J S) ∧ CountDvd Q e o r z) ∧
    (∀ F r q B T J y i z, CountPrime Q e o F → CountPrime Q e o r → CountPrime Q e o q →
      rc_count Q e o B → Within Q e o F B → rpow_at Q e o B F T → Smaller Q e o T r →
      Within Q e o J F → rpow_at Q e o q J y → DivisorRead Q e o y i z → CountDvd Q e o r z →
      Within Q e o B q) ∧
    (∀ F r q a b B J E y i z h V U Z, CountPrime Q e o F → CountPrime Q e o r →
      CountPrime Q e o q → am_mul Q e o F F a → am_mul Q e o a F b → IntrinsicSum Q b b B →
      Within Q e o B q → IntrinsicSum Q J e E → Within Q e o d J → Within Q e o E F →
      (¬ CountDvd Q e o d E) → Smaller Q e o E r → rpow_at Q e o q J y →
      DivisorRead Q e o y i z → am_mul Q e o F r z → rc_count Q e o h → IntrinsicSum Q h e q →
      am_mul Q e o F h V → am_mul Q e o J V U → IntrinsicSum Q U U Z →
      CongruentCount Q e o r E Z → False) ∧
    (∀ z x, am_mul Q e o t t z → IntrinsicSum Q z d x →
      ∃ E S W, CountPrime Q e o E ∧ CountPrime Q e o x ∧ IntrinsicSum Q l e E ∧
        IntrinsicSum Q E E S ∧ IntrinsicSum Q S e x ∧ rpow_at Q e o t l W ∧
        Smaller Q e o x W ∧ Within Q e o d l ∧ (¬ CountDvd Q e o d E)) ∧
    (∀ E F D' S P' r k a u m j, CountPrime Q e o E → CountPrime Q e o F →
      IntrinsicSum Q D' e E → IntrinsicSum Q E E S → IntrinsicSum Q S e F →
      rpow_at Q e o t D' P' → Smaller Q e o F P' → CountPrime Q e o r →
      (¬ CountDvd Q e o d r) → (¬ SameRow Q r F) → (¬ CountDvd Q e o r E) →
      rpow_at Q e o r k a → am_mul Q e o F a u → DivisorRead Q e o m j u →
      (¬ CountDvd Q e o d m) → CountDvd Q e o F m →
      ∃ q y v i z h b n c s J, CountPrime Q e o q ∧ (¬ SameRow Q q F) ∧
        (SameRow Q J D' ∨ SameRow Q J S) ∧ rpow_at Q e o q J y ∧ am_mul Q e o y v m ∧
        DivisorRead Q e o y i z ∧ rpow_at Q e o r h b ∧ am_mul Q e o F b z ∧
        CountDvd Q e o r z ∧ rc_count Q e o n ∧ am_mul Q e o n n v ∧
        DivisorRead Q e o v c s ∧ CountDvd Q e o s a) ∧
    (∀ E F D' S P', CountPrime Q e o E → CountPrime Q e o F → IntrinsicSum Q D' e E →
      IntrinsicSum Q E E S → IntrinsicSum Q S e F → rpow_at Q e o t D' P' →
      Smaller Q e o F P' → Within Q e o d D' → (¬ CountDvd Q e o d E) →
      ∃ T, rc_count Q e o T ∧
        ∀ r k a h b p x n m j u, CountPrime Q e o r → Smaller Q e o T r →
          rpow_at Q e o r k a → DivisorRead Q e o a h b →
          CountPrime Q e o p → SameRow Q b p → rc_count Q e o x →
          IntrinsicSum Q x x n → IntrinsicSum Q p e n → am_mul Q e o F x m →
          DivisorRead Q e o m j u → am_mul Q e o F a u → (¬ CountDvd Q e o d m) → False) ∧
    (∀ K H T' N' I', rc_count Q e o K → rc_count Q e o H → (¬ SameRow Q H o) →
      rc_count Q e o T' → am_mul Q e o t t N' → IntrinsicSum Q N' d I' →
      ∃ N, rc_count Q e o N ∧
        ∀ n c s p a b x, DivisorRead Q e o n c s →
          (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
          CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
          am_mul Q e o p a b → am_mul Q e o K b x → Within Q e o n x →
          ∃ u z i j k v r J A c' s' Z q R g W, rc_count Q e o u ∧ (¬ CountDvd Q e o d u) ∧
            Within Q e o I' u ∧ IntrinsicSum Q K K z ∧ Smaller Q e o u z ∧
            IntrinsicSum Q n n i ∧ am_mul Q e o u b j ∧ rc_count Q e o k ∧
            (¬ SameRow Q k o) ∧ IntrinsicSum Q i k j ∧ am_mul Q e o H k v ∧ Smaller Q e o v b ∧
            CountPrime Q e o r ∧ Within Q e o T' r ∧ rpow_at Q e o r J A ∧
            DivisorRead Q e o A c' s' ∧ SameRow Q s' p ∧ rc_count Q e o Z ∧
            IntrinsicSum Q Z Z q ∧ IntrinsicSum Q p e q ∧ am_mul Q e o u Z R ∧
            DivisorRead Q e o R g W ∧ am_mul Q e o u A W ∧ (¬ CountDvd Q e o d R)) ∧
    (∀ K H T' N' I' M', rc_count Q e o K → rc_count Q e o H → (¬ SameRow Q H o) →
      rc_count Q e o T' → am_mul Q e o t t N' → IntrinsicSum Q N' d I' →
      IntrinsicSum Q I' d M' →
      ∃ N, rc_count Q e o N ∧
        ∀ n c s p a b x, DivisorRead Q e o n c s →
          (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
          CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
          am_mul Q e o p a b → am_mul Q e o K b x → Within Q e o n x →
          ∃ u z i j k v r J A c' s' Z q R g W, rc_count Q e o u ∧ (¬ CountDvd Q e o d u) ∧
            Within Q e o M' u ∧ IntrinsicSum Q K K z ∧ Smaller Q e o u z ∧
            IntrinsicSum Q n n i ∧ am_mul Q e o u b j ∧ rc_count Q e o k ∧
            (¬ SameRow Q k o) ∧ IntrinsicSum Q i k j ∧ am_mul Q e o H k v ∧ Smaller Q e o v b ∧
            CountPrime Q e o r ∧ Within Q e o T' r ∧ rpow_at Q e o r J A ∧
            DivisorRead Q e o A c' s' ∧ SameRow Q s' p ∧ rc_count Q e o Z ∧
            IntrinsicSum Q Z Z q ∧ IntrinsicSum Q p e q ∧ am_mul Q e o u Z R ∧
            DivisorRead Q e o R g W ∧ am_mul Q e o u A W ∧ (¬ CountDvd Q e o d R)) ∧
    (∀ H, rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ N y g z, rc_count Q e o N ∧ am_mul Q e o t t y ∧
        IntrinsicSum Q y d g ∧ IntrinsicSum Q g d z ∧
        ∀ n c s p a b i j x u v, DivisorRead Q e o n c s →
          (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
          CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
          am_mul Q e o p a b → am_mul Q e o z b i → am_mul Q e o H i j →
          IntrinsicSum Q n n x → am_mul Q e o H x u → IntrinsicSum Q u b v →
          Smaller Q e o j v) ∧
    (∀ p y c r x a b v l, CountPrime Q e o p → (¬ CountDvd Q e o d p) → rc_count Q e o y →
      CountDvd Q e o d y → Smaller Q e o y p → am_mul Q e o y y c → IntrinsicSum Q c e r →
      CountDvd Q e o p r → rc_count Q e o x → CountDvd Q e o d x → Smaller Q e o y x →
      am_mul Q e o x x a → IntrinsicSum Q a e b → CountDvd Q e o p b → am_mul Q e o t y v →
      Within Q e o x v → IntrinsicSum Q p p l → IntrinsicSum Q y x l) ∧
    (∀ p y x a b v l L, CountPrime Q e o p → rc_count Q e o y → Smaller Q e o y p →
      rc_count Q e o x → CountDvd Q e o d x → Smaller Q e o y x → am_mul Q e o x x a →
      IntrinsicSum Q a e b → CountDvd Q e o p b → am_mul Q e o t y v → Within Q e o x v →
      IntrinsicSum Q p p l → IntrinsicSum Q y x l → CountPrime Q e o L → Smaller Q e o x L →
      CountDvd Q e o L b → am_mul Q e o p L b) ∧
    (∀ p r x k c n a b L s, CountPrime Q e o p → rc_count Q e o r → IntrinsicSum Q p r x →
      rc_count Q e o k → am_mul Q e o r r c → IntrinsicSum Q c e n → am_mul Q e o p k n →
      am_mul Q e o x x a → IntrinsicSum Q a e b → am_mul Q e o p L b → IntrinsicSum Q r k s →
      IntrinsicSum Q x s L ∧ ∃ i j, am_mul Q e o s s i ∧ IntrinsicSum Q i e j ∧
        am_mul Q e o L k j) ∧
    (∀ F y x v, IntrinsicSum Q l e F → OPShiftEdge Q e o d y x → am_mul Q e o t y v →
      Within Q e o x v →
      ∃ p r k L s a b, OPCloseAt Q e o F y p r k ∧ OPCloseAt Q e o F x L s k ∧
        IntrinsicSum Q p r x ∧ IntrinsicSum Q r k s ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ am_mul Q e o p L b) ∧
    (∀ y F p r k q s j, rc_count Q e o y → (¬ SameRow Q y o) → OPCloseAt Q e o F y p r k →
      OPCloseAt Q e o F y q s j → SameRow Q p q ∧ SameRow Q r s ∧ SameRow Q k j) ∧
    (∀ F y p r k x v, IntrinsicSum Q l e F → OPCloseAt Q e o F y p r k →
      OPShiftEdge Q e o d y x → am_mul Q e o t y v → Within Q e o x v →
      ∃ q s, OPCloseAt Q e o F x q s k ∧ IntrinsicSum Q p r x ∧ IntrinsicSum Q r k s) ∧
    (∀ y A B C x v, OPShiftEdge Q e o d y A → OPShiftEdge Q e o d A B →
      OPShiftEdge Q e o d B C → OPShiftEdge Q e o d C x → am_mul Q e o t y v → Smaller Q e o v x) ∧
    (∀ m b y x k a z, rc_count Q e o m → OPShiftPath Q e o d b y x k → rc_count Q e o y →
      am_mul Q e o l m k → rpow_at Q e o t m a → am_mul Q e o a y z →
      Within Q e o z x ∧ ((¬ SameRow Q m o) → Smaller Q e o z x)) ∧
    (∀ y c n, rc_count Q e o y → (¬ SameRow Q y o) → am_mul Q e o y y c →
      IntrinsicSum Q c e n → (¬ CountPrime Q e o n) →
      ∃ q p, CountPrime Q e o q ∧ rc_count Q e o p ∧ Within Q e o q y ∧
        Smaller Q e o y p ∧ am_mul Q e o q p n) ∧
    (∀ h y c n q p j k, rc_count Q e o h → (¬ SameRow Q h o) → rc_count Q e o y →
      am_mul Q e o d h y → am_mul Q e o y y c → IntrinsicSum Q c e n → rc_count Q e o q →
      rc_count Q e o p → am_mul Q e o q p n → am_mul Q e o d q j → am_mul Q e o t h k →
      Within Q e o j k ∨ Within Q e o p k) ∧
    (∀ h y c n v p k a, rc_count Q e o h → rc_count Q e o y → am_mul Q e o d h y →
      am_mul Q e o y y c → IntrinsicSum Q c e n → am_mul Q e o d y v → rc_count Q e o p →
      Smaller Q e o y p → am_mul Q e o t h k → Within Q e o p k → rc_count Q e o a →
      (¬ SameRow Q a o) → CountDvd Q e o a p → CountDvd Q e o a n →
      ∃ x b z, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o y x ∧
        Within Q e o x v ∧ am_mul Q e o x x b ∧ IntrinsicSum Q b e z ∧
        CountDvd Q e o a z) ∧
    (∀ y c n v, rc_count Q e o y → (¬ SameRow Q y o) → CountDvd Q e o d y →
      am_mul Q e o y y c → IntrinsicSum Q c e n → am_mul Q e o d y v → (¬ CountPrime Q e o n) →
      ∃ x b z a, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o y x ∧ Within Q e o x v ∧
        am_mul Q e o x x b ∧ IntrinsicSum Q b e z ∧ CountPrime Q e o a ∧
        CountDvd Q e o a n ∧ CountDvd Q e o a z) ∧
    (∀ m x b a s p, rc_count Q e o m → Smaller Q e o m x → rc_count Q e o b →
      rc_count Q e o x → CountDvd Q e o d x → am_mul Q e o x x a → IntrinsicSum Q a e s →
      CountPrime Q e o p → CountDvd Q e o p b → CountDvd Q e o p s →
      ∃ y c r q, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o m y ∧ Within Q e o y x ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ CountPrime Q e o q ∧
        CountDvd Q e o q b ∧ CountDvd Q e o q r ∧
        ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o m t → Smaller Q e o t y →
          am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v) ∧
    (∀ y c n, rc_count Q e o y → (¬ SameRow Q y o) → CountDvd Q e o d y → am_mul Q e o y y c →
      IntrinsicSum Q c e n → ∃ x, OPAheadNext Q e o d y n x) ∧
    (∀ d y n x z, OPAheadNext Q e o d y n x → OPAheadNext Q e o d y n z → SameRow Q x z) ∧
    (∀ y c n v x, rc_count Q e o y → (¬ SameRow Q y o) → CountDvd Q e o d y →
      am_mul Q e o y y c → IntrinsicSum Q c e n → am_mul Q e o d y v →
      OPAheadNext Q e o d y n x → CountPrime Q e o n →
      Smaller Q e o v x ∧ ∃ i, IntrinsicSum Q n n i ∧ IntrinsicSum Q x y i) ∧
    (∀ y c n v x, rc_count Q e o y → (¬ SameRow Q y o) → CountDvd Q e o d y →
      am_mul Q e o y y c → IntrinsicSum Q c e n → am_mul Q e o d y v →
      OPAheadNext Q e o d y n x →
      (CountPrime Q e o n ↔ Smaller Q e o v x) ∧
        ((¬ CountPrime Q e o n) ↔ Within Q e o x v)) ∧
    ((∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
      (∀ b, rc_count Q e o b → ∃ y c r v x, rc_count Q e o y ∧ CountDvd Q e o d y ∧
        Smaller Q e o b y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ am_mul Q e o d y v ∧
        OPAheadNext Q e o d y r x ∧ Smaller Q e o v x)) ∧
    (∀ a x z k b n c r g m, CountPrime Q e o a → rc_count Q e o x → rc_count Q e o z →
      rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q x k z → am_mul Q e o x x b →
      IntrinsicSum Q b e n → CountDvd Q e o a n → am_mul Q e o z z c → IntrinsicSum Q c e r →
      CountDvd Q e o a r → am_mul Q e o k k g → IntrinsicSum Q g l m → Within Q e o a m) ∧
    (∀ x c n p q z j y R u g v l, rc_count Q e o x → (¬ SameRow Q x o) → CountDvd Q e o d x →
      am_mul Q e o x x c → IntrinsicSum Q c e n → rc_count Q e o p → rc_count Q e o q →
      Smaller Q e o e q → am_mul Q e o p q n → OPAheadNext Q e o d x n z → am_mul Q e o d q j →
      IntrinsicSum Q x j y → rc_count Q e o R → am_mul Q e o R x u → Smaller Q e o u p →
      IntrinsicSum Q x g z → am_mul Q e o R g v → am_mul Q e o d x l →
      Within Q e o z y ∧ Within Q e o v l) ∧
    (∀ b m R, rc_count Q e o b → rc_count Q e o m → rc_count Q e o R →
      ∃ x a n p q v z, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o b x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o p ∧
        Smaller Q e o x p ∧ rc_count Q e o q ∧ Smaller Q e o e q ∧ Smaller Q e o m q ∧
        am_mul Q e o p q n ∧ am_mul Q e o R x v ∧ Smaller Q e o v p ∧
        am_mul Q e o R q z ∧ Within Q e o z x ∧ (¬ CountPrime Q e o n) ∧
        ∀ i, CountPrime Q e o i → CountDvd Q e o i n → Smaller Q e o m i) ∧
    (∀ b m R, rc_count Q e o b → rc_count Q e o m → rc_count Q e o R →
      ∃ x c n z k u v, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o b x ∧
        am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧ (¬ CountPrime Q e o n) ∧
        OPAheadNext Q e o d x n z ∧ rc_count Q e o k ∧ IntrinsicSum Q x k z ∧
        Smaller Q e o m k ∧ am_mul Q e o R k u ∧ am_mul Q e o d x v ∧ Within Q e o u v) ∧
    (∀ r k a h b p j v q z u c, CountPrime Q e o r → (¬ CountDvd Q e o d r) →
      rpow_at Q e o r k a → DivisorRead Q e o a h b → (¬ CountDvd Q e o d b) →
      CountPrime Q e o p → rc_count Q e o j → am_mul Q e o p j b → rc_count Q e o v →
      (¬ CountDvd Q e o d v) → CountDvd Q e o j v → IntrinsicSum Q p e q → am_mul Q e o q v z →
      CountDvd Q e o a z → am_mul Q e o j v u → am_mul Q e o t a c →
      (Within Q e o c u ∨ (SameRow Q j e ∧ SameRow Q a v))) ∧
    (∀ m c s p v q y g z, DivisorRead Q e o m c s → (¬ CountDvd Q e o d m) →
      CountPrime Q e o p → rc_count Q e o v → am_mul Q e o p v s → IntrinsicSum Q p e q →
      rc_count Q e o y → am_mul Q e o d y q → am_mul Q e o y v m → am_mul Q e o p m g →
      (¬ CountDvd Q e o d g) → am_mul Q e o d p z → Smaller Q e o z v) ∧
    (∀ n c s p m a, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → rc_count Q e o m → am_mul Q e o p m n → (¬ CountDvd Q e o p m) →
      am_mul Q e o p p a → Smaller Q e o a m) ∧
    (∀ n c s p a b, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
      CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a → am_mul Q e o a p b →
      Smaller Q e o b n) ∧
    (∀ x, rc_count Q e o x → CountEven Q e o x →
      (∃ n, rc_count Q e o n ∧ Smaller Q e o x n ∧
        ∀ i, Turn Q e o i → OPColumnReturn Q e i x n ∧ OPSharedImage Q e o i x n n))) ∧
  (∃ i, Turn Q e o i) ∧
  ∀ i, Turn Q e o i →
    (∀ x, rc_count Q e o x →
      ∃ n, OPColumnReturn Q e i x n ∧ ∀ p, OPColumnReturn Q e i x p → SameRow Q n p) ∧
    (∀ t x z p, Aligned Q e t → rc_count Q e o x → (¬ SameRow Q x o) →
      CountEven Q e o x → IntrinsicSum Q x i z → OPFirstRow Q e o i x p →
      (OPColumnReturn Q e i x p ↔
        ∀ g h u y j v k, Divides Q e o i u z →
          Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t g u y j →
          Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t h u v k →
          SameRow Q y v)) ∧
    (∀ b, rc_count Q e o b →
      ∃ h x c k l, rc_count Q e o h ∧ Smaller Q e o b h ∧ rc_count Q e o x ∧
        am_mul Q e o x x c ∧ IntrinsicSum Q c e k ∧ rpow_at Q e o k h l ∧
        ∀ (S : X → Prop) a u, OPRowProduct Q e o S a u → Within Q e o a h →
          (∀ r, S r → ¬ SameRow Q r o) → (∀ r, S r → Within Q e o r k) →
        ∃ y p n r, rc_count Q e o y ∧ Smaller Q e o h y ∧ Within Q e o y x ∧
          CountEven Q e o y ∧ rc_count Q e o p ∧ Smaller Q e o y p ∧
          rc_count Q e o n ∧ Smaller Q e o y n ∧ am_mul Q e o p b r ∧
          (∀ t, S t → ¬ CountDvd Q e o p t) ∧
          (∀ j, Turn Q e o j → OPFirstRow Q e o j y p ∧ OPColumnReturn Q e j y n ∧
            OPSharedImage Q e o j y p p ∧ OPSharedImage Q e o j y n n) ∧
          (Smaller Q e o r n ∨ OPCenterAgreement Q e o y)) ∧
    (∀ b, rc_count Q e o b →
      ∃ y p n r, rc_count Q e o y ∧ Smaller Q e o b y ∧ CountEven Q e o y ∧
        rc_count Q e o p ∧ Smaller Q e o y p ∧ rc_count Q e o n ∧ Smaller Q e o y n ∧
        am_mul Q e o p b r ∧
        (∀ j, Turn Q e o j → OPFirstRow Q e o j y p ∧ OPColumnReturn Q e j y n ∧
          OPSharedImage Q e o j y p p ∧ OPSharedImage Q e o j y n n) ∧
        (Smaller Q e o r n ∨ OPCenterAgreement Q e o y)) ∧
    (∀ x a n p g, rc_count Q e o x → CountEven Q e o x →
      am_mul Q e o x x a → IntrinsicSum Q a e n → rc_count Q e o p →
      Smaller Q e o x p → rc_count Q e o g →
      (OPSharedImage Q e o i x p g ↔ CountDvd Q e o g n ∧ CountDvd Q e o g p)) ∧
    (∀ x a n, rc_count Q e o x → (¬ SameRow Q x o) → CountEven Q e o x →
      am_mul Q e o x x a → IntrinsicSum Q a e n →
      (CountCover Q e o n ↔
        ∀ p, rc_count Q e o p → Smaller Q e o x p → OPSharedImage Q e o i x p p → SameRow Q n p)) ∧
    (∀ x a n p q r, rc_count Q e o x → (¬ SameRow Q x o) → CountEven Q e o x →
      am_mul Q e o x x a → IntrinsicSum Q a e n → OPFirstRow Q e o i x p →
      rc_count Q e o q → am_mul Q e o p q n → rc_count Q e o r → Smaller Q e o x r →
      (OPSharedImage Q e o i x r r ↔
        ∃ j, rc_count Q e o j ∧ CountDvd Q e o j q ∧ am_mul Q e o p j r)) ∧
    (∀ x a n p, rc_count Q e o x → CountEven Q e o x → am_mul Q e o x x a →
      IntrinsicSum Q a e n → OPFirstRow Q e o i x p → OPSharedImage Q e o i x p p ∧
        (OPSharedImage Q e o i x p n ↔ OPColumnReturn Q e i x p)) ∧
    (∀ x a n, rc_count Q e o x → (¬ SameRow Q x o) → CountEven Q e o x →
      am_mul Q e o x x a → IntrinsicSum Q a e n → (OPCenterAgreement Q e o x ↔ CountCover Q e o n)) ∧
    (∀ m, rc_count Q e o m →
      ∃ x p n, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountEven Q e o x ∧
        rc_count Q e o p ∧ Smaller Q e o x p ∧ rc_count Q e o n ∧ Smaller Q e o x n ∧
        (¬ SameRow Q n p) ∧
        ∀ j, Turn Q e o j → OPSharedImage Q e o j x p p ∧ OPSharedImage Q e o j x n n) ∧
    ((∀ m, rc_count Q e o m → ∃ x, rc_count Q e o x ∧ Smaller Q e o m x ∧
      CountEven Q e o x ∧ OPCenterAgreement Q e o x) ↔
    (∀ m, rc_count Q e o m → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n)) ∧
    (∀ x a n, rc_count Q e o x → am_mul Q e o x x a → IntrinsicSum Q a e n →
      ∀ p, OPColumnReturn Q e i x p ↔ SameRow Q n p) ∧
    (∀ d x a n p, IntrinsicSum Q e e d → rc_count Q e o x → CountDvd Q e o d x →
      am_mul Q e o x x a → IntrinsicSum Q a e n →
      (OPFirstRow Q e o i x p ↔ CountPrime Q e o p ∧ Smaller Q e o x p ∧ CountDvd Q e o p n)) ∧
    (∀ j x p q, Turn Q e o j → rc_count Q e o x → (¬ SameRow Q x o) → CountEven Q e o x →
      OPFirstRow Q e o i x p → OPFirstRow Q e o j x q → SameRow Q p q) ∧
    (∀ x a n p, rc_count Q e o x → am_mul Q e o x x a → IntrinsicSum Q a e n →
      OPFirstRow Q e o i x p → (OPColumnReturn Q e i x p ↔ CountCover Q e o n)) ∧
    (∀ x z t p, rc_count Q e o x → (¬ SameRow Q x o) → CountEven Q e o x →
      IntrinsicSum Q x i z → am_star Q e o z t → OPFirstRow Q e o i x p →
      (OPColumnReturn Q e i x p ↔ OPTwoFaces Q e o i z t)) ∧
    ((∀ m, rc_count Q e o m → ∃ x p, rc_count Q e o x ∧ Smaller Q e o m x ∧
      CountEven Q e o x ∧ ∀ j, Turn Q e o j → OPFirstRow Q e o j x p ∧ OPColumnReturn Q e j x p) ↔
    (∀ m, rc_count Q e o m → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n)) ∧
    (∀ d x a n z t u p q, IntrinsicSum Q e e d → rc_count Q e o x → am_mul Q e o x x a →
      IntrinsicSum Q a e n → CountDvd Q e o d x → IntrinsicSum Q x i z → am_star Q e o z t →
      Gaussian Q e o i u → NormAt Q e o u n → OPFaceRead Q e o i z u p →
      OPFaceRead Q e o i t u q → am_mul Q e o p q n) ∧
    (∀ d x a n z t p q, IntrinsicSum Q e e d → rc_count Q e o x → am_mul Q e o x x a →
      IntrinsicSum Q a e n → CountDvd Q e o d x → IntrinsicSum Q x i z → am_star Q e o z t →
      rc_count Q e o p → rc_count Q e o q → am_mul Q e o p q n →
      ∃ u, Gaussian Q e o i u ∧ NormAt Q e o u n ∧
        OPFaceRead Q e o i z u p ∧ OPFaceRead Q e o i t u q) ∧
    (∀ d x a n z t u v p q, IntrinsicSum Q e e d → rc_count Q e o x → am_mul Q e o x x a →
      IntrinsicSum Q a e n → CountDvd Q e o d x → IntrinsicSum Q x i z → am_star Q e o z t →
      Gaussian Q e o i u → NormAt Q e o u n → Gaussian Q e o i v → NormAt Q e o v n →
      OPFaceRead Q e o i z u p → OPFaceRead Q e o i z v q → (SameRow Q p q ↔ Associate Q e o i u v)) ∧
    (∀ d x a n z t, IntrinsicSum Q e e d → rc_count Q e o x → (¬ SameRow Q x o) →
      am_mul Q e o x x a → IntrinsicSum Q a e n → CountDvd Q e o d x → IntrinsicSum Q x i z →
      am_star Q e o z t → (¬ Associate Q e o i z t) ∧ (CountCover Q e o n ↔ OPTwoFaces Q e o i z t)) ∧
    (∀ d j l m, IntrinsicSum Q e e d → IntrinsicSum Q d e j → IntrinsicSum Q j j l →
      rc_count Q e o m →
      ∃ x a n z t, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountEven Q e o x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ IntrinsicSum Q x i z ∧ am_star Q e o z t ∧
        (∃ u, Gaussian Q e o i u ∧ NormAt Q e o u n ∧
          (¬ Associate Q e o i z u) ∧ ¬ Associate Q e o i t u) ∧
        ∀ u, Gaussian Q e o i u → NormAt Q e o u n →
          (¬ Associate Q e o i z u) → (¬ Associate Q e o i t u) →
          ∃ p q, OPFaceRead Q e o i z u p ∧ OPFaceRead Q e o i t u q ∧ am_mul Q e o p q n ∧
            Smaller Q e o m p ∧ Smaller Q e o m q) ∧
    (∀ d, IntrinsicSum Q e e d →
      ((∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
      (∀ m, rc_count Q e o m → ∃ x z t, rc_count Q e o x ∧ Smaller Q e o m x ∧
        CountEven Q e o x ∧ IntrinsicSum Q x i z ∧ am_star Q e o z t ∧ OPTwoFaces Q e o i z t))) ∧
    (∀ d x a n m, IntrinsicSum Q e e d → rc_count Q e o x → (¬ SameRow Q x o) →
      am_mul Q e o x x a → IntrinsicSum Q a e n → CountDvd Q e o d x → rc_count Q e o m →
      ∃ y h c z t k, rc_count Q e o y ∧ Smaller Q e o m y ∧ CountDvd Q e o d y ∧
        am_mul Q e o y y h ∧ IntrinsicSum Q h e c ∧ IntrinsicSum Q y i z ∧ am_star Q e o z t ∧
        rc_count Q e o k ∧ Smaller Q e o n k ∧ am_mul Q e o n k c ∧
        OPFaceCopies Q e o i n k c z t ∧ (¬ CountCover Q e o c) ∧ OPGapClear Q e o m y y ∧
        ∀ r, rc_count Q e o r → (¬ SameRow Q r o) → Within Q e o r m → CongruentCount Q e o r x y) ∧
    (∀ d x a p m, IntrinsicSum Q e e d → rc_count Q e o x → (¬ SameRow Q x o) →
      am_mul Q e o x x a → IntrinsicSum Q a e p → CountDvd Q e o d x → CountCover Q e o p →
      rc_count Q e o m →
      ∃ y b n z t, rc_count Q e o y ∧ Smaller Q e o x y ∧ Smaller Q e o m y ∧
        CountDvd Q e o d y ∧ am_mul Q e o y y b ∧ IntrinsicSum Q b e n ∧
        CountDvd Q e o p y ∧ OPOffAgreement Q e o p m x y ∧ CountCoprime Q e o p n ∧
        (∀ r, rc_count Q e o r → Within Q e o r m → CountDvd Q e o r n → SameRow Q r e) ∧
        OPGapClear Q e o m y y ∧ (¬ CountCover Q e o n) ∧
        IntrinsicSum Q y i z ∧ am_star Q e o z t ∧
        ∃ u, Gaussian Q e o i u ∧ NormAt Q e o u n ∧
          (¬ Associate Q e o i z u) ∧ ¬ Associate Q e o i t u) ∧
    (∀ z p q n m b, Aligned Q e z → PrimeEquation Q e o i p → PrimeEquation Q e o i q →
      NormAt Q e o p n → NormAt Q e o q m → am_mul Q e o p q b →
      ∃ t, Aligned Q e t ∧ PairTrace Q e o n m z t ∧ PairTrace Q e o m n z t ∧
        (∃ x h, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p b x h) ∧
        (∃ y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z q b y k) ∧
        ∀ x h y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p b x h →
          Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z q b y k →
          (SameRow Q x y ↔ SameRow Q n m) ∧
          ∃ X' Y, am_mul Q e o b x X' ∧ am_mul Q e o b y Y ∧
            IntrinsicSum Q t m X' ∧ IntrinsicSum Q t n Y) ∧
    (∀ z p q r n m l a b, Aligned Q e z → PrimeEquation Q e o i p → PrimeEquation Q e o i q →
      PrimeEquation Q e o i r → NormAt Q e o p n → NormAt Q e o q m → NormAt Q e o r l →
      am_mul Q e o p q a → am_mul Q e o a r b →
      ∃ t, Aligned Q e t ∧
        CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p q r b n m l t ∧
        CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p r q b n l m t ∧
        CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z q p r b m n l t ∧
        CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z q r p b m l n t ∧
        CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z r p q b l n m t ∧
        CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z r q p b l m n t) ∧
    (∀ p q g h b v c s, CountPrime Q e o p → CountPrime Q e o q → (¬ SameRow Q p q) →
      PrimeEquation Q e o i g → PrimeEquation Q e o i h → NormAt Q e o g p → NormAt Q e o h q →
      am_mul Q e o g h b → NormAt Q e o b v → DivisorRead Q e o v c s →
      ∃ t, PairTrace Q e o p q o t ∧ IntrinsicSum Q v e t ∧
        (∃ x j, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g b x j) ∧
        (∃ y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h b y k) ∧
        ∀ x j y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g b x j →
          Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h b y k →
          (¬ SameRow Q x y) ∧ ∃ A B C, am_mul Q e o b x A ∧ am_mul Q e o b y B ∧
            IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C) ∧
    (∀ p q g h a b r v c s, CountPrime Q e o p → CountPrime Q e o q → (¬ SameRow Q p q) →
      PrimeEquation Q e o i g → PrimeEquation Q e o i h → NormAt Q e o g p → NormAt Q e o h q →
      am_mul Q e o g g a → am_mul Q e o a h b → am_mul Q e o p p r → am_mul Q e o r q v →
      DivisorRead Q e o v c s →
      ∃ t, IntrinsicSum Q v e t ∧
        CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h b p p q t ∧
        CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g h g b p q p t ∧
        CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g b q p p t ∧
        ∀ x j y k,
          CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h b x j →
          CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g b y k →
          ∃ A B C, am_mul Q e o b x A ∧ am_mul Q e o b y B ∧
            IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C) ∧
    (∀ m, rc_count Q e o m →
      ∃ x a b z p q g h j k u n r v, rc_count Q e o x ∧ Smaller Q e o m x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q x i z ∧
        CountPrime Q e o p ∧ CountPrime Q e o q ∧ (¬ SameRow Q p q) ∧
        Smaller Q e o m p ∧ Smaller Q e o m q ∧
        PrimeEquation Q e o i g ∧ PrimeEquation Q e o i h ∧ NormAt Q e o g p ∧ NormAt Q e o h q ∧
        am_mul Q e o g h k ∧ am_mul Q e o g g j ∧ am_mul Q e o j h u ∧
        am_mul Q e o p q n ∧ am_mul Q e o p p r ∧ am_mul Q e o r q v ∧
        NormAt Q e o k n ∧ NormAt Q e o u v ∧ Divides Q e o i u z ∧
        (∃ c s t X₁ J₁ Y₁ K₁ A B C, DivisorRead Q e o n c s ∧
          PairTrace Q e o p q o t ∧ IntrinsicSum Q n e t ∧
          Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g k X₁ J₁ ∧
          Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h k Y₁ K₁ ∧
          am_mul Q e o k X₁ A ∧ am_mul Q e o k Y₁ B ∧ IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C) ∧
        ∃ c s t X₂ J₂ Y₂ K₂ A B C, DivisorRead Q e o v c s ∧
          TripleTrace Q e o p p q o t ∧ IntrinsicSum Q v e t ∧
          CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h u X₂ J₂ ∧
          CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g u Y₂ K₂ ∧
          am_mul Q e o u X₂ A ∧ am_mul Q e o u Y₂ B ∧ IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C) ∧
    (∀ t x a b z, Aligned Q e t → rc_count Q e o x → (¬ SameRow Q x o) → am_mul Q e o x x a →
      IntrinsicSum Q a e b → IntrinsicSum Q x i z →
      CountPrime Q e o b ∨
        ∃ g h u y j v k, Divides Q e o i u z ∧ am_mul Q e o g h u ∧
          Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t g u y j ∧
          Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t h u v k) ∧
    (∀ t x a b z, Aligned Q e t → rc_count Q e o x → (¬ SameRow Q x o) → am_mul Q e o x x a →
      IntrinsicSum Q a e b → IntrinsicSum Q x i z →
      (CountPrime Q e o b ↔
        ∀ g u y j, Divides Q e o i u z →
          ¬ Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t g u y j)) ∧
    (∀ t, Aligned Q e t →
      ((∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
      (∀ m, rc_count Q e o m → ∃ x z, rc_count Q e o x ∧ Smaller Q e o m x ∧
        IntrinsicSum Q x i z ∧ ∀ g u y j, Divides Q e o i u z →
          ¬ Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t g u y j))) ∧
    (∀ d p h x a b u v, IntrinsicSum Q e e d → rc_count Q e o p → rc_count Q e o h →
      IntrinsicSum Q h h x → am_mul Q e o x x a → IntrinsicSum Q a e b →
      IntrinsicSum Q x i u → rc_count Q e o v → am_mul Q e o p v b →
      (∃ r l, Gaussian Q e o i r ∧ Divides Q e o i r u ∧
        NormAt Q e o r p ∧ am_mul Q e o r r l) ∧
      ∀ r l, Gaussian Q e o i r → Divides Q e o i r u →
        NormAt Q e o r p → am_mul Q e o r r l →
        ∀ y, rc_count Q e o y →
          ∃ t g z n, am_mul Q e o p y t ∧ IntrinsicSum Q t d g ∧
            am_mul Q e o g h z ∧ IntrinsicSum Q z i n ∧ Divides Q e o i r n ∧
            (Divides Q e o i l n ↔ CongruentCount Q e o p y v)) ∧
    (∀ x a b z p q r v, rc_count Q e o x → am_mul Q e o x x a → IntrinsicSum Q a e b →
      IntrinsicSum Q x i z → CountPrime Q e o p → CountPrime Q e o q →
      am_mul Q e o p p r → am_mul Q e o r q v →
      (CountDvd Q e o v b ↔
        ∃ g h j k u, PrimeEquation Q e o i g ∧ PrimeEquation Q e o i h ∧
          NormAt Q e o g p ∧ NormAt Q e o h q ∧ am_mul Q e o g g j ∧
          am_mul Q e o g h k ∧ am_mul Q e o h g k ∧
          am_mul Q e o j h u ∧ am_mul Q e o k g u ∧
          NormAt Q e o u v ∧ Divides Q e o i u z)) ∧
    (∀ d m, IntrinsicSum Q e e d → rc_count Q e o m →
      ∃ x a b z p q r v g h j k u, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountDvd Q e o d x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q x i z ∧
        CountPrime Q e o p ∧ CountPrime Q e o q ∧ (¬ SameRow Q p q) ∧
        Smaller Q e o m p ∧ Smaller Q e o m q ∧
        am_mul Q e o p p r ∧ am_mul Q e o r q v ∧ CountDvd Q e o v b ∧
        PrimeEquation Q e o i g ∧ PrimeEquation Q e o i h ∧
        NormAt Q e o g p ∧ NormAt Q e o h q ∧ am_mul Q e o g g j ∧
        am_mul Q e o g h k ∧ am_mul Q e o h g k ∧
        am_mul Q e o j h u ∧ am_mul Q e o k g u ∧
        NormAt Q e o u v ∧ Divides Q e o i u z ∧
        ∀ y, CountPrime Q e o y → CountDvd Q e o y b → Smaller Q e o m y) ∧
    (∀ d h x a p g z, IntrinsicSum Q e e d → rc_count Q e o h → IntrinsicSum Q h h x →
      am_mul Q e o x x a → IntrinsicSum Q a e p → IntrinsicSum Q p d g → am_mul Q e o g h z →
      ∃ j u v k y, am_star Q e o i j ∧ IntrinsicSum Q x i u ∧ IntrinsicSum Q h j v ∧
        am_mul Q e o u u k ∧ IntrinsicSum Q z i y ∧ am_mul Q e o k v y ∧
        Gaussian Q e o i u ∧ Gaussian Q e o i v ∧ Gaussian Q e o i k ∧ Gaussian Q e o i y ∧
        NormAt Q e o u p ∧
        ∀ j' u' v' k' y', am_star Q e o i j' → IntrinsicSum Q x i u' →
          IntrinsicSum Q h j' v' → am_mul Q e o u' u' k' → am_mul Q e o k' v' y' →
          SameRow Q j' j ∧ SameRow Q u' u ∧ SameRow Q v' v ∧ SameRow Q k' k ∧ SameRow Q y' y) ∧
    (∀ x a b z, rc_count Q e o x → (¬ SameRow Q x o) →
      am_mul Q e o x x a → IntrinsicSum Q a e b → IntrinsicSum Q x i z →
      CountPrime Q e o b ∨
        ∃ p q g h, CountPrime Q e o p ∧ Within Q e o p x ∧ rc_count Q e o q ∧
          (¬ SameRow Q q e) ∧ am_mul Q e o p q b ∧
          Gaussian Q e o i g ∧ Gaussian Q e o i h ∧ NormAt Q e o g p ∧ NormAt Q e o h q ∧
          am_mul Q e o g h z ∧ (¬ CountPrime Q e o b)) ∧
    (∀ x a b z, rc_count Q e o x → am_mul Q e o x x a →
      IntrinsicSum Q a e b → IntrinsicSum Q x i z →
      (∀ p q n g h r, am_mul Q e o p q n → Gaussian Q e o i g → Gaussian Q e o i h →
        Divides Q e o i g z → Divides Q e o i h z → NormAt Q e o g p → NormAt Q e o h q →
        am_mul Q e o g h r → (CountDvd Q e o n b ↔ Divides Q e o i r z)) ∧
      (∀ p q n, rc_count Q e o p → rc_count Q e o q → am_mul Q e o p q n →
        (CountDvd Q e o n b ↔ ∃ g h r, Gaussian Q e o i g ∧ Gaussian Q e o i h ∧
          NormAt Q e o g p ∧ NormAt Q e o h q ∧ am_mul Q e o g h r ∧ Divides Q e o i r z)) ∧
      ∀ p n, rc_count Q e o p → am_mul Q e o p p n →
        (CountDvd Q e o n b ↔ ∃ g r, Gaussian Q e o i g ∧ NormAt Q e o g p ∧
          am_mul Q e o g g r ∧ Divides Q e o i r z)) ∧
    (∀ x z g h r p q k d y v, rc_count Q e o x → IntrinsicSum Q x i z →
      Gaussian Q e o i g → Gaussian Q e o i h → am_mul Q e o g h r → Divides Q e o i r z →
      NormAt Q e o g p → NormAt Q e o h q → rc_count Q e o k → am_mul Q e o p k d →
      rc_count Q e o y → IntrinsicSum Q d y x → IntrinsicSum Q y i v →
      Divides Q e o i g v ∧ Divides Q e o i g z ∧
      ∀ a b, am_mul Q e o g a v → am_mul Q e o g b z →
        (∃ t j, am_star Q e o g t ∧ am_mul Q e o t k j ∧ IntrinsicSum Q a j b) ∧
        (Divides Q e o i h a ↔ CountDvd Q e o q k)) ∧
    (∀ m u v x h j d a b z, rc_count Q e o m → rc_count Q e o u →
      IntrinsicSum Q u e v → IntrinsicSum Q m v x → am_mul Q e o u u h →
      IntrinsicSum Q m m j → Within Q e o h j → IntrinsicSum Q e e d → Within Q e o d m →
      am_mul Q e o x x a → IntrinsicSum Q a e b → IntrinsicSum Q x i z →
      (CountPrime Q e o b ↔ OPSeparate Q e o i x z m)) ∧
    (∀ x z g n y d v, rc_count Q e o x → IntrinsicSum Q x i z →
      Gaussian Q e o i g → Divides Q e o i g z → NormAt Q e o g n →
      rc_count Q e o y → rc_count Q e o d → IntrinsicSum Q d y x → IntrinsicSum Q y i v →
        (Divides Q e o i g v ↔ CountDvd Q e o n d)) ∧
    (∀ x a b z, rc_count Q e o x → (¬ SameRow Q x o) → am_mul Q e o x x a →
      IntrinsicSum Q a e b → IntrinsicSum Q x i z →
        (CountPrime Q e o b ↔ OPSeparate Q e o i x z x)) ∧
    (∀ m, rc_count Q e o m → ∃ x z, rc_count Q e o x ∧ Smaller Q e o m x ∧
      IntrinsicSum Q x i z ∧ OPSeparate Q e o i x z m) ∧
    (∀ x a b z, rc_count Q e o x → am_mul Q e o x x a →
      IntrinsicSum Q a e b → IntrinsicSum Q x i z →
      Gaussian Q e o i z ∧ NormAt Q e o z b ∧
        (CountPrime Q e o b ↔ PrimeEquation Q e o i z)) ∧
    (∀ x a b z, rc_count Q e o x → am_mul Q e o x x a →
      IntrinsicSum Q a e b → IntrinsicSum Q x i z →
      (∀ d, rc_count Q e o d →
        (∃ g, CommonGenerator Q e o i d z g) ∧
        (∀ g, CommonGenerator Q e o i d z g → (CountDvd Q e o d b ↔ NormAt Q e o g d)) ∧
        (CountDvd Q e o d b ↔ ∃ g, Gaussian Q e o i g ∧ Divides Q e o i g z ∧ NormAt Q e o g d)) ∧
      ∀ p q n m, Gaussian Q e o i p → Gaussian Q e o i q →
        Divides Q e o i p z → Divides Q e o i q z → NormAt Q e o p n → NormAt Q e o q m →
        (CountDvd Q e o n m ↔ Divides Q e o i p q)) ∧
    ((∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
    (∀ m, rc_count Q e o m → ∃ x z, rc_count Q e o x ∧ Smaller Q e o m x ∧
      IntrinsicSum Q x i z ∧ PrimeEquation Q e o i z))

/-- Use the tables of the selected solution in both motion tests. -/
def OPDualLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∀ i, Turn Q e o i →
    (∀ g b, rc_count Q e o g → (¬ SameRow Q g o) → rc_count Q e o b → (¬ SameRow Q b o) →
    ∃ f r z, IntrinsicSum Q g g f ∧ IntrinsicSum Q b b r ∧ rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ k, rc_count Q e o k → Within Q e o z k →
      ∃ j x a n p q u v y A B, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o j k ∧
        am_mul Q e o f j x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
        OPColumnReturn Q e i x n ∧ (¬ SameRow Q n o) ∧ OPFirstRow Q e o i x p ∧
        CountPrime Q e o p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
        am_mul Q e o f k u ∧ am_mul Q e o r u v ∧ Smaller Q e o v p ∧
        am_mul Q e o r q y ∧ Within Q e o y x ∧ pmv_pair Q A B ∧ A e p ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
        RowMoved Q (rc_count Q e o) A n ∧
        (∀ c, rc_count Q e o c → (¬ SameRow Q c o) → Within Q e o c v →
          ¬ RowMoved Q (rc_count Q e o) A c) ∧
        (OPCompactMark Q K x p A ↔ SameRow Q q e) ∧ (OPPartnerMark Q e o L x A ↔ SameRow Q q e)) ∧
    (∃ d r z, IntrinsicSum Q e e d ∧ IntrinsicSum Q d d r ∧ rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ m, rc_count Q e o m → (¬ SameRow Q m o) → Within Q e o z m →
    ∃ k G W j x a n p q u v A B H V,
      am_mul Q e o m m k ∧ OPGridRun Q e o (OPGridDist Q e o m) k G W ∧
      rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ OPResidueBand Q e o k j ∧
      am_mul Q e o d j x ∧ Within Q e o m x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
      OPColumnReturn Q e i x n ∧ (¬ SameRow Q n o) ∧ OPFirstRow Q e o i x p ∧
      CountPrime Q e o p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
      am_mul Q e o d k u ∧ am_mul Q e o r u v ∧ Smaller Q e o v p ∧
      (¬ CountDvd Q e o p W) ∧ CountGCD Q e o W n q ∧ pmv_pair Q A B ∧ A e p ∧
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
      RowMoved Q (rc_count Q e o) A n ∧
      OPGridRun Q e o (OPGridDist Q e o x) a H V ∧ rc_count Q e o V ∧ (¬ SameRow Q V o) ∧
      ((¬ CountDvd Q e o p V) ↔ SameRow Q q e) ∧
      (OPCompactMark Q K x p A ↔ ¬ CountDvd Q e o p V) ∧
      (OPPartnerMark Q e o L x A ↔ ¬ CountDvd Q e o p V) ∧
      ∃ c s t l b, DivisorRead Q e o n c s ∧ CountTotient Q e o n t ∧
        CountLength Q e o n l ∧ CountLength Q e o q b ∧ IntrinsicSum Q b e l ∧
        (OPColumnReturn Q e i x p ↔ ¬ CountDvd Q e o p V) ∧
        ((¬ CountDvd Q e o p V) ↔ SameRow Q l e) ∧
        ((¬ CountDvd Q e o p V) ↔ IntrinsicSum Q e e c) ∧
        ((¬ CountDvd Q e o p V) ↔ IntrinsicSum Q n e s) ∧
        ((¬ CountDvd Q e o p V) ↔ IntrinsicSum Q t e n) ∧
        ((¬ CountDvd Q e o p V) ↔ ∀ g, rc_count Q e o g → CountDvd Q e o g n →
          (CountDvd Q e o g W ↔ CountDvd Q e o g x))) ∧
    (∀ b, rc_count Q e o b →
    ∃ d c R, IntrinsicSum Q e e d ∧ rc_count Q e o c ∧ (¬ SameRow Q c o) ∧
      rc_count Q e o R ∧ (¬ SameRow Q R o) ∧
    ∀ m, rc_count Q e o m → Within Q e o R m →
    ∃ k u U z g V, am_mul Q e o c m k ∧ am_mul Q e o d k u ∧
      OPBatch Q e o d o k U ∧ rc_count Q e o z ∧
      (∀ p h, CountPrime Q e o p → CountDvd Q e o p U → am_mul Q e o p p h →
        CongruentCount Q e o h z p) ∧ IntrinsicSum Q z d g ∧ OPBatch Q e o g o k V ∧
    ∃ j x a n p h q A B, OPResidueBand Q e o k j ∧ am_mul Q e o d j x ∧
      Smaller Q e o b x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
      OPColumnReturn Q e i x n ∧ (¬ SameRow Q n o) ∧ OPFirstRow Q e o i x p ∧
      CountPrime Q e o p ∧ Smaller Q e o u p ∧ am_mul Q e o p p h ∧
      rc_count Q e o q ∧ am_mul Q e o p q n ∧ Smaller Q e o q p ∧
      (SameRow Q q e ∨ Smaller Q e o b q) ∧
      (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y b → SameRow Q y e) ∧
      pmv_pair Q A B ∧ A e p ∧
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
      RowMoved Q (rc_count Q e o) A n ∧
      CountDvd Q e o p U ∧ (¬ CountDvd Q e o h U) ∧ CountDvd Q e o p V ∧
      (CountDvd Q e o h V ↔ SameRow Q q e) ∧ (OPCompactMark Q K x p A ↔ CountDvd Q e o h V) ∧
      (OPPartnerMark Q e o L x A ↔ CountDvd Q e o h V) ∧
      ∀ t s F W, rc_count Q e o t → Smaller Q e o t p → am_mul Q e o z t s →
        IntrinsicSum Q s d F → OPBatch Q e o F o k W →
        CountDvd Q e o p W ∧ (CountDvd Q e o h W ↔ SameRow Q t q)) ∧
    (∀ b H, rc_count Q e o b → rc_count Q e o H → (¬ SameRow Q H o) →
    ∃ d r Z, IntrinsicSum Q e e d ∧ rc_count Q e o r ∧ (¬ SameRow Q r o) ∧ rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
    ∀ m, rc_count Q e o m → Within Q e o Z m →
    ∃ k u v, rc_count Q e o k ∧ am_mul Q e o d k u ∧ am_mul Q e o r m u ∧
      am_mul Q e o r u v ∧ Within Q e o m u ∧ Within Q e o u v ∧
    ∃ U z g V, OPBatch Q e o d o k U ∧ rc_count Q e o z ∧
      (∀ p h, CountPrime Q e o p → CountDvd Q e o p U → am_mul Q e o p p h →
        CongruentCount Q e o h z p) ∧ IntrinsicSum Q z d g ∧ OPBatch Q e o g o k V ∧
    ∃ q S P' Y, OPResidueBand Q e o m q ∧ OPRowProduct Q e o S H P' ∧
      (SameRow Q q e ∨ Smaller Q e o b q) ∧
      (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y b → SameRow Q y e) ∧
    am_mul Q e o P' P' Y ∧
    (CountDvd Q e o Y V ↔ SameRow Q q e) ∧
    (∃ s F W, am_mul Q e o z q s ∧ IntrinsicSum Q s d F ∧ OPBatch Q e o F o k W ∧ CountDvd Q e o Y W) ∧
    (∀ t s F W, rc_count Q e o t → Within Q e o t m → am_mul Q e o z t s →
      IntrinsicSum Q s d F → OPBatch Q e o F o k W → (CountDvd Q e o Y W ↔ SameRow Q t q)) ∧
    ∀ p, S p → CountPrime Q e o p ∧ Smaller Q e o v p ∧ CountDvd Q e o p U ∧
      ∃ j x a n, OPResidueBand Q e o k j ∧ am_mul Q e o d j x ∧
        Smaller Q e o b x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ am_mul Q e o p q n ∧
        OPColumnReturn Q e i x n ∧ (¬ SameRow Q n o) ∧ OPFirstRow Q e o i x p ∧
        (CountPrime Q e o n ↔ CountDvd Q e o Y V) ∧
        ∃ A B, pmv_pair Q A B ∧ A e p ∧
          ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
          RowMoved Q (rc_count Q e o) A n ∧
          (OPCompactMark Q K x p A ↔ CountDvd Q e o Y V) ∧
          (OPPartnerMark Q e o L x A ↔ CountDvd Q e o Y V)) ∧
    (∀ d b T a c j m z V v p q r h, IntrinsicSum Q e e d → rc_count Q e o b →
      OPChorusEntry Q e o d b T a c j m z V v p q →
      OPChorusEntry Q e o d b T a c j m z V v r h → CountCoprime Q e o q h →
      OPChorusHit Q e o d j m z p q ∧ OPChorusHit Q e o d j m z r h ∧
      ∃ x y n A B, rc_count Q e o x ∧ Smaller Q e o b x ∧ Smaller Q e o a x ∧ Within Q e o x c ∧
        CountDvd Q e o d x ∧ am_mul Q e o x x y ∧ IntrinsicSum Q y e n ∧ am_mul Q e o p q n ∧
        OPColumnReturn Q e i x n ∧ (¬ SameRow Q n o) ∧ OPFirstRow Q e o i x p ∧
        pmv_pair Q A B ∧ A e p ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
        RowMoved Q (rc_count Q e o) A n ∧
        ∀ t s, OPChorusHit Q e o d j m z p t → OPChorusHit Q e o d j m z r s →
          (CountPrime Q e o n ↔ CountDvd Q e o t s) ∧
          (OPCompactMark Q K x p A ↔ CountDvd Q e o t s) ∧
          (OPPartnerMark Q e o L x A ↔ CountDvd Q e o t s)) ∧
    (∀ d b h v (S : X → Prop), IntrinsicSum Q e e d →
        OPRowProduct Q e o S h v → (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) →
        (∀ p, S p → ∃ x n, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
          OPFirstRow Q e o i x p ∧ OPColumnReturn Q e i x n ∧ ¬ SameRow Q n o) ∧
        (OPNestAvoid Q e o d b S h ↔ ∃ p x A B, S p ∧ rc_count Q e o x ∧ Smaller Q e o b x ∧
          CountDvd Q e o d x ∧ OPFirstRow Q e o i x p ∧ pmv_pair Q A B ∧ A e p ∧
          OPCompactMark Q K x p A ∧ OPPartnerMark Q e o L x A)) ∧
    (∀ z b, rc_count Q e o z → (¬ SameRow Q z o) → rc_count Q e o b → (¬ SameRow Q b o) →
      ∃ x a n p q y s t u v' l m A B, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ CountEven Q e o x ∧
        CountDvd Q e o z x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ OPColumnReturn Q e i x n ∧
        OPFirstRow Q e o i x p ∧ CountPrime Q e o p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
        rc_count Q e o y ∧ CountDvd Q e o z y ∧ IntrinsicSum Q s y x ∧ IntrinsicSum Q x y t ∧
        am_mul Q e o b y u ∧ Smaller Q e o u x ∧ CountGCD Q e o s n q ∧ CountCoprime Q e o t n ∧
        OPColumnReturn Q e i y v' ∧ CountGCD Q e o v' n q ∧
        (∀ j r c, rc_count Q e o j → CountEven Q e o j → Smaller Q e o j x →
          OPColumnReturn Q e i j r → rc_count Q e o c → CountDvd Q e o c r →
          CountDvd Q e o c n → CountDvd Q e o c v') ∧
        CountLength Q e o n l ∧ CountLength Q e o q m ∧ IntrinsicSum Q m e l ∧
        (SameRow Q l e ↔ SameRow Q q e) ∧ (SameRow Q l e ↔ SameRow Q y o) ∧
        (SameRow Q l e ↔ ∀ c, rc_count Q e o c → CountDvd Q e o c n →
          (CountDvd Q e o c s ↔ CountDvd Q e o c t)) ∧
        pmv_pair Q A B ∧ A e p ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
        RowMoved Q (rc_count Q e o) A n ∧ (¬ RowMoved Q (rc_count Q e o) A z) ∧
        (OPCompactMark Q K x p A ↔ SameRow Q l e) ∧ (OPPartnerMark Q e o L x A ↔ SameRow Q l e)) ∧
    (∀ x p A B, rc_count Q e o x → rc_count Q e o p → pmv_pair Q A B → A e p →
      (OPCompactMark Q K x p A ↔ OPColumnReturn Q e i x p) ∧
      (OPPartnerMark Q e o L x A ↔ OPColumnReturn Q e i x p)) ∧
    (∀ z, rc_count Q e o z → (¬ SameRow Q z o) →
      ∃ x n p A B C E, rc_count Q e o x ∧ rc_count Q e o n ∧ CountEven Q e o x ∧
        pmv_pair Q A B ∧ A e n ∧ OPCompactMark Q K x n A ∧ OPPartnerMark Q e o L x A ∧
        pmv_pair Q C E ∧ C e p ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) C) ∧
        Inside (RowMoved Q (rc_count Q e o) A) (RowMoved Q (rc_count Q e o) C) ∧
        (¬ RowMoved Q (rc_count Q e o) A p) ∧ (¬ RowMoved Q (rc_count Q e o) C z) ∧
        (¬ RowMoved Q (rc_count Q e o) A z) ∧
        ¬ ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A)) ∧
    ((∀ z, rc_count Q e o z → (¬ SameRow Q z o) →
      ∃ x p A B, rc_count Q e o x ∧ pmv_pair Q A B ∧ A e p ∧
        OPCompactMark Q K x p A ∧ OPPartnerMark Q e o L x A ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
        ¬ RowMoved Q (rc_count Q e o) A z) ↔
    (∀ m, rc_count Q e o m → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n))

theorem op_laws (w : rw_marked Q e o f M D P) : OPLaws Q e o := by
  obtain ⟨d,a,b,two,dd,ae,pd,pb,_⟩ := root_examples w
  refine ⟨count_readings w,⟨d,a,b,two,dd,ae,pd,pb⟩,?_,
    (fun _ _ _ _ _ _ _ _ _ _ _ => op_chain_product w),
    (fun _ _ _ read perfect _ => op_force w read perfect),?_,fun _ => op_avoid w,
    fun _ _ _ => op_sieve w,fun _ _ _ _ _ _ _ _ => op_multiple_gap w,?_,?_,?_,?_,turn_exists w,?_⟩
  · intro j twice
    exact ⟨fun _ _ _ read odd => ⟨op_scan w twice odd read,op_perfect w twice odd read⟩,
      fun _ _ _ => op_square_odd w twice⟩
  · intro n c s read perfect
    have hn := (count_read_counts w read.2).1
    have ne : ¬ SameRow Q n e := by
      intro unit
      have se := (divisor_read_unique w read (readings_unit w).1 unit).2
      have even : CountEven Q e o e := ⟨n,hn,(ag_rows w am_refl am_refl se).mp perfect⟩
      exact even_predecessor_live w
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 even am_refl
    obtain ⟨p,hp,pn⟩ := count_prime_factor w hn read.1 ne
    refine ⟨⟨p,hp,pn⟩,fun _ => op_other w read perfect,?_⟩
    intro j twice odd
    obtain ⟨q,hq,qn,qp⟩ := op_other w read perfect hp pn
    obtain ⟨r,hr,rn,rq,rp⟩ := op_third w twice odd read perfect hq qn hp pn qp
    exact ⟨p,q,r,hp,pn,hq,qn,hr,rn,qp,rp,rq⟩
  · intro d' twice
    exact ⟨fun _ _ _ => op_square_read w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_exchange w twice,
      fun _ _ three four => ⟨fun _ _ _ => op_shape w twice three four,
        fun _ _ _ _ _ _ _ _ => op_shape_return w twice three four,
        fun _ _ _ => op_special w twice three four⟩,
      fun _ _ _ _ _ => op_prime_limit w twice,fun _ _ _ _ _ _ => op_outside w twice,
      fun _ => op_single_root w twice,
      (fun _ _ _ hx dx xx ae =>
        ⟨fun _ => op_earlier w twice hx dx xx ae,
          fun _ _ read perfect _ => op_perfect_history w twice hx dx xx ae read perfect,
          fun nx => ⟨op_history w twice hx nx dx xx ae,
            fun _ _ _ => op_previous_factors w twice hx nx dx xx ae⟩⟩),
      fun _ => op_far w twice⟩
  · intro _ _ _ twice three four
    exact ⟨fun _ _ _ _ _ _ _ _ => op_power_hit w,
      fun _ _ _ _ => op_incoming w twice,
      fun _ _ _ => op_exceptional w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_turn_hit w twice (op_four w twice three four),
      fun _ _ _ _ _ _ _ => op_both_removed w twice three four,
      fun _ => op_avoid_all w twice,
      fun _ _ _ _ _ => op_first w twice,
      fun _ _ _ _ _ => op_first_gcd w twice,
      fun _ => op_first_far w twice,
      fun _ _ _ _ => op_repeat_pattern w twice,
      op_full_hits w twice⟩
  · intro _ _ _ twice three four
    exact ⟨fun _ _ _ _ _ _ _ _ _ => op_coprime_product w,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_length_dvd w,
      fun _ _ _ _ _ _ _ _ => op_length_step w twice,
      fun _ _ _ _ _ _ => op_length_cofactor w twice,
      fun _ _ _ _ _ _ _ _ => op_minus_hit w twice,
      fun _ _ _ _ _ _ _ _ _ _ => op_minus_special w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_power_balance w twice,
      fun _ _ _ _ _ => op_five_source w twice three four,
      fun _ _ _ => op_four_primes w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_remove_group w twice three four,
      fun _ _ _ _ => op_next w twice,
      fun _ _ _ _ _ _ _ _ => op_reflection_gap w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_history_window w twice,
      fun _ _ _ _ _ => op_prescribe w twice⟩
  · intro _ _ _ twice three four
    exact ⟨fun _ _ _ _ => op_third_residue w twice three,
      fun _ _ _ _ _ _ => op_triple_descent w twice three,
      fun _ _ _ _ _ => op_triple_class w twice three,
      fun _ _ _ => op_nine_or_fourth w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_gap_product w twice,
      fun _ _ _ _ _ => op_mirror_pair w,
      fun _ _ _ _ _ _ => op_mirror_pair_gap w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_mirror_pair_bound w twice,
      fun _ _ _ _ _ _ => op_five_class w twice three four,
      fun _ _ => op_five_outside w twice three four,
      fun _ _ _ => op_partial w twice three four,
      fun _ _ _ _ => op_smaller_return w twice,
      fun _ _ _ _ _ => op_whole_cofactor w twice,
      fun _ _ _ => op_three_returns w twice,
      fun _ _ _ _ _ _ _ _ => op_supply_pair w,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_supply_triple w,
      fun _ _ _ => op_fourth w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_ten_window w twice three four,
      fun _ _ _ _ => op_reduced w,
      fun _ _ _ _ _ _ _ _ _ _ => op_completion w,
      fun _ _ _ => op_reduce_odd w twice three four,
      fun _ _ _ _ _ _ _ _ => op_rebuild w twice,
      op_odd_test w twice three four,
      fun _ _ _ _ _ _ => op_factor_gap w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_gap_sieve w twice,
      fun _ _ _ _ _ _ _ => op_half_column w twice,
      fun _ _ _ _ => op_gap_far w twice three four,
      fun _ _ => op_gap_counter w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_gap_exponent w,
      fun _ _ _ _ _ _ _ _ _ _ => op_return_exact w twice,
      fun _ _ _ _ _ _ _ _ _ _ => op_square_length w twice,
      fun _ _ _ _ _ _ _ => op_pure_scan w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_not_equal_power w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_common_prime w twice three four,
      fun _ _ _ _ _ _ _ => op_power_limit w twice three four,
      fun _ _ _ _ _ _ _ => op_power_square_limit w twice three four,
      fun _ _ _ _ _ _ _ _ => op_power_history w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_third_sieve w twice,
      fun _ _ => op_square_root_lift w twice,
      fun _ _ _ => op_lower_test w twice,
      op_lower_far w twice,
      fun _ _ => op_lower_miss w twice three four,
      fun _ _ _ _ => op_loose_count w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_square_cycle w twice,
      fun _ _ _ _ _ _ _ _ _ => op_double_special w twice three four,
      fun _ _ _ _ _ _ _ _ => op_double_scan w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_not_double_power w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_multiplier_three w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_three_full w twice three four,
      fun _ _ _ _ _ _ _ _ => op_three_powers w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_donor_three_dvd w twice three,
      fun _ _ _ _ _ _ => op_three_split w twice three,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_period_three w twice three,
      fun _ _ _ _ _ _ _ _ => op_third_repeat w twice three,
      fun _ _ _ _ _ _ _ _ _ => op_three_scan w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_not_three_power w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_multiplier_five w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_five_full w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_five_powers w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_lift_complete w twice,
      fun _ _ _ _ _ _ _ _ => op_lift_large w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_lift_range w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_lift_range_below w twice three four,
      fun _ _ _ => op_lift_window w twice,
      op_window_far w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_lift_step w twice,
      fun _ _ _ _ _ _ _ => op_lift_index w twice,
      fun _ _ => op_index_far w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_lift_exact w twice,
      fun _ _ _ _ => op_prime_return w,
      fun _ _ _ _ _ _ _ => op_period_prime_class w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_donor_prime_length w twice,
      fun _ _ _ _ _ _ _ _ _ _ => op_donor_five_dvd w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_period_five w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_five_length_cube w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_prime_repeat w,
      fun _ _ _ _ _ _ _ => op_five_split w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_five_scan w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_not_five_power w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_multiplier_six w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_triple_limit w twice three four,
      fun _ _ _ _ _ _ _ _ => op_cube_limit w,
      fun _ _ _ _ _ _ => op_cube_test w,
      fun _ _ _ _ _ => op_cube_equal w,
      op_cube_far w,
      fun _ _ _ _ _ _ _ _ => op_power_class w twice three four,
      fun _ => op_cube_obstruction w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_donor_compare w twice three,
      fun _ _ _ _ _ _ _ _ => op_prime_cubic w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_class_whole w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_class_test w,
      fun _ _ _ _ _ _ _ _ _ => op_class_family w,
      fun _ => op_class_far w,
      fun _ _ => op_class_conflict w twice three four,
      fun _ _ _ => op_relative w,
      fun _ _ _ _ => op_image_far w,
      fun _ _ _ _ _ _ _ => op_image_prescribe w,
      fun _ _ _ _ _ _ _ => op_image_cost w,
      fun _ _ _ _ _ _ => op_cycle_exact w twice three four,
      fun _ _ _ _ _ _ => op_cycle_close w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_prime_sevenths w twice three four,
      fun _ _ _ _ _ _ _ => op_diagonal w,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_shift_diagonal w,
      fun _ _ _ => op_column_unique w twice,
      fun _ _ _ _ _ => op_gap_transport w,
      fun _ _ _ => op_gap_reduce w twice,
      fun _ _ _ => op_gap_generation w twice,
      fun _ _ _ => op_gap_choice w twice,
      fun _ _ _ => op_gap_column w twice,
      op_gap_unbounded w twice,
      fun _ _ _ _ _ _ _ _ _ _ => op_gap_excluded w twice three,
      fun _ _ => op_gap_escape w twice three,
      fun _ _ _ => op_gap_interval w,
      fun _ _ _ _ => op_gap_transfer w,
      fun _ _ _ _ _ _ _ _ _ => op_donor_length_free w twice,
      fun _ _ _ _ _ _ _ => op_pure_period w twice,
      fun _ _ _ _ _ _ _ _ _ => op_cycle_once w twice,
      fun _ _ _ _ _ _ => op_cube_donor w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_cycle_two w twice,
      fun _ _ _ _ _ _ => op_cube_two w twice three four,
      fun _ _ _ r read => op_weight_scan w read r,
      fun _ _ _ _ _ _ _ _ _ => op_weight_correction w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_cycle_weight w twice,
      fun _ _ _ _ _ _ => op_cube_weight w twice three four,
      fun _ _ _ _ _ => op_weight_lengths w,
      fun _ _ _ _ _ _ _ _ _ => op_exact_four w twice three four,
      fun _ _ _ _ _ _ => op_cycle_floor w twice three four,
      fun _ _ _ _ _ _ => op_prime_narrow w twice three four,
      fun _ _ _ => op_off_exact w,
      fun _ _ _ _ _ _ _ _ _ => op_off_quadratic w twice three,
      fun _ _ _ => op_off_single w,
      fun _ _ _ _ _ => op_band_prime w,
      fun _ => op_band_value w,
      fun _ _ _ _ _ => op_band_test w,
      fun _ _ _ _ _ _ _ => op_band_transfer w,
      op_band_unbounded w,
      fun _ _ _ _ _ _ _ _ _ => op_pure_length w twice,
      fun _ _ _ _ _ _ _ _ _ => op_length_pair w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_length_repeat w twice,
      fun _ _ _ _ _ _ _ _ => op_idempotent_sum w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_cycle_index w,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_cycle_class w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_cycle_base w,
      fun _ _ _ _ _ _ => op_cube_index w twice three four,
      fun _ => op_projector_exists w,
      fun _ _ => op_projector_live w,
      fun _ _ _ _ _ _ _ => op_projector_split w,
      fun _ _ _ _ _ => op_projector_nonzero w,
      fun _ _ _ _ _ => op_projector_unit w,
      fun _ _ _ _ _ _ => op_projector_transfer w,
      fun _ _ _ _ _ _ => op_projector_small w,
      fun _ _ _ _ _ _ _ _ => op_projector_stable w,
      fun _ => op_projector_window w twice three four,
      fun _ _ _ _ => op_projector_end w,
      fun _ _ _ _ _ _ _ => op_projector_fifth w twice three four,
      op_projector_unbounded w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_repeated_size w,
      fun _ _ _ _ _ _ _ _ _ _ => op_repeated_return w,
      fun _ _ _ _ _ _ _ _ => op_orbit_bound w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_orbit_donor w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_orbit_repeat w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_cycle_impossible w twice three four,
      fun _ _ => op_no_cycle w twice three four,
      fun _ _ _ _ _ _ => op_prime_strict w twice three four,
      fun _ _ _ => op_batch_exists w,
      fun _ _ _ _ => op_batch_live w,
      fun _ _ _ _ _ _ _ _ _ => op_batch_include w,
      fun _ _ _ _ _ => op_batch_hit w,
      fun _ _ _ _ _ _ _ _ => op_batch_once w twice,
      fun _ _ _ _ _ _ => op_batch_gcd w,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_batch_extract w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_batch_unit w,
      fun _ => op_double_band_exists w twice,
      fun _ _ _ _ => op_double_band_hit w twice three four,
      fun _ _ _ _ _ _ => op_double_band_keep w twice,
      fun _ => op_double_band_unbounded w twice three four,
      fun _ _ _ _ _ _ => op_double_band_window w twice,
      fun _ _ _ _ _ => op_double_band_separate w twice,
      fun _ => op_first_row_far w,
      fun _ => op_first_row_split w,
      fun _ _ _ _ _ _ _ => op_fact_dvd w,
      fun _ _ _ _ _ _ _ _ => op_batch_lower w twice,
      fun _ _ _ _ _ _ _ => op_batch_ceiling w,
      fun _ _ _ _ _ _ => op_peak_product w,
      fun _ _ => op_part_miss w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_scan_fresh w twice,
      fun _ => op_first_ratio w,
      fun _ _ _ _ _ _ _ _ => op_carry_bound w twice three,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_carry_donor w twice three,
      fun _ _ _ _ _ _ _ _ _ _ => op_carry_cycle w twice three,
      fun _ _ _ _ _ _ => op_mixed_split w twice three,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_repeat_mixed w twice three,
      fun _ _ _ _ _ _ _ _ _ _ => op_third_carry w twice three,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_mixed_cycle w twice three,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_mixed_five w twice three,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_mixed_strict w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_mixed_cube w twice three four,
      fun _ => op_cover_first w,
      fun _ => op_cover_motions w,
      fun _ _ _ _ _ _ _ _ _ _ => op_five_exception w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_six_split w twice three,
      fun _ _ _ _ _ _ _ _ _ _ => op_six_strict w twice three four,
      fun _ _ _ _ _ _ _ _ => op_six_cube w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_silent_step w twice three four,
      fun _ => op_silent_far w twice three four,
      fun _ _ _ _ _ => op_silent_peak w twice,
      fun _ _ _ _ _ _ _ _ _ => op_pascal_size w twice,
      fun _ _ _ => op_short_cover w twice three four,
      fun _ _ _ _ _ _ _ => op_cover_cube w twice three,
      fun _ => op_cover_select w twice three four,
      fun _ _ _ => op_wide_prime w twice three four,
      fun _ _ _ _ => op_wide_input w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_quint_cycle w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_quint_min w twice three four,
      fun _ _ _ _ _ _ _ _ => op_seven_cube w twice three four,
      fun _ _ _ _ _ _ _ => op_grid_square_reverse w,
      fun _ _ _ _ _ _ _ => op_grid_dist_move w,
      fun _ _ _ _ _ _ _ => op_grid_dist_unique w,
      fun _ _ _ _ _ _ => op_grid_fact w,
      fun _ _ _ => op_grid_exists w,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_grid_visible w twice three four,
      fun _ _ _ _ _ _ _ => op_grid_mass w twice three four,
      fun _ => op_grid_uniform w twice three four,
      fun _ _ _ => op_grid_prime w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_hept_cycle w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_hept_min w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_nine_cube w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi => op_cell_test w hi twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_inside_quotient w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_inside_batch w twice three four,
      fun _ => op_inside_landau w twice three four,
      fun _ _ _ _ _ _ _ _ => op_quad_cube w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_tri_cycle w twice three four,
      fun _ _ => op_lift_batch_all w twice,
      op_lift_batch_landau w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_stair_multiplier w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_stair_limit w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_sept_nine w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_sept_limit w twice three four,
      fun _ _ _ _ _ _ _ => op_many_supply w twice three four,
      fun _ _ _ _ _ _ _ => op_many_equal w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_many_fan w twice three four,
      fun _ _ => op_many_cross w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_nona_multiplier w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_nona_limit w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_prime_scale w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_prime_scale_exact w twice three four,
      fun _ _ => op_nest_block w twice three four,
      fun _ _ => op_nest_almost w twice three four,
      fun _ _ _ _ => op_nest_sharp w twice,
      fun _ _ _ _ => op_nest_unit w twice,
      op_nest_landau w twice,
      fun _ _ _ _ _ _ _ _ => op_span_order w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_span_not_prime w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_span_composite w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_space_pair w twice,
      fun _ => op_space_window w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_deca_ten w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_deca_multiplier w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_deca_limit w twice three four,
      fun _ => op_chorus_window w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_chorus_hit w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_chorus_compare w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_chorus_common w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_chorus_return w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_fort_miss w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_fort_multiplier w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_fort_sum w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_fort_pair w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_fort_limit w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_sift_cost_two w twice,
      fun _ _ _ _ _ _ _ _ _ _ => op_sift_list w twice,
      fun _ _ _ _ _ _ _ _ _ => op_sift_list_scale w twice,
      fun _ => op_sift_window w twice three four,
      op_sift_after w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_quin_force w twice three,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_quin_obstruction w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_quin_exclude w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_quin_multiplier w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_quin_sum w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_quin_limit w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_oct_miss w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_oct_multiplier w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_oct_sum w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_oct_limit w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_spacing_gcd w twice,
      fun _ _ _ _ _ => op_spacing_exists w twice,
      fun _ _ _ _ _ _ => op_spacing_read w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_spacing_triple w,
      fun _ _ _ _ _ => op_spacing_triangle_exists w twice,
      fun _ _ _ _ _ _ _ => op_spacing_triangle_read w twice,
      op_spacing_after w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_class_seven_obstruction w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_class_seven_exclude w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_class_eleven_miss w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_class_multiplier w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_class_sum w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_class_limit w twice three four,
      fun _ => op_contact_least w,
      fun _ _ _ _ _ => op_contact_decide w twice,
      fun _ _ _ _ => op_contact_minimum w twice,
      fun _ _ _ _ _ => op_contact_unique w,
      fun _ _ _ _ _ => op_contact_distance_tests w,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_contact_distances w twice,
      fun _ _ _ _ _ _ _ => op_contact_bounds w,
      fun _ _ _ _ _ => op_contact_strict w,
      fun _ _ _ _ _ _ => op_contact_miss w twice,
      op_contact_window w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_fifth_length_general w twice three four,
      fun _ _ _ => op_fifth_signs w twice three four,
      fun _ _ _ _ _ => op_fifth_class w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_fifth_read w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_fifth_obstruction w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_fifth_exclude w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_fifth_multiplier w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_fifth_sum w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_fifth_limit w twice three four,
      fun _ => op_fork_prime w twice,
      fun _ _ _ _ _ => op_fork_lift w,
      fun _ _ _ _ => op_fork_count w twice,
      fun _ _ _ _ _ _ => op_fork_even w twice,
      fun _ _ _ _ _ => op_fork_mark w,
      fun _ _ _ _ _ _ _ _ _ => op_fork_rare w twice,
      fun _ _ _ _ _ => op_fork_history w twice,
      fun _ _ _ _ _ _ _ _ => op_fork_contact w twice,
      op_fork_window w twice,
      fun _ _ _ _ => op_five_supply_prime w twice three four,
      fun _ _ _ _ _ _ _ _ => op_five_supply w twice three four,
      fun _ _ _ _ => op_five_thirty_read w twice three four,
      fun _ _ _ _ _ _ => op_five_eleven_read w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_five_balance w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_five_family w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_five_sixth w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_trio_small w,
      fun _ _ _ _ _ _ _ _ _ => op_trio_power w twice,
      fun _ _ _ _ => op_trio_lift w twice,
      fun _ _ _ _ _ => op_trio_roots w twice,
      fun _ _ _ _ _ _ => op_trio_below w,
      fun _ _ _ _ _ _ => op_trio_window w twice,
      fun _ _ _ _ _ => op_trio_bound w twice,
      fun _ _ _ _ => op_trio_marks w twice,
      fun _ _ => op_trio_gather w twice three four,
      op_trio_landau w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_share_pure w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_share_perfect w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_share_donor w twice,
      fun _ _ _ _ _ _ _ _ _ => op_share_descent w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_share_limit w twice,
      fun _ => op_clean_decide w,
      fun _ _ _ => op_clean_norm w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_clean_cost_two w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_clean_tail w twice,
      fun _ => op_clean_window w twice three four,
      fun _ => op_clean_gather w twice three four,
      fun _ => op_clean_far w,
      fun _ _ _ _ _ _ _ _ => op_cap_fold w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_cap_return_pair w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_cap_mixed w twice,
      fun _ => op_cap_short w twice,
      fun _ _ => op_cap_long w twice,
      fun _ => op_cap_fixed w twice,
      fun _ => op_cap_band w twice,
      fun _ _ _ _ _ _ _ _ _ _ => op_cap_transfer w twice,
      fun _ => op_cap_beyond w twice,
      fun _ => op_log_window w twice three four,
      fun _ => op_log_gather w twice three four,
      fun _ _ _ _ _ => op_solo_local_pair w,
      fun _ _ _ _ => op_solo_marks w twice,
      fun _ _ _ _ _ _ => op_solo_gather w twice,
      op_log_far w twice,
      op_log_power w twice,
      op_solo_landau w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_scale_bound w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_scale_linear w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_scale_remainder w twice,
      fun _ _ _ => op_tail_rows w,
      fun _ _ _ _ _ => op_tail_cases w,
      fun _ _ => op_tail_small w,
      fun _ _ _ _ _ _ _ _ => op_tail_slope w,
      fun _ _ _ _ _ _ _ _ => op_tail_point w,
      fun _ _ _ _ => op_tail_perfect w,
      fun _ _ => op_isolate_step w twice three four,
      fun _ _ => op_isolate_once w twice three four,
      fun _ => op_isolate_few w twice three four,
      fun _ => op_isolate_many w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_pure_tail w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_focus_read w twice,
      fun _ _ => op_focus_many w twice three four,
      fun _ => op_focus_cube w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ => op_focus_prime w,
      fun _ _ _ _ _ _ _ => op_focus_unit w,
      fun _ _ => op_focus_return w twice three four,
      op_rough_window w twice three four,
      op_rough_far w twice,
      fun _ _ _ _ _ _ _ _ => op_residue_parts w twice,
      fun _ _ _ _ _ _ _ _ => op_residue_bound w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_residue_exact w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_orbit_limit w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_orbit_short w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_orbit_mark w twice,
      fun _ _ => op_orbit_far w twice three four,
      fun _ _ _ _ _ _ _ _ => op_first_branch w twice,
      fun _ _ _ _ _ _ _ _ => op_first_link w,
      fun _ _ => op_first_family w twice,
      fun _ _ _ _ _ _ _ _ _ => op_shift_lower w twice,
      fun _ _ _ _ _ _ _ _ _ _ => op_shift_charge w,
      fun _ _ _ _ _ _ _ => op_shift_prime w twice three four,
      fun _ _ _ _ _ _ _ => op_shift_select w twice,
      fun _ _ _ _ _ => op_shift_lift w twice,
      fun _ _ => op_shift_edge w twice,
      fun _ _ _ _ _ _ => op_shift_parent w twice,
      fun _ _ _ _ => op_shift_unique w twice,
      fun _ _ _ => op_shift_root w twice,
      fun _ _ _ => op_shift_path w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_shift_depth w twice,
      fun _ => op_shift_origin w twice,
      op_shift_landau w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_orbit_sign w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_orbit_ratio w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_orbit_unit_length w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_orbit_length w twice,
      fun _ => op_orbit_uniform w twice,
      fun _ _ => op_orbit_tail w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_mixed_sign w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_mixed_prime w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_mixed_cut w twice,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_mixed_small w twice,
      fun _ _ _ _ => op_mixed_part w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_mixed_common w twice three,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_mixed_weight w twice three,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_mixed_power w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_mixed_rows w twice three,
      fun _ _ => op_mixed_far w twice three four,
      fun _ _ => op_mixed_separation w twice three four,
      fun _ _ _ _ _ _ => op_exact_adjust w twice,
      fun _ _ _ _ _ _ => op_exact_free w twice,
      fun _ _ _ _ _ => op_exact_tests w,
      fun _ _ _ _ _ _ => op_exact_gcd w,
      fun _ _ _ _ _ _ => op_exact_transfer w twice,
      fun _ _ _ _ _ _ _ => op_exact_pair w twice,
      fun _ _ _ _ _ => op_exact_split w twice,
      fun _ _ _ _ _ => op_exact_decide w twice,
      op_exact_landau w twice,
      fun _ _ => op_cubic_far w twice three four,
      fun _ => op_cubic_uniform w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_raise_nine w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_raise_length w twice three,
      fun _ _ _ _ _ _ _ _ _ => op_raise_high w,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => op_raise_miss w twice,
      fun _ _ => op_raise_eleven w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ => op_raise_split w twice three,
      fun _ _ _ _ _ => op_raise_cycle w twice three,
      fun _ _ _ _ _ => op_raise_select w twice three four,
      fun _ _ _ _ _ _ => op_raise_far w twice three four,
      fun _ => op_raise_uniform w twice three four,
      fun _ _ _ _ _ _ _ _ _ => op_close_sum w twice three,
      fun _ _ _ _ _ _ _ _ => op_close_factor w twice three,
      fun _ _ _ _ _ _ _ _ _ _ => op_close_step w,
      fun _ _ _ _ => op_close_read w twice three four,
      fun _ _ _ _ _ _ _ _ => op_close_unique w,
      fun _ _ _ _ _ _ _ => op_close_next w twice three four,
      fun _ _ _ _ _ _ => op_close_four w twice three four,
      fun _ _ _ _ _ _ _ => op_close_path_bounds w twice three four,
      fun _ _ _ => op_ahead_split w,
      fun _ _ _ _ _ _ _ _ => op_ahead_compare w twice three,
      fun _ _ _ _ _ _ _ _ => op_ahead_reflect w twice three,
      fun _ _ _ _ => op_ahead_witness w twice three,
      fun _ _ _ _ _ _ => op_ahead_first w twice,
      fun _ _ _ => op_ahead_next w twice,
      fun _ _ _ _ _ => op_ahead_unique w,
      fun _ _ _ _ _ => op_ahead_prime w twice,
      fun _ _ _ _ _ => op_ahead_decide w twice three,
      op_ahead_landau w twice three,
      fun _ _ _ _ _ _ _ _ _ _ => op_ahead_gap w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => op_ahead_upper w twice,
      fun _ _ _ => op_ahead_far w twice,
      fun _ _ _ => op_ahead_delay w twice three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_donor_triple w twice three,
      fun _ _ _ _ _ _ _ _ _ => op_donor_double w twice three four,
      fun _ _ _ _ _ _ => op_single_cube w twice three four,
      fun _ _ _ _ _ _ => op_prime_below w twice three four,
      fun _ => op_return_center w⟩
  exact fun _ hi => ⟨
      fun _ => op_column_exists w hi,
      fun _ _ _ _ => op_first_diamond w hi,
      fun _ => op_cover_rows w hi,
      fun _ => op_center_ratio w hi,
      fun _ _ _ _ _ => op_shared_image w hi,
      fun _ _ _ => op_center_only w hi,
      fun _ _ _ _ _ _ => op_first_center w hi,
      fun _ _ _ _ => op_first_shared w hi,
      fun _ _ _ => op_center_agreement w hi,
      fun _ => op_center_split w hi,
      op_center_landau w hi,
      fun _ _ _ => op_column_return w hi,
      fun _ _ _ _ _ => op_first_row_test w hi,
      fun _ _ _ _ => op_first_row_unique w hi,
      fun _ _ _ _ => op_first_row_whole w hi,
      fun _ _ _ _ => op_first_row_faces w hi,
      op_first_row_return w hi,
      fun _ _ _ _ _ _ _ _ _ => op_face_product w hi,
      fun _ _ _ _ _ _ _ _ => op_face_realize w hi,
      fun _ _ _ _ _ _ _ _ _ _ => op_face_class w hi,
      fun _ _ _ _ _ _ => op_face_only w hi,
      fun _ _ _ _ => op_face_far w hi,
      fun _ => op_face_unbounded w hi,
      fun _ _ _ _ _ => op_face_transfer w hi,
      fun _ _ _ _ _ => op_off_transfer w hi,
      fun _ _ _ _ _ _ => op_row_diamond w hi,
    fun _ _ _ _ _ _ _ _ _ => op_row_cube w hi,
    fun _ _ _ _ _ _ _ _ => op_diamond_scan w hi,
    fun _ _ _ _ _ _ _ _ _ _ => op_cube_scan w hi,
    fun _ => op_scans_far w hi,
    fun _ _ _ _ _ => op_via_split w hi,
    fun _ _ _ _ _ => op_via_test w hi,
    fun _ => op_via_far w hi,
    fun _ _ _ _ _ _ _ _ => op_lift_product w hi,
    fun _ _ _ _ _ _ _ _ => op_prime_cube_orders w hi,
    fun _ _ => op_prime_cube_far w hi,
    fun _ _ _ _ _ _ _ => op_lift_face_exists w hi,
    fun _ _ _ _ => op_dichotomy w hi,
    fun _ _ _ _ hx xx ae xi => ⟨fun _ _ _ _ _ _ => op_product w hi hx xx ae xi,
      fun _ _ _ => op_pair w hi hx xx ae xi,fun _ _ => op_repeated w hi hx xx ae xi⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ => op_nested w hi,
    fun _ _ _ _ _ _ _ _ _ _ => op_short_window w hi,
    fun _ _ _ _ _ _ _ => op_repeat w hi,
    (op_windows w hi).1,(op_windows w hi).2,
    fun _ _ _ _ => op_line w hi,fun _ _ _ _ => op_divisors w hi,op_unbounded w hi⟩

theorem op_dual_laws {K L : X → X → X → Prop} (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : OPDualLaws Q e o K L :=
  fun _ hi => ⟨op_grid_motion w kr lr hi,op_inside_motion w kr lr hi,op_lift_batch_motion w kr lr hi,op_many_motion w kr lr hi,op_chorus_motion w kr lr hi,op_nest_motion w kr lr hi,op_wide_motion w kr lr hi,op_dual_test w kr lr hi,op_dual_strict w kr lr hi,op_dual_landau w kr lr hi⟩

theorem op_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      OPLaws Q e o ∧ hs_member K L (OPLaws Q e o) ∧
      OPDualLaws Q e o K L ∧ hs_member K L (OPDualLaws Q e o K L) ∧
      ∃ a U V b c, OPNames Q o a a ∧ rax_solution (OPNames Q o) a U V ∧
        Origin (OPNames Q o) b ∧ (∀ u, Contact.A (OPNames Q o) u b) ∧
        Contact.Row (OPNames Q o) c b ∧ ¬ c = b := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kr,lr⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have laws := op_laws w
  have dual := op_dual_laws w kr lr
  exact ⟨o,_,_,ra_origin w,sol,laws,(hs_member_rule sol _).mp laws,
    dual,(hs_member_rule sol _).mp dual,
    op_name_repeat ee (ra_origin w) given.2.1 given.2.2⟩

theorem op_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
        OPLaws Q e o ∧ hs_member K L (OPLaws Q e o) ∧
        OPDualLaws Q e o K L ∧ hs_member K L (OPDualLaws Q e o K L) ∧
        ∃ b c, Origin Q b ∧ (∀ u, Contact.A Q u b) ∧ Contact.Row Q c b ∧ ¬ c = b := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,_,_,_,_,_,_,_,_,a,U,V,b,c,aa,same,blank,axis,cb,diff⟩ := (op_return (polar_recover sol ee)).2 e ee
  obtain ⟨z,K,L,orig,s,laws,recorded,dual,seen,_⟩ := (op_return (polar_recover same aa)).2 a aa
  exact ⟨X → X,OPNames Q o,a,z,K,L,aa,orig,s,laws,recorded,dual,seen,b,c,blank,axis,cb,diff⟩

#print axioms OPLaws
#print axioms OPDualLaws
#print axioms op_laws
#print axioms op_dual_laws
#print axioms op_return
#print axioms op_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
