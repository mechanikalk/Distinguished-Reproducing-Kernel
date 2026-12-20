import OPFirstRowReturn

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
        ∀ i, Turn Q e o i → OPFirstRow Q e o i x p ∧ ¬ OPColumnReturn Q e i x p)) ∧
  (∃ i, Turn Q e o i) ∧
  ∀ i, Turn Q e o i →
    (∀ x, rc_count Q e o x →
      ∃ n, OPColumnReturn Q e i x n ∧ ∀ p, OPColumnReturn Q e i x p → SameRow Q n p) ∧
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
      fun _ => op_first_row_split w⟩
  exact fun _ hi => ⟨
      fun _ => op_column_exists w hi,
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

theorem op_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      OPLaws Q e o ∧ hs_member K L (OPLaws Q e o) ∧
      ∃ a U V b c, OPNames Q o a a ∧ rax_solution (OPNames Q o) a U V ∧
        Origin (OPNames Q o) b ∧ (∀ u, Contact.A (OPNames Q o) u b) ∧
        Contact.Row (OPNames Q o) c b ∧ ¬ c = b := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have laws := op_laws w
  exact ⟨o,_,_,ra_origin w,sol,laws,(hs_member_rule sol _).mp laws,
    op_name_repeat ee (ra_origin w) given.2.1 given.2.2⟩

theorem op_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
        OPLaws Q e o ∧ hs_member K L (OPLaws Q e o) ∧
        ∃ b c, Origin Q b ∧ (∀ u, Contact.A Q u b) ∧ Contact.Row Q c b ∧ ¬ c = b := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,_,_,_,_,_,_,a,U,V,b,c,aa,same,blank,axis,cb,diff⟩ := (op_return (polar_recover sol ee)).2 e ee
  obtain ⟨z,K,L,orig,s,laws,recorded,_⟩ := (op_return (polar_recover same aa)).2 a aa
  exact ⟨X → X,OPNames Q o,a,z,K,L,aa,orig,s,laws,recorded,b,c,blank,axis,cb,diff⟩

#print axioms OPLaws
#print axioms op_laws
#print axioms op_return
#print axioms op_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
