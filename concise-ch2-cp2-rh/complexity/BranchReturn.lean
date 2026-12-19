import BranchDifferent

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- Start at the direction test in the return datum. Recover what a
    shared contact fixes, what still varies and what whole-row return
    preserves. All conclusions concern the same selected pair. -/
theorem complexity_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o f K L, Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∀ i, (hs_unit K i ↔ SameRow Q e i) ∧ (hs_unit L i ↔ SameRow Q e i)) ∧
      (¬ Links K e e ∧ Links L e e) ∧
      ((∀ x y, Q x y ↔ Links L x y) ∧
        (∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links L x t ↔ Links K x u) ∧
        (∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) ∧
        (∀ x y, ReadThrough Q (Links K) (Links K) x y ↔ Q x y)) ∧
      (∀ T,
          let face := (∀ i j, T i j ↔ Links K i j) ∨ (∀ i j, T i j ↔ Links L i j)
          (((SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
            ∀ S, SameViews Q S → ∀ t, Contact.A Q e t →
              (S e t ↔ ReadThrough Q T (ReadThrough Q S T) e t)) ↔ face) ∧
          (face → SameViews Q T ∧ ∀ S, SameViews Q S → ∀ i j,
            ReadThrough Q T (ReadThrough Q S T) i j ↔ S i j)) ∧
      (∀ x, ∃ a b, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
        ∀ y, SameRow Q x y ↔ ap_value Q e o y e a ∧ ap_value Q e o y f b) ∧
      (∀ b, Aligned Q e b →
        ∃ t, Q e t ∧ ap_value Q e o t f b ∧
          ∀ u, SameRow Q t u ↔ Q e u ∧ ap_value Q e o u f b) ∧
      (∀ x y,
        let shared := fun p =>
          (∃ b, ap_value Q e o x p b ∧ ap_value Q e o y p b) ∧
          ∀ t b, ap_value Q e o x t b → ap_value Q e o y t b → ap_value Q e o p t b
        ∃ p a, shared p ∧ (∀ r, shared r ↔ SameRow Q p r) ∧ ap_value Q e o p p a ∧
          ((Origin Q p ∧ (¬ ∃ t, Links L x t ∧ Links L y t) ∧
                         (¬ ∃ u, Links K x u ∧ Links K y u)) ∨
           (¬ SameRow Q a o ∧ ∃ t u, am_mul Q e o a t p ∧ IntrinsicSum Q t u o ∧
             (∀ v, am_mul Q e o a v p → SameRow Q t v) ∧
             Links L x t ∧ Links L y t ∧ Links K x u ∧ Links K y u ∧
             (SameRow Q x y ∨ (¬ Contact.A Q x y ∧ ∀ A : X → Prop,
               ((∃ v, Links L x v ∧ Links L y v ∧ ∀ z, A z → Links L z v) ↔
                 ∀ z, A z → Links L z t) ∧
               ((∃ v, Links K x v ∧ Links K y v ∧ ∀ z, A z → Links K z v) ↔
                 ∀ z, A z → Links K z u)))))) ∧
      (∀ R, SameViews Q R → (∃ t, R e t) ∧ ∀ x t, R x t →
        (∀ S, SameViews Q S → (S x t ↔ ∀ u v, R u v ↔ S u v)) ∧
        ∃ a b, ap_value Q e o x t b ∧ am_mul Q e o a b e ∧ ¬ SameRow Q b o ∧
          (∀ u v, R u v ↔ ap_value Q e o u v b) ∧
          (∀ u v, (∀ i, R u i ↔ Q v i) ↔ am_mul Q e o a u v) ∧
          (∀ c, am_mul Q e o c b e → SameRow Q a c) ∧
          (∀ u, ∃ v, am_mul Q e o a u v ∧ ∀ S, SameViews Q S →
             ∀ i, ReadThrough Q R S u i ↔ S v i)) ∧
      (∀ x, Contact.A Q e x →
        let returns := fun T =>
          (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
          ∀ S, SameViews Q S → ∀ t, Contact.A Q e t →
            (S x t ↔ ReadThrough Q T (ReadThrough Q S T) e t)
        (∃ T, returns T) ∧
        (∀ i, ∃ j, am_mul Q e o x i j ∧ ∀ T, returns T → ∀ S, SameViews Q S →
          ∀ t, ReadThrough Q T (ReadThrough Q S T) i t ↔ S j t) ∧
        ((Origin Q x ∧ ∀ T, returns T ↔ ∀ i j, ¬ T i j) ∨
         (¬ Origin Q x ∧ ∃ T U a b, returns T ∧ returns U ∧
           (∀ t, T e t ↔ Q a t) ∧ (∀ t, U e t ↔ Q b t) ∧
           IntrinsicSum Q a b o ∧ ¬ (∀ i j, T i j ↔ U i j) ∧
           ∀ V, returns V → (∀ i j, T i j ↔ V i j) ∨ (∀ i j, U i j ↔ V i j)))) ∧
      (let root := fun (R T : X → X → Prop) =>
         SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
       (∀ R, SameViews Q R →
         (∃ S T, root R S ∧ root R T ∧ ¬ (∀ i j, S i j ↔ T i j) ∧
           ∀ U, root R U → (∀ i j, S i j ↔ U i j) ∨ (∀ i j, T i j ↔ U i j)) ∧
         ∀ S T, root R S → root R T →
           ((∀ i j, ReadThrough Q S T i j ↔ R i j) ↔ (∀ i j, S i j ↔ T i j)) ∧
           ((∀ i j, ReadThrough Q S T i j ↔ ReadThrough Q R (Links K) i j) ↔
             ¬ (∀ i j, S i j ↔ T i j))) ∧
       ¬ ∃ F : (X → X → Prop) → X → X → Prop,
         (∀ R, SameViews Q R → root R (F R)) ∧
         ∀ R S T, SameViews Q R → SameViews Q S → SameViews Q T →
           (∀ i j, ReadThrough Q R S i j ↔ T i j) →
           ∀ i j, ReadThrough Q (F R) (F S) i j ↔ F T i j) ∧
      (∃ t, IntrinsicSum Q e e t ∧
         let stage := fun d x (T : X → X → Prop) =>
           SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
         let returns := fun x T =>
           (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
           ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
             (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)
         (∀ x T, stage e x T ↔ SameViews Q T ∧ ∀ i, T e i ↔ Q x i) ∧
         (∀ x, Contact.A Q e x → ¬ Origin Q x → ∀ T, stage t x T ↔ returns x T) ∧
         (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ x T,
           stage m x T ↔ SameViews Q T ∧ stage d x (ReadThrough Q T T)) ∧
         (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ x R,
           stage d x R ↔ ∃ T, stage m x T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j) ∧
         rc_count Q e o o ∧
         ∀ n, rc_count Q e o n → ∃ d, rpow_at Q e o t n d ∧
           rc_count Q e o d ∧ ¬ SameRow Q d o ∧
           (∀ m, rpow_at Q e o t n m → SameRow Q m d) ∧
           (∃ j m, IntrinsicSum Q n e j ∧ rc_count Q e o j ∧ ro_less Q e o n j ∧
             rpow_at Q e o t j m ∧ IntrinsicSum Q d d m ∧ ro_less Q e o d m) ∧
           (∀ a b x y p q u v, Aligned Q e a → Aligned Q e b →
              rpow_at Q e o a d x → rpow_at Q e o b d y →
              ap_value Q e o a a p → ap_value Q e o b b q →
              ap_value Q e o x x u → ap_value Q e o y y v →
              (SameRow Q p q ↔ SameRow Q u v)) ∧
           (∀ a x, Aligned Q e a → rpow_at Q e o a d x → (Q a a ↔ Q x x)) ∧
           ∀ x, Contact.A Q e x → ¬ Origin Q x →
             (∃ T, stage d x T) ∧
             ∃ I : X → (X → X → Prop) → Prop,
               (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ T, I i T) ∧
               (∀ T, stage d x T ↔ ∃ i, I i T) ∧
               ∀ i T, I i T → rc_count Q e o i ∧ ro_less Q e o i d ∧
                 ∀ j U, I j U → (SameRow Q i j ↔ ∀ s t, T s t ↔ U s t)) ∧
      (let J := fun x u => ∃ a b c d r s,
           am_star Q e o a c ∧ am_star Q e o b d ∧
           am_mul Q e o b f r ∧ IntrinsicSum Q a r x ∧
           am_mul Q e o d f s ∧ IntrinsicSum Q c s u
       J e e ∧ J o o ∧ J f f ∧
       (∀ x, ∃ u, J x u) ∧ (∀ x u, J x u → J u x) ∧
       (∀ a, Aligned Q e a → ∀ b, J a b ↔ am_star Q e o a b) ∧
       ∀ x y u v, J x u → J y v →
         (SameRow Q x y ↔ SameRow Q u v) ∧ (Q x y ↔ Q u v) ∧
         (∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z) ∧
         ∀ R, SameViews Q R → (R x y ↔ R v u)) ∧
      (let stage := fun d x (T : X → X → Prop) =>
         SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
       let root := fun (R T : X → X → Prop) =>
         SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
       let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
       let hit := fun T : X → X → Prop => ∃ z, T z z
       let closed := fun C : (X → X → Prop) → Prop =>
         ∀ R, C R → SameViews Q R ∧ fixed R ∧ ∃ T, C T ∧ root R T
       let Dg := fun R => SameViews Q R ∧ hit R
       let separates := fun R =>
         ∃ A : (X → X → Prop) → Prop,
           (∀ T U, (∀ i j, T i j ↔ U j i) → (A T ↔ A U)) ∧
           ∃ T, root R T ∧ A T ∧ ∀ U, root R U → A U → ∀ i j, T i j ↔ U i j
       ((∀ d x T, stage d x T → ∀ y, stage d y (fun i j => T j i) ↔ am_star Q e o x y) ∧
        ∀ R, SameViews Q R → ∃ x, (∀ i, R e i ↔ Q x i) ∧
          (fixed R ↔ am_star Q e o x x) ∧ (hit R ↔ ro_real_square Q e o x) ∧
          ∀ t, IntrinsicSum Q e e t → ∀ n, rc_count Q e o n →
            ∃ j m, IntrinsicSum Q n e j ∧ rpow_at Q e o t j m ∧
              (∃ T, stage m x T) ∧
              (∀ T, stage m x T → (stage m x (fun i k => T k i) ↔ fixed R)) ∧
              ((∃ T, stage m x T ∧ fixed T) ↔ hit R) ∧
              (fixed R →
                ((∃ A : (X → X → Prop) → Prop,
                  (∀ T U, (∀ i k, T i k ↔ U k i) → (A T ↔ A U)) ∧
                  ∃ T, stage m x T ∧ A T ∧
                    ∀ U, stage m x U → A U → ∀ i k, T i k ↔ U i k) ↔ hit R)) ∧
              (hit R →
                ∃ S T, stage m x S ∧ stage m x T ∧ fixed S ∧ fixed T ∧ hit S ∧ ¬ hit T ∧
                  ¬ (∀ i j, S i j ↔ T i j) ∧
                  ∀ V, stage m x V →
                    (fixed V ↔ (∀ i j, S i j ↔ V i j) ∨ (∀ i j, T i j ↔ V i j)) ∧
                    (hit V ↔ ∀ i j, S i j ↔ V i j))) ∧
       (Dg Q ∧ closed Dg ∧
        (∀ R, Dg R ↔ ∃ C, closed C ∧ C R) ∧
        (∀ R, SameViews Q R → ∀ T, root R T → (fixed T ↔ hit R)) ∧
        ∀ R, Dg R → ∃ T, Dg T ∧ root R T ∧
          (∀ U, root R U → (hit U ↔ ∀ i j, T i j ↔ U i j)) ∧
          ∀ C, closed C → C R → ∃ U, C U ∧ root R U ∧ ∀ i j, T i j ↔ U i j) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, Dg R → ∃ x, (∀ i, R e i ↔ Q x i) ∧
          let reached := fun T => hit T ∧ ∃ n d, rpow_at Q e o t n d ∧ stage d x T
          reached R ∧ closed reached ∧
          (∀ n, rc_count Q e o n → ∃ d T, rpow_at Q e o t n d ∧ reached T ∧ stage d x T ∧
            ∀ U, stage d x U → (hit U ↔ ∀ i j, T i j ↔ U i j)) ∧
          ∀ C, closed C → C R → ∀ T, reached T → ∃ U, C U ∧ ∀ i j, T i j ↔ U i j) ∧
       (∀ R S, Dg R → Dg S → Dg (ReadThrough Q R S) ∧
          ∀ A B, root R A → root S B → hit A → hit B →
            Dg (ReadThrough Q A B) ∧ root (ReadThrough Q R S) (ReadThrough Q A B) ∧
            ∀ U, root (ReadThrough Q R S) U →
              (hit U ↔ ∀ i j, ReadThrough Q A B i j ↔ U i j)) ∧
       (∀ R, SameViews Q R → fixed R →
          (separates R ↔ hit R) ∧
          ∀ T, root R T → root R (fun i j => T j i) ∧ (fixed T ↔ hit R)) ∧
       (fixed (Links L) ∧ hit (Links L) ∧ separates (Links L) ∧
        fixed (Links K) ∧ ¬ hit (Links K) ∧ ¬ separates (Links K) ∧
        (∃ T, root (Links K) T) ∧
        (∀ T, SameViews Q T →
          let H := fun x y => ∀ i, T x i ↔ Q y i
          (root (Links K) T ↔ TableSelected K H) ∧ (root (Links K) T ↔ TableSelected L H)) ∧
        ∀ T, root (Links K) T →
          root (Links K) (fun i j => T j i) ∧ (∃ i, T e i ∧ ¬ T i e) ∧
          ∀ U, root (Links K) U → (∀ i j, T i j ↔ U i j) ∨ (∀ i j, T j i ↔ U i j))) ∧
      (let root := fun (R T : X → X → Prop) =>
         SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
       let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
       let hit := fun T : X → X → Prop => ∃ z, T z z
       let good := fun U => fixed U → hit U
       let row := fun (U : X → X → Prop) a => ∀ j, U e j ↔ Q a j
       let compute := fun i x a =>
         (∃ b r y, ap_value Q e o x x b ∧ ro_positive Q e o r ∧ am_mul Q e o r r b ∧
           IntrinsicSum Q x r y ∧
           ((SameRow Q y o ∧ ∃ s, ro_positive Q e o s ∧ am_mul Q e o s s r ∧ am_mul Q e o i s a) ∨
            (¬ SameRow Q y o ∧ ∃ z p d, am_star Q e o y z ∧ IntrinsicSum Q y z p ∧
              ro_positive Q e o d ∧ am_mul Q e o d d p ∧ am_mul Q e o a d y)))
       let run := fun i R u v =>
         ∃ x a z, row R x ∧ compute i x a ∧ am_mul Q e o a u z ∧ Q z v
       let build := fun I R u v => ∃ i, row I i ∧ run i R u v
       let next := run o
       let safe := fun R => SameViews Q R ∧ good R
       let stage := fun d x (T : X → X → Prop) =>
         SameViews Q T ∧ ∃ a, row T a ∧ rpow_at Q e o a d x
       let trace := fun (F : (X → X → Prop) → X → X → Prop) n =>
         ∀ R, ∀ C : X → (X → X → Prop) → Prop,
           (∀ j, SameRow Q j o → C j R) →
           (∀ j k U, rc_count Q e o j → IntrinsicSum Q j e k → C j U → C k (next U)) →
           C n (F R)
       (∀ R T, SameViews Q R → root R T → ∀ x a, row R x → row T a →
          ∀ b r y, ap_value Q e o x x b → ro_positive Q e o r → am_mul Q e o r r b →
            IntrinsicSum Q x r y →
            ap_value Q e o a a r ∧ ((¬ SameRow Q y o) ↔ good R) ∧
            ∀ z p, am_star Q e o y z → IntrinsicSum Q y z p →
              (∃ q, am_mul Q e o y y q ∧ am_mul Q e o x p q) ∧
              (∃ c, ap_value Q e o y y c ∧ am_mul Q e o p r c) ∧
              (¬ SameRow Q y o → ro_positive Q e o p)) ∧
       ((∀ x, ro_positive Q e o x ↔ ∃ R, SameViews Q R ∧ hit R ∧ row R x) ∧
        ∀ x a, (ro_positive Q e o a ∧ am_mul Q e o a a x) ↔
          ∃ R T, SameViews Q R ∧ hit R ∧ row R x ∧ root R T ∧ hit T ∧ row T a) ∧
       (∀ I, root (Links K) I → ∀ R, SameViews Q R →
          root R (build I R) ∧ good (build I R) ∧
          (∃ i x a, row I i ∧ row R x ∧ compute i x a) ∧
          ∀ i x a, row I i → row R x → compute i x a → row (build I R) a) ∧
       (∀ I, root (Links K) I → ∀ u v, build I (Links K) u v ↔ I u v) ∧
       (∀ I J, root (Links K) I → root (Links K) J →
          ∀ R S, SameViews Q R → SameViews Q S → (∀ u v, R u v ↔ S u v) →
            ((∀ u v, build I R u v ↔ build J S u v) ↔ (∀ u v, I u v ↔ J u v) ∨ good R)) ∧
       (∀ R, SameViews Q R →
          (∀ u v, next R u v ↔ ∀ I, root (Links K) I → build I R u v) ∧
          (good R ↔ ∃ i, next R e i) ∧
          (¬ good R → ∀ u v, ¬ next R u v)) ∧
       ((∀ R, safe R → root R (next R) ∧ good (next R)) ∧
        (∀ R S, safe R → safe S →
          ((∀ u v, next R u v ↔ next S u v) ↔ (∀ u v, R u v ↔ S u v)))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n, rc_count Q e o n →
          ∃ j m, IntrinsicSum Q n e j ∧ rpow_at Q e o t j m ∧
            ∃ F : (X → X → Prop) → X → X → Prop, trace F n ∧
              (∀ I, root (Links K) I → ∀ R, SameViews Q R →
                safe (F (build I R)) ∧ ∀ x, row R x → stage m x (F (build I R))) ∧
              (∀ I J, root (Links K) I → root (Links K) J → ∀ R S,
                SameViews Q R → SameViews Q S → (∀ u v, R u v ↔ S u v) →
                ((∀ u v, F (build I R) u v ↔ F (build J S) u v) ↔
                  (∀ u v, I u v ↔ J u v) ∨ good R)))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let flip := fun (A : X → X → Prop) i j => A j i
       let diag := fun A => ReadThrough Q A (flip A)
       let pos := fun A => SameViews Q A ∧ ∃ z, A z z
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let respects := fun (F : (X → X → Prop) → X → X → Prop) =>
         (∀ R, SameViews Q R → pos (F R)) ∧
         (∀ R S, SameViews Q R → SameViews Q S → equal R S → equal (F R) (F S)) ∧
         ∀ R S, SameViews Q R → SameViews Q S →
           equal (ReadThrough Q (F R) (F S)) (F (ReadThrough Q R S))
       let magnitude := fun A i j => ∃ B, root A B ∧ diag B i j
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let carries := fun A B => ∀ x y u v p q,
         move A x u → move A y v → ap_value Q e o x y p → ap_value Q e o u v q → move B p q
       let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
       (∀ R, SameViews Q R →
          pos (diag R) ∧ SameViews Q (flip R) ∧ equal (diag R) (diag (flip R)) ∧
          (∀ x, move R e x → ∀ p, move (diag R) e p ↔ ap_value Q e o x x p) ∧
          ∀ S, SameViews Q S → (carries R S ↔ equal (diag R) S)) ∧
       (respects diag ∧ equal (diag Q) Q ∧
        (∀ R, pos R → equal (diag R) (ReadThrough Q R R)) ∧
        (∀ R, pos R ↔ ∃ T, SameViews Q T ∧ equal (diag T) R) ∧
        ∀ R T, SameViews Q R → root R T → root (diag R) (diag T)) ∧
       (∀ R, SameViews Q R → pos (magnitude R) ∧ root (diag R) (magnitude R) ∧
          (∀ T, root R T → equal (diag T) (magnitude R)) ∧
          (∀ U, root (diag R) U → ((∃ z, U z z) ↔ equal (magnitude R) U)) ∧
          ((∃ z, R z z) ↔ equal (magnitude R) R)) ∧
       (respects magnitude ∧
        (∀ R S, SameViews Q R → SameViews Q S →
          (equal (magnitude R) (magnitude S) ↔ equal (diag R) (diag S))) ∧
        ∀ R, SameViews Q R → equal (magnitude R) (magnitude (flip R))) ∧
       (∀ F, respects F →
          ((∀ R, SameViews Q R → equal (F R) (F (flip R))) ↔
            (∀ R, SameViews Q R → equal (F R) (F (magnitude R)))) ∧
          ((∀ R, SameViews Q R → equal (F R) (magnitude R)) ↔
            (∀ R, SameViews Q R → equal (F R) (F (flip R))) ∧
            (∀ R, pos R → equal (F R) R))) ∧
       (∀ F, respects F → ∀ d R T, level d R T → level d (F R) (F T)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R T U, level d R T → level d R U → pos T → pos U → equal T U) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            (∃ T, level m R T) ∧
            (∀ T, level m R T → ∀ U, (pos U ∧ level d (magnitude R) U) ↔ equal (diag T) U) ∧
            (pos R → ∀ U, (pos U ∧ level d R U) ↔
              ∃ T, level m R T ∧ equal (diag T) U)) ∧
       ((∀ R S, SameViews Q R → SameViews Q S → ∃ A, edge R S A ∧
          ∀ B, edge R S B ↔ equal A B) ∧
        (∀ R S T A B, SameViews Q R → edge R S A → edge S T B →
          edge R T (ReadThrough Q A B)) ∧
        (∀ R S A B, SameViews Q R → edge R S A → edge S R B →
          equal (ReadThrough Q A B) Q ∧ equal (ReadThrough Q B A) Q) ∧
        (∀ R T, SameViews Q R → root R T → ∀ A, edge T R A ↔ equal T A)) ∧
       (∀ F, respects F →
          (∀ R S A, SameViews Q R → edge R S A → edge (F R) (F S) (F A)) ∧
          (∀ R S U V A B, SameViews Q R → SameViews Q U → edge R S A → edge U V B →
            equal (F R) (F U) → (equal (F S) (F V) ↔ equal (F A) (F B))) ∧
          (∀ R S A B, SameViews Q R → edge R S A → edge S R B →
            equal (ReadThrough Q (F A) (F B)) Q ∧ equal (ReadThrough Q (F B) (F A)) Q)) ∧
       (∀ F, respects F → ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R S T U, level d R T → level d S U →
            (equal (F R) (F S) ↔ equal (F T) (F U)) ∧
            (equal (F R) Q ↔ equal (F T) Q) ∧
            (∀ A B, edge R T A → edge S U B → equal (F R) (F S) → equal (F A) (F B))) ∧
       (∀ F, respects F →
          equal (F (Links K)) Q ∧ equal (F (Links L)) Q ∧
          ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
            ∀ R T, (equal R (Links K) ∨ equal R (Links L)) → level d R T →
              equal (F T) Q ∧
              (∀ A, edge R T A → equal (F A) Q) ∧ (∀ B, edge T R B → equal (F B) Q)) ∧
       (∀ F, respects F → ∀ R S A B, SameViews Q R → edge R S A → edge S R B →
          (equal (F A) Q ↔ equal (F R) (F S)) ∧
          (equal (F A) (F B) ↔ equal (F R) (F S))) ∧
       (∃ t R A B, IntrinsicSum Q e e t ∧ move R e t ∧ pos R ∧
          edge Q R A ∧ edge R Q B ∧ equal (magnitude R) R ∧
          ¬ equal R Q ∧ ¬ equal (magnitude A) (magnitude B))) ∧
      (∀ R, SameViews Q R → ∀ x,
        ((∀ i, ¬ R x i) ∧ (∀ y, (∀ i, R x i ↔ Q y i) ↔ Origin Q y)) ∨
        ((∃ s, R x s) ∧
          (∀ s, R x s → (∃ t, R x t ∧ ¬ SameRow Q s t) ∧
            ∃ z, Q z s ∧ ¬ (∀ i, R x i ↔ Q z i)) ∧
          ∀ s t, R x s → R x t → ¬ SameRow Q s t →
            (∀ z, (∀ i, R x i ↔ Q z i) ↔ Q s z ∧ Q t z) ∧
            (∀ S, SameViews Q S → ∀ i, ReadThrough Q R S x i ↔
              ∃ z, Q s z ∧ Q t z ∧ S z i) ∧
            ∃ p a v, (∃ b, ap_value Q e o s p b ∧ ap_value Q e o t p b) ∧
              (∀ i b, ap_value Q e o s i b → ap_value Q e o t i b → ap_value Q e o p i b) ∧
              ap_value Q e o p p a ∧ ¬ SameRow Q a o ∧ am_mul Q e o a v p ∧
              (∀ i, R x i ↔ Q v i) ∧
              ∀ S, SameViews Q S → ∀ i, ReadThrough Q R S x i ↔ S v i)) ∧
      (∀ R, SameViews Q R →
        (∀ S, SameViews Q S → SameViews Q (ReadThrough Q R S)) ∧
        ∃ T, SameViews Q T ∧
          (∀ x y, (∀ a, R x a ↔ Q y a) ↔ (∀ a, T y a ↔ Q x a)) ∧
          (∀ x, ∃ y, (∀ a, R x a ↔ Q y a) ∧
            (∀ z, (∀ a, R x a ↔ Q z a) ↔ SameRow Q y z) ∧
            ∀ z, (∀ a, R x a ↔ Q z a) → ∀ S, SameViews Q S →
              ∀ t, ReadThrough Q R S x t ↔ S z t) ∧
          (∀ y, ∃ x, (∀ a, T y a ↔ Q x a) ∧
            (∀ z, (∀ a, T y a ↔ Q z a) ↔ SameRow Q x z) ∧
            ∀ z, (∀ a, T y a ↔ Q z a) → ∀ S, SameViews Q S →
              ∀ t, ReadThrough Q T S y t ↔ S z t)) ∧
      ((∃ n, IntrinsicSum Q e n o ∧ (∃ i, Q n i) ∧ ¬ ∃ t, Q e t ∧ Q n t) ∧
        (∃ x, Q e x ∧ ¬ SameRow Q e x ∧
          ∃ t, Q e t ∧ Q x t ∧ ∀ u, Q e u → Q x u → SameRow Q t u) ∧
        ∃ t u, Q e t ∧ Q e u ∧ ¬ SameRow Q t u)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  have sol := (all e ee).1
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,f,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have faces := branch_faces w ee sol k l
  have turns := branch_turn w ee sol k l faces.1 faces.2.2.1 (fun x => given.2.2 e x ee)
  have first := turns.2.2.2.2.2.2.1
  have both := turns.2.2.2.2.2.2.2.2
  exact ⟨fun _ => hs_common_unit sol,hs_face_order sol,faces,
    branch_unit w ee faces.1 faces.2.2.1,ah_coordinates w,branch_axis w ee,branch_common w ee faces.1 faces.2.1,
    fun _ r => ⟨(branch_identify w ee r).1,fun x t hit =>
      ⟨(branch_identify w ee r).2 x t hit,branch_level w ee r hit⟩⟩,
    fun x axis => ⟨given.2.2 e x ee axis,branch_alternatives w ee x axis (given.2.2 e x ee axis)⟩,
    branch_composition w ee (hs_face_order sol).1 faces.2.2.1 faces.2.2.2
      (fun x => given.2.2 e x ee),branch_growth w ee (fun x => given.2.2 e x ee),
    branch_mirror w ee k l,
    ⟨branch_reflection w ee (fun x => given.2.2 e x ee),branch_support w ee,
      branch_minimal w ee,branch_compatible w ee,branch_separation w ee,
      turns⟩,
    ⟨branch_calibration w ee,branch_interface w ee,branch_build w ee faces.2.2.1,
      branch_reproduce w ee faces.2.2.1,
      branch_agree w ee faces.2.2.1,branch_consensus w ee faces.2.2.1 first both,
      branch_successor w ee faces.2.2.1 first,branch_route w ee faces.2.2.1 first⟩,
    ⟨branch_transport w ee,branch_diagonal_product w ee,
      branch_magnitude w ee (fun x => given.2.2 e x ee),
      branch_magnitude_product w ee (fun x => given.2.2 e x ee),
      branch_factor w ee (fun x => given.2.2 e x ee),branch_read_power w ee,
      branch_positive_unique w ee,branch_extract w ee (fun x => given.2.2 e x ee),
      branch_edge w ee,branch_edge_measure w ee,branch_edge_depth w ee,
      branch_unit_scale w ee faces.1 faces.2.2.1 faces.2.2.2,
      branch_reverse_scale w ee,branch_different w ee (fun x => given.2.2 e x ee)⟩,
    fun _ => branch_match w ee,fun _ => branch_through w.1,branch_examples w ee⟩

/-- Nonvacuity by returning from the predecessor's closed example to
    the original datum and applying the entire general result. -/
theorem complexity_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      (∀ i, (hs_unit K i ↔ SameRow Q e i) ∧ (hs_unit L i ↔ SameRow Q e i)) ∧
      (¬ Links K e e ∧ Links L e e) ∧
      ((∀ x y, Q x y ↔ Links L x y) ∧
        (∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links L x t ↔ Links K x u) ∧
        (∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) ∧
        (∀ x y, ReadThrough Q (Links K) (Links K) x y ↔ Q x y)) ∧
      (∀ T,
          let face := (∀ i j, T i j ↔ Links K i j) ∨ (∀ i j, T i j ↔ Links L i j)
          (((SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
            ∀ S, SameViews Q S → ∀ t, Contact.A Q e t →
              (S e t ↔ ReadThrough Q T (ReadThrough Q S T) e t)) ↔ face) ∧
          (face → SameViews Q T ∧ ∀ S, SameViews Q S → ∀ i j,
            ReadThrough Q T (ReadThrough Q S T) i j ↔ S i j)) ∧
      (∀ x, ∃ a b, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
        ∀ y, SameRow Q x y ↔ ap_value Q e o y e a ∧ ap_value Q e o y f b) ∧
      (∀ b, Aligned Q e b →
        ∃ t, Q e t ∧ ap_value Q e o t f b ∧
          ∀ u, SameRow Q t u ↔ Q e u ∧ ap_value Q e o u f b) ∧
      (∀ x y,
        let shared := fun p =>
          (∃ b, ap_value Q e o x p b ∧ ap_value Q e o y p b) ∧
          ∀ t b, ap_value Q e o x t b → ap_value Q e o y t b → ap_value Q e o p t b
        ∃ p a, shared p ∧ (∀ r, shared r ↔ SameRow Q p r) ∧ ap_value Q e o p p a ∧
          ((Origin Q p ∧ (¬ ∃ t, Links L x t ∧ Links L y t) ∧
                         (¬ ∃ u, Links K x u ∧ Links K y u)) ∨
           (¬ SameRow Q a o ∧ ∃ t u, am_mul Q e o a t p ∧ IntrinsicSum Q t u o ∧
             (∀ v, am_mul Q e o a v p → SameRow Q t v) ∧
             Links L x t ∧ Links L y t ∧ Links K x u ∧ Links K y u ∧
             (SameRow Q x y ∨ (¬ Contact.A Q x y ∧ ∀ A : X → Prop,
               ((∃ v, Links L x v ∧ Links L y v ∧ ∀ z, A z → Links L z v) ↔
                 ∀ z, A z → Links L z t) ∧
               ((∃ v, Links K x v ∧ Links K y v ∧ ∀ z, A z → Links K z v) ↔
                 ∀ z, A z → Links K z u)))))) ∧
      (∀ R, SameViews Q R → (∃ t, R e t) ∧ ∀ x t, R x t →
        (∀ S, SameViews Q S → (S x t ↔ ∀ u v, R u v ↔ S u v)) ∧
        ∃ a b, ap_value Q e o x t b ∧ am_mul Q e o a b e ∧ ¬ SameRow Q b o ∧
          (∀ u v, R u v ↔ ap_value Q e o u v b) ∧
          (∀ u v, (∀ i, R u i ↔ Q v i) ↔ am_mul Q e o a u v) ∧
          (∀ c, am_mul Q e o c b e → SameRow Q a c) ∧
          (∀ u, ∃ v, am_mul Q e o a u v ∧ ∀ S, SameViews Q S →
             ∀ i, ReadThrough Q R S u i ↔ S v i)) ∧
      (∀ x, Contact.A Q e x →
        let returns := fun T =>
          (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
          ∀ S, SameViews Q S → ∀ t, Contact.A Q e t →
            (S x t ↔ ReadThrough Q T (ReadThrough Q S T) e t)
        (∃ T, returns T) ∧
        (∀ i, ∃ j, am_mul Q e o x i j ∧ ∀ T, returns T → ∀ S, SameViews Q S →
          ∀ t, ReadThrough Q T (ReadThrough Q S T) i t ↔ S j t) ∧
        ((Origin Q x ∧ ∀ T, returns T ↔ ∀ i j, ¬ T i j) ∨
         (¬ Origin Q x ∧ ∃ T U a b, returns T ∧ returns U ∧
           (∀ t, T e t ↔ Q a t) ∧ (∀ t, U e t ↔ Q b t) ∧
           IntrinsicSum Q a b o ∧ ¬ (∀ i j, T i j ↔ U i j) ∧
           ∀ V, returns V → (∀ i j, T i j ↔ V i j) ∨ (∀ i j, U i j ↔ V i j)))) ∧
      (let root := fun (R T : X → X → Prop) =>
         SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
       (∀ R, SameViews Q R →
         (∃ S T, root R S ∧ root R T ∧ ¬ (∀ i j, S i j ↔ T i j) ∧
           ∀ U, root R U → (∀ i j, S i j ↔ U i j) ∨ (∀ i j, T i j ↔ U i j)) ∧
         ∀ S T, root R S → root R T →
           ((∀ i j, ReadThrough Q S T i j ↔ R i j) ↔ (∀ i j, S i j ↔ T i j)) ∧
           ((∀ i j, ReadThrough Q S T i j ↔ ReadThrough Q R (Links K) i j) ↔
             ¬ (∀ i j, S i j ↔ T i j))) ∧
       ¬ ∃ F : (X → X → Prop) → X → X → Prop,
         (∀ R, SameViews Q R → root R (F R)) ∧
         ∀ R S T, SameViews Q R → SameViews Q S → SameViews Q T →
           (∀ i j, ReadThrough Q R S i j ↔ T i j) →
           ∀ i j, ReadThrough Q (F R) (F S) i j ↔ F T i j) ∧
      (∃ t, IntrinsicSum Q e e t ∧
         let stage := fun d x (T : X → X → Prop) =>
           SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
         let returns := fun x T =>
           (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
           ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
             (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)
         (∀ x T, stage e x T ↔ SameViews Q T ∧ ∀ i, T e i ↔ Q x i) ∧
         (∀ x, Contact.A Q e x → ¬ Origin Q x → ∀ T, stage t x T ↔ returns x T) ∧
         (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ x T,
           stage m x T ↔ SameViews Q T ∧ stage d x (ReadThrough Q T T)) ∧
         (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ x R,
           stage d x R ↔ ∃ T, stage m x T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j) ∧
         rc_count Q e o o ∧
         ∀ n, rc_count Q e o n → ∃ d, rpow_at Q e o t n d ∧
           rc_count Q e o d ∧ ¬ SameRow Q d o ∧
           (∀ m, rpow_at Q e o t n m → SameRow Q m d) ∧
           (∃ j m, IntrinsicSum Q n e j ∧ rc_count Q e o j ∧ ro_less Q e o n j ∧
             rpow_at Q e o t j m ∧ IntrinsicSum Q d d m ∧ ro_less Q e o d m) ∧
           (∀ a b x y p q u v, Aligned Q e a → Aligned Q e b →
              rpow_at Q e o a d x → rpow_at Q e o b d y →
              ap_value Q e o a a p → ap_value Q e o b b q →
              ap_value Q e o x x u → ap_value Q e o y y v →
              (SameRow Q p q ↔ SameRow Q u v)) ∧
           (∀ a x, Aligned Q e a → rpow_at Q e o a d x → (Q a a ↔ Q x x)) ∧
           ∀ x, Contact.A Q e x → ¬ Origin Q x →
             (∃ T, stage d x T) ∧
             ∃ I : X → (X → X → Prop) → Prop,
               (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ T, I i T) ∧
               (∀ T, stage d x T ↔ ∃ i, I i T) ∧
               ∀ i T, I i T → rc_count Q e o i ∧ ro_less Q e o i d ∧
                 ∀ j U, I j U → (SameRow Q i j ↔ ∀ s t, T s t ↔ U s t)) ∧
      (let J := fun x u => ∃ a b c d r s,
           am_star Q e o a c ∧ am_star Q e o b d ∧
           am_mul Q e o b f r ∧ IntrinsicSum Q a r x ∧
           am_mul Q e o d f s ∧ IntrinsicSum Q c s u
       J e e ∧ J o o ∧ J f f ∧
       (∀ x, ∃ u, J x u) ∧ (∀ x u, J x u → J u x) ∧
       (∀ a, Aligned Q e a → ∀ b, J a b ↔ am_star Q e o a b) ∧
       ∀ x y u v, J x u → J y v →
         (SameRow Q x y ↔ SameRow Q u v) ∧ (Q x y ↔ Q u v) ∧
         (∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z) ∧
         ∀ R, SameViews Q R → (R x y ↔ R v u)) ∧
      (let stage := fun d x (T : X → X → Prop) =>
         SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
       let root := fun (R T : X → X → Prop) =>
         SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
       let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
       let hit := fun T : X → X → Prop => ∃ z, T z z
       let closed := fun C : (X → X → Prop) → Prop =>
         ∀ R, C R → SameViews Q R ∧ fixed R ∧ ∃ T, C T ∧ root R T
       let Dg := fun R => SameViews Q R ∧ hit R
       let separates := fun R =>
         ∃ A : (X → X → Prop) → Prop,
           (∀ T U, (∀ i j, T i j ↔ U j i) → (A T ↔ A U)) ∧
           ∃ T, root R T ∧ A T ∧ ∀ U, root R U → A U → ∀ i j, T i j ↔ U i j
       ((∀ d x T, stage d x T → ∀ y, stage d y (fun i j => T j i) ↔ am_star Q e o x y) ∧
        ∀ R, SameViews Q R → ∃ x, (∀ i, R e i ↔ Q x i) ∧
          (fixed R ↔ am_star Q e o x x) ∧ (hit R ↔ ro_real_square Q e o x) ∧
          ∀ t, IntrinsicSum Q e e t → ∀ n, rc_count Q e o n →
            ∃ j m, IntrinsicSum Q n e j ∧ rpow_at Q e o t j m ∧
              (∃ T, stage m x T) ∧
              (∀ T, stage m x T → (stage m x (fun i k => T k i) ↔ fixed R)) ∧
              ((∃ T, stage m x T ∧ fixed T) ↔ hit R) ∧
              (fixed R →
                ((∃ A : (X → X → Prop) → Prop,
                  (∀ T U, (∀ i k, T i k ↔ U k i) → (A T ↔ A U)) ∧
                  ∃ T, stage m x T ∧ A T ∧
                    ∀ U, stage m x U → A U → ∀ i k, T i k ↔ U i k) ↔ hit R)) ∧
              (hit R →
                ∃ S T, stage m x S ∧ stage m x T ∧ fixed S ∧ fixed T ∧ hit S ∧ ¬ hit T ∧
                  ¬ (∀ i j, S i j ↔ T i j) ∧
                  ∀ V, stage m x V →
                    (fixed V ↔ (∀ i j, S i j ↔ V i j) ∨ (∀ i j, T i j ↔ V i j)) ∧
                    (hit V ↔ ∀ i j, S i j ↔ V i j))) ∧
       (Dg Q ∧ closed Dg ∧
        (∀ R, Dg R ↔ ∃ C, closed C ∧ C R) ∧
        (∀ R, SameViews Q R → ∀ T, root R T → (fixed T ↔ hit R)) ∧
        ∀ R, Dg R → ∃ T, Dg T ∧ root R T ∧
          (∀ U, root R U → (hit U ↔ ∀ i j, T i j ↔ U i j)) ∧
          ∀ C, closed C → C R → ∃ U, C U ∧ root R U ∧ ∀ i j, T i j ↔ U i j) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, Dg R → ∃ x, (∀ i, R e i ↔ Q x i) ∧
          let reached := fun T => hit T ∧ ∃ n d, rpow_at Q e o t n d ∧ stage d x T
          reached R ∧ closed reached ∧
          (∀ n, rc_count Q e o n → ∃ d T, rpow_at Q e o t n d ∧ reached T ∧ stage d x T ∧
            ∀ U, stage d x U → (hit U ↔ ∀ i j, T i j ↔ U i j)) ∧
          ∀ C, closed C → C R → ∀ T, reached T → ∃ U, C U ∧ ∀ i j, T i j ↔ U i j) ∧
       (∀ R S, Dg R → Dg S → Dg (ReadThrough Q R S) ∧
          ∀ A B, root R A → root S B → hit A → hit B →
            Dg (ReadThrough Q A B) ∧ root (ReadThrough Q R S) (ReadThrough Q A B) ∧
            ∀ U, root (ReadThrough Q R S) U →
              (hit U ↔ ∀ i j, ReadThrough Q A B i j ↔ U i j)) ∧
       (∀ R, SameViews Q R → fixed R →
          (separates R ↔ hit R) ∧
          ∀ T, root R T → root R (fun i j => T j i) ∧ (fixed T ↔ hit R)) ∧
       (fixed (Links L) ∧ hit (Links L) ∧ separates (Links L) ∧
        fixed (Links K) ∧ ¬ hit (Links K) ∧ ¬ separates (Links K) ∧
        (∃ T, root (Links K) T) ∧
        (∀ T, SameViews Q T →
          let H := fun x y => ∀ i, T x i ↔ Q y i
          (root (Links K) T ↔ TableSelected K H) ∧ (root (Links K) T ↔ TableSelected L H)) ∧
        ∀ T, root (Links K) T →
          root (Links K) (fun i j => T j i) ∧ (∃ i, T e i ∧ ¬ T i e) ∧
          ∀ U, root (Links K) U → (∀ i j, T i j ↔ U i j) ∨ (∀ i j, T j i ↔ U i j))) ∧
      (let root := fun (R T : X → X → Prop) =>
         SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
       let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
       let hit := fun T : X → X → Prop => ∃ z, T z z
       let good := fun U => fixed U → hit U
       let row := fun (U : X → X → Prop) a => ∀ j, U e j ↔ Q a j
       let compute := fun i x a =>
         (∃ b r y, ap_value Q e o x x b ∧ ro_positive Q e o r ∧ am_mul Q e o r r b ∧
           IntrinsicSum Q x r y ∧
           ((SameRow Q y o ∧ ∃ s, ro_positive Q e o s ∧ am_mul Q e o s s r ∧ am_mul Q e o i s a) ∨
            (¬ SameRow Q y o ∧ ∃ z p d, am_star Q e o y z ∧ IntrinsicSum Q y z p ∧
              ro_positive Q e o d ∧ am_mul Q e o d d p ∧ am_mul Q e o a d y)))
       let run := fun i R u v =>
         ∃ x a z, row R x ∧ compute i x a ∧ am_mul Q e o a u z ∧ Q z v
       let build := fun I R u v => ∃ i, row I i ∧ run i R u v
       let next := run o
       let safe := fun R => SameViews Q R ∧ good R
       let stage := fun d x (T : X → X → Prop) =>
         SameViews Q T ∧ ∃ a, row T a ∧ rpow_at Q e o a d x
       let trace := fun (F : (X → X → Prop) → X → X → Prop) n =>
         ∀ R, ∀ C : X → (X → X → Prop) → Prop,
           (∀ j, SameRow Q j o → C j R) →
           (∀ j k U, rc_count Q e o j → IntrinsicSum Q j e k → C j U → C k (next U)) →
           C n (F R)
       (∀ R T, SameViews Q R → root R T → ∀ x a, row R x → row T a →
          ∀ b r y, ap_value Q e o x x b → ro_positive Q e o r → am_mul Q e o r r b →
            IntrinsicSum Q x r y →
            ap_value Q e o a a r ∧ ((¬ SameRow Q y o) ↔ good R) ∧
            ∀ z p, am_star Q e o y z → IntrinsicSum Q y z p →
              (∃ q, am_mul Q e o y y q ∧ am_mul Q e o x p q) ∧
              (∃ c, ap_value Q e o y y c ∧ am_mul Q e o p r c) ∧
              (¬ SameRow Q y o → ro_positive Q e o p)) ∧
       ((∀ x, ro_positive Q e o x ↔ ∃ R, SameViews Q R ∧ hit R ∧ row R x) ∧
        ∀ x a, (ro_positive Q e o a ∧ am_mul Q e o a a x) ↔
          ∃ R T, SameViews Q R ∧ hit R ∧ row R x ∧ root R T ∧ hit T ∧ row T a) ∧
       (∀ I, root (Links K) I → ∀ R, SameViews Q R →
          root R (build I R) ∧ good (build I R) ∧
          (∃ i x a, row I i ∧ row R x ∧ compute i x a) ∧
          ∀ i x a, row I i → row R x → compute i x a → row (build I R) a) ∧
       (∀ I, root (Links K) I → ∀ u v, build I (Links K) u v ↔ I u v) ∧
       (∀ I J, root (Links K) I → root (Links K) J →
          ∀ R S, SameViews Q R → SameViews Q S → (∀ u v, R u v ↔ S u v) →
            ((∀ u v, build I R u v ↔ build J S u v) ↔ (∀ u v, I u v ↔ J u v) ∨ good R)) ∧
       (∀ R, SameViews Q R →
          (∀ u v, next R u v ↔ ∀ I, root (Links K) I → build I R u v) ∧
          (good R ↔ ∃ i, next R e i) ∧
          (¬ good R → ∀ u v, ¬ next R u v)) ∧
       ((∀ R, safe R → root R (next R) ∧ good (next R)) ∧
        (∀ R S, safe R → safe S →
          ((∀ u v, next R u v ↔ next S u v) ↔ (∀ u v, R u v ↔ S u v)))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n, rc_count Q e o n →
          ∃ j m, IntrinsicSum Q n e j ∧ rpow_at Q e o t j m ∧
            ∃ F : (X → X → Prop) → X → X → Prop, trace F n ∧
              (∀ I, root (Links K) I → ∀ R, SameViews Q R →
                safe (F (build I R)) ∧ ∀ x, row R x → stage m x (F (build I R))) ∧
              (∀ I J, root (Links K) I → root (Links K) J → ∀ R S,
                SameViews Q R → SameViews Q S → (∀ u v, R u v ↔ S u v) →
                ((∀ u v, F (build I R) u v ↔ F (build J S) u v) ↔
                  (∀ u v, I u v ↔ J u v) ∨ good R)))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let flip := fun (A : X → X → Prop) i j => A j i
       let diag := fun A => ReadThrough Q A (flip A)
       let pos := fun A => SameViews Q A ∧ ∃ z, A z z
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let respects := fun (F : (X → X → Prop) → X → X → Prop) =>
         (∀ R, SameViews Q R → pos (F R)) ∧
         (∀ R S, SameViews Q R → SameViews Q S → equal R S → equal (F R) (F S)) ∧
         ∀ R S, SameViews Q R → SameViews Q S →
           equal (ReadThrough Q (F R) (F S)) (F (ReadThrough Q R S))
       let magnitude := fun A i j => ∃ B, root A B ∧ diag B i j
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let carries := fun A B => ∀ x y u v p q,
         move A x u → move A y v → ap_value Q e o x y p → ap_value Q e o u v q → move B p q
       let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
       (∀ R, SameViews Q R →
          pos (diag R) ∧ SameViews Q (flip R) ∧ equal (diag R) (diag (flip R)) ∧
          (∀ x, move R e x → ∀ p, move (diag R) e p ↔ ap_value Q e o x x p) ∧
          ∀ S, SameViews Q S → (carries R S ↔ equal (diag R) S)) ∧
       (respects diag ∧ equal (diag Q) Q ∧
        (∀ R, pos R → equal (diag R) (ReadThrough Q R R)) ∧
        (∀ R, pos R ↔ ∃ T, SameViews Q T ∧ equal (diag T) R) ∧
        ∀ R T, SameViews Q R → root R T → root (diag R) (diag T)) ∧
       (∀ R, SameViews Q R → pos (magnitude R) ∧ root (diag R) (magnitude R) ∧
          (∀ T, root R T → equal (diag T) (magnitude R)) ∧
          (∀ U, root (diag R) U → ((∃ z, U z z) ↔ equal (magnitude R) U)) ∧
          ((∃ z, R z z) ↔ equal (magnitude R) R)) ∧
       (respects magnitude ∧
        (∀ R S, SameViews Q R → SameViews Q S →
          (equal (magnitude R) (magnitude S) ↔ equal (diag R) (diag S))) ∧
        ∀ R, SameViews Q R → equal (magnitude R) (magnitude (flip R))) ∧
       (∀ F, respects F →
          ((∀ R, SameViews Q R → equal (F R) (F (flip R))) ↔
            (∀ R, SameViews Q R → equal (F R) (F (magnitude R)))) ∧
          ((∀ R, SameViews Q R → equal (F R) (magnitude R)) ↔
            (∀ R, SameViews Q R → equal (F R) (F (flip R))) ∧
            (∀ R, pos R → equal (F R) R))) ∧
       (∀ F, respects F → ∀ d R T, level d R T → level d (F R) (F T)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R T U, level d R T → level d R U → pos T → pos U → equal T U) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            (∃ T, level m R T) ∧
            (∀ T, level m R T → ∀ U, (pos U ∧ level d (magnitude R) U) ↔ equal (diag T) U) ∧
            (pos R → ∀ U, (pos U ∧ level d R U) ↔
              ∃ T, level m R T ∧ equal (diag T) U)) ∧
       ((∀ R S, SameViews Q R → SameViews Q S → ∃ A, edge R S A ∧
          ∀ B, edge R S B ↔ equal A B) ∧
        (∀ R S T A B, SameViews Q R → edge R S A → edge S T B →
          edge R T (ReadThrough Q A B)) ∧
        (∀ R S A B, SameViews Q R → edge R S A → edge S R B →
          equal (ReadThrough Q A B) Q ∧ equal (ReadThrough Q B A) Q) ∧
        (∀ R T, SameViews Q R → root R T → ∀ A, edge T R A ↔ equal T A)) ∧
       (∀ F, respects F →
          (∀ R S A, SameViews Q R → edge R S A → edge (F R) (F S) (F A)) ∧
          (∀ R S U V A B, SameViews Q R → SameViews Q U → edge R S A → edge U V B →
            equal (F R) (F U) → (equal (F S) (F V) ↔ equal (F A) (F B))) ∧
          (∀ R S A B, SameViews Q R → edge R S A → edge S R B →
            equal (ReadThrough Q (F A) (F B)) Q ∧ equal (ReadThrough Q (F B) (F A)) Q)) ∧
       (∀ F, respects F → ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R S T U, level d R T → level d S U →
            (equal (F R) (F S) ↔ equal (F T) (F U)) ∧
            (equal (F R) Q ↔ equal (F T) Q) ∧
            (∀ A B, edge R T A → edge S U B → equal (F R) (F S) → equal (F A) (F B))) ∧
       (∀ F, respects F →
          equal (F (Links K)) Q ∧ equal (F (Links L)) Q ∧
          ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
            ∀ R T, (equal R (Links K) ∨ equal R (Links L)) → level d R T →
              equal (F T) Q ∧
              (∀ A, edge R T A → equal (F A) Q) ∧ (∀ B, edge T R B → equal (F B) Q)) ∧
       (∀ F, respects F → ∀ R S A B, SameViews Q R → edge R S A → edge S R B →
          (equal (F A) Q ↔ equal (F R) (F S)) ∧
          (equal (F A) (F B) ↔ equal (F R) (F S))) ∧
       (∃ t R A B, IntrinsicSum Q e e t ∧ move R e t ∧ pos R ∧
          edge Q R A ∧ edge R Q B ∧ equal (magnitude R) R ∧
          ¬ equal R Q ∧ ¬ equal (magnitude A) (magnitude B))) ∧
      (∀ R, SameViews Q R → ∀ x,
        ((∀ i, ¬ R x i) ∧ (∀ y, (∀ i, R x i ↔ Q y i) ↔ Origin Q y)) ∨
        ((∃ s, R x s) ∧
          (∀ s, R x s → (∃ t, R x t ∧ ¬ SameRow Q s t) ∧
            ∃ z, Q z s ∧ ¬ (∀ i, R x i ↔ Q z i)) ∧
          ∀ s t, R x s → R x t → ¬ SameRow Q s t →
            (∀ z, (∀ i, R x i ↔ Q z i) ↔ Q s z ∧ Q t z) ∧
            (∀ S, SameViews Q S → ∀ i, ReadThrough Q R S x i ↔
              ∃ z, Q s z ∧ Q t z ∧ S z i) ∧
            ∃ p a v, (∃ b, ap_value Q e o s p b ∧ ap_value Q e o t p b) ∧
              (∀ i b, ap_value Q e o s i b → ap_value Q e o t i b → ap_value Q e o p i b) ∧
              ap_value Q e o p p a ∧ ¬ SameRow Q a o ∧ am_mul Q e o a v p ∧
              (∀ i, R x i ↔ Q v i) ∧
              ∀ S, SameViews Q S → ∀ i, ReadThrough Q R S x i ↔ S v i)) ∧
      (∀ R, SameViews Q R →
        (∀ S, SameViews Q S → SameViews Q (ReadThrough Q R S)) ∧
        ∃ T, SameViews Q T ∧
          (∀ x y, (∀ a, R x a ↔ Q y a) ↔ (∀ a, T y a ↔ Q x a)) ∧
          (∀ x, ∃ y, (∀ a, R x a ↔ Q y a) ∧
            (∀ z, (∀ a, R x a ↔ Q z a) ↔ SameRow Q y z) ∧
            ∀ z, (∀ a, R x a ↔ Q z a) → ∀ S, SameViews Q S →
              ∀ t, ReadThrough Q R S x t ↔ S z t) ∧
          (∀ y, ∃ x, (∀ a, T y a ↔ Q x a) ∧
            (∀ z, (∀ a, T y a ↔ Q z a) ↔ SameRow Q x z) ∧
            ∀ z, (∀ a, T y a ↔ Q z a) → ∀ S, SameViews Q S →
              ∀ t, ReadThrough Q T S y t ↔ S z t)) ∧
      ((∃ n, IntrinsicSum Q e n o ∧ (∃ i, Q n i) ∧ ¬ ∃ t, Q e t ∧ Q n t) ∧
        (∃ x, Q e x ∧ ¬ SameRow Q e x ∧
          ∃ t, Q e t ∧ Q x t ∧ ∀ u, Q e u → Q x u → SameRow Q t u) ∧
        ∃ t u, Q e t ∧ Q e u ∧ ¬ SameRow Q t u) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,f,K,L,zero,pair,out,_⟩ := (complexity_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,f,K,L,ee,zero,pair,out⟩

#print axioms complexity_return
#print axioms complexity_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
