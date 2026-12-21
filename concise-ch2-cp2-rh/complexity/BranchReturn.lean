import BranchRelayExact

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
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
       let compare := fun d R U V B =>
         SameViews Q B ∧ level d (ReadThrough Q R B) (ReadThrough Q U V)
       let bit := fun (B : X → X → Prop) b =>
         (B e e ∧ SameRow Q b e) ∨ (¬ B e e ∧ SameRow Q b o)
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let occurs := fun d R i j => ∃ U, level d R U ∧ U i j
       let weight := fun d R i j b =>
         (occurs d R i j ∧ SameRow Q b e) ∨ (¬ occurs d R i j ∧ SameRow Q b o)
       let fold := fun d R i j c =>
         ∀ H : X → (X → X → Prop) → X → Prop,
           (∀ k A b, SameRow Q k e → SameViews Q A →
             ((A i j ∧ SameRow Q b e) ∨ (¬ A i j ∧ SameRow Q b o)) → H k A b) →
           (∀ k l A S T a b z, IntrinsicSum Q k k l → SameViews Q A →
             root A S → root A T → ¬ equal S T →
             H k S a → H k T b → IntrinsicSum Q a b z → H l A z) →
           H d R c
       let table := fun p i j => ap_value Q e o i j p
       (∀ t, IntrinsicSum Q e e t → ¬ SameRow Q e o ∧ ∀ b,
          (rc_count Q e o b ∧ ro_less Q e o b t) ↔ SameRow Q b o ∨ SameRow Q b e) ∧
       ((∀ R, SameViews Q R → ∀ T, level e R T ↔ equal R T) ∧
        ∀ d R S T U, level d R T → level d S U → equal T U → equal R S) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R, SameViews Q R → ∀ T,
          level m R T ↔ ∃ S, root R S ∧ level d S T) ∧
       (∀ d R S T U V, SameViews Q R → root R S → root R T →
          level d S U → level d T V → ∀ B, compare d R U V B ↔ edge S T B) ∧
       (∀ R S T, SameViews Q R → root R S → root R T →
          (equal S T ∨ ¬ equal S T) ∧
          ∀ B, edge S T B →
            (B e e ↔ equal S T) ∧ (equal B (Links L) ↔ equal S T) ∧
            (equal B (Links K) ↔ ¬ equal S T)) ∧
       (∀ R, SameViews Q R → ∀ P : (X → X → Prop) → Prop,
          (∀ A B, equal A B → (P A ↔ P B)) → (finds e R P ↔ P R)) ∧
       (∀ R, SameViews Q R →
          ∃ S T, root R S ∧ root R T ∧ ¬ equal S T ∧
            (∀ A, root R A → equal S A ∨ equal T A) ∧
            ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
              (∃ U, level d S U) ∧ (∃ V, level d T V) ∧
              (∀ U, level m R U ↔ level d S U ∨ level d T U) ∧
              (∀ U V, level d S U → level d T V → ¬ equal U V) ∧
              ∀ P, finds m R P ↔ finds d S P ∨ finds d T P) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R S T U V, SameViews Q R → root R S → root R T →
          level d S U → level d T V →
          ∃ B b, compare d R U V B ∧ bit B b ∧ rc_count Q e o b ∧ ro_less Q e o b t ∧
            (∀ C, compare d R U V C ↔ equal B C) ∧
            (∀ c, bit B c ↔ SameRow Q b c) ∧
            (B e e ↔ equal S T) ∧
            (SameRow Q b e ↔ equal S T) ∧ (SameRow Q b o ↔ ¬ equal S T) ∧
            (equal B (Links L) ↔ equal S T) ∧ (equal B (Links K) ↔ ¬ equal S T)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R U V W A B, level m R U → level m R V → level m R W →
            compare d R U V A → compare d R V W B →
            compare d R U W (ReadThrough Q A B)) ∧
       (∀ i j, ∃ p, ap_value Q e o i j p ∧
          ((SameRow Q p o ∧ ∀ T, SameViews Q T → ¬ T i j) ∨
           (¬ SameRow Q p o ∧ ∃ a T, am_mul Q e o a p e ∧ SameViews Q T ∧ T i j ∧ move T e a ∧
             (∀ U, SameViews Q U → (U i j ↔ equal T U)) ∧
             ∀ d R, SameViews Q R → ∀ x, move R e x →
               ((∃ U, level d R U ∧ U i j) ↔ rpow_at Q e o a d x)))) ∧
       (∀ d, rc_count Q e o d → ∀ R, SameViews Q R → ∀ i j,
          occurs d R i j ∨ ¬ occurs d R i j) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d, rc_count Q e o d →
          ∀ R, SameViews Q R → ∀ i j,
            ∃ b, weight d R i j b ∧ rc_count Q e o b ∧ ro_less Q e o b t ∧
              ∀ c, weight d R i j c ↔ SameRow Q b c) ∧
       (∀ d, SameRow Q d e → ∀ R, SameViews Q R → ∀ i j, occurs d R i j ↔ R i j) ∧
       (∀ R S T, SameViews Q R → root R S → root R T → ¬ equal S T →
          ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
            ∀ i j, (occurs m R i j ↔ occurs d S i j ∨ occurs d T i j) ∧
              ¬ (occurs d S i j ∧ occurs d T i j) ∧
              ∀ a b, weight d S i j a → weight d T i j b →
                ∀ c, weight m R i j c ↔ IntrinsicSum Q a b c) ∧
       (∀ d R i j c, fold d R i j c → rc_count Q e o d ∧ weight d R i j c) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ i j,
            (∀ c, fold d R i j c ↔ weight d R i j c) ∧
            ∃ b, fold d R i j b ∧ rc_count Q e o b ∧ ro_less Q e o b t ∧
              ∀ c, fold d R i j c ↔ SameRow Q b c) ∧
       (∀ R, SameViews Q R →
          ∃ S T, root R S ∧ root R T ∧ ¬ equal S T ∧
            ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
              ∃ j k, fold m R e j e ∧ fold d S e j e ∧ fold d T e j o ∧
                fold m R e k e ∧ fold d S e k o ∧ fold d T e k e ∧ ¬ SameRow Q j k) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (∀ i j p, ap_value Q e o i j p → (fold d R i j e ↔ level d R (table p))) ∧
            (∀ U, level d R U ↔
              ∃ j p, ap_value Q e o e j p ∧ fold d R e j e ∧ equal U (table p)) ∧
            ∀ P : (X → X → Prop) → Prop,
              (∀ U V, equal U V → (P U ↔ P V)) →
              (finds d R P ↔ ∃ j p, ap_value Q e o e j p ∧ fold d R e j e ∧ P (table p)))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let same := fun d (F : (X → X → Prop) → Prop) U V =>
         ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
       let holds := fun d R (F : (X → X → Prop) → Prop) A =>
         ∀ U, level d R U → (F U ↔ F (ReadThrough Q U A))
       let lower := fun (F : (X → X → Prop) → Prop) R => ∃ U, root R U ∧ F U
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let cut := fun t n d R (F : (X → X → Prop) → Prop) j k q h (G : (X → X → Prop) → Prop) =>
         IntrinsicSum Q j k n ∧ rpow_at Q e o t j q ∧ rpow_at Q e o t k h ∧ binary q R G ∧
         (∀ U, level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
         (∀ A, level q R A → ∀ U, level h A U → (F U ↔ G A)) ∧
         (∀ A B, level q R A → level q R B → (same q G A B ↔ equal A B)) ∧
         ∀ A B U V, level q R A → level q R B → level h A U → level h B V →
           (same d F U V ↔ equal A B)
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let factors := fun d R (F : (X → X → Prop) → Prop) =>
         ∃ G, stable G ∧ ∀ U, level d R U → (F U ↔ G (paired U))
       let ask := fun S j U => ReadThrough Q U (ReadThrough Q S U) e j
       (∀ d, rc_count Q e o d → level d Q Q) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R U, level m R U ↔ SameViews Q U ∧ level d R (ReadThrough Q U U)) ∧
       (∀ d R U V A, level d R U → edge U V A → (level d R V ↔ level d Q A)) ∧
       (∀ d R U V, level d R U → level d R V →
          ∃ A, level d Q A ∧ edge U V A ∧ ∀ B, edge U V B ↔ equal A B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ A, level d Q A → ¬ equal A Q →
            ∀ H, stable H → H A →
              (∀ B, SameViews Q B → H B → H (ReadThrough Q B B)) → H (Links K)) ∧
       (∀ d R U V A, level d R U → level d R V → edge U V A →
          ∀ F, stable F → (same d F U V ↔ holds d R F A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R F, stable F → ∀ U V, level d R U → level d R V →
            same d F U V → ¬ equal U V → holds d R F (Links K)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F, binary d R F →
            finds d R F ∨ ∀ U, level d R U → ¬ F U) ∧
       (∀ U, SameViews Q U →
          root (ReadThrough Q U U) (ReadThrough Q U (Links K)) ∧ ¬ equal U (ReadThrough Q U (Links K))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R F, stable F → (holds m R F (Links K) ↔
            ∀ U, level m R U → (F U ↔ lower F (ReadThrough Q U U)))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F G, binary d R F → binary d R G →
            (∀ U, level d R U → (F U ↔ G U)) ∨ ∃ U, level d R U ∧ ¬ (F U ↔ G U)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R F, binary d R F → ∀ U V, level d R U → level d R V →
            same d F U V ∨ ∃ A, level d Q A ∧ ¬ (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ F, binary m R F →
            holds m R F (Links K) ∨
              ∃ U, level m R U ∧ ¬ (F U ↔ F (ReadThrough Q U (Links K)))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R F, binary m R F →
          holds m R F (Links K) →
            binary d R (lower F) ∧
            (∀ V, level d R V → ∀ U, root V U → (F U ↔ lower F V)) ∧
            ∀ U V, level m R U → level m R V →
              (same m F U V ↔ same d (lower F) (ReadThrough Q U U) (ReadThrough Q V V))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R F, stable F → ¬ holds d R F (Links K) →
            ∀ U V, level d R U → level d R V → (same d F U V ↔ equal U V)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F, binary d R F → ∃ j k q h G, cut t n d R F j k q h G) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F j k q h G, cut t n d R F j k q h G →
            (finds d R F ↔ finds q R G) ∧
            (∀ A, level q R A → (∃ U, level h A U) ∧
              (G A ↔ ∀ U, level h A U → level d R U ∧ F U)) ∧
            ∃ I : X → (X → X → Prop) → Prop,
              (∀ i, rc_count Q e o i → ro_less Q e o i q → ∃ U, I i U) ∧
              (∀ U, level d R U ↔ ∃ i, I i U) ∧
              ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i q ∧
                ∀ l V, I l V → (SameRow Q i l ↔ same d F U V)) ∧
       ((∀ x, ∃ y, opposite x y ∧ ∀ z, opposite x z ↔ SameRow Q y z) ∧
        ∀ x y, (opposite x y ↔ IntrinsicSum Q x y o) ∧
          (opposite x y ↔ ∀ i, Links K x i ↔ Links L y i)) ∧
       (∀ x n, opposite x n → ∀ y, ∃ c b, K x y c ∧ L n y b ∧
          (∀ a, K x y a → SameRow Q a c) ∧ (∀ a, L n y a → SameRow Q a b) ∧
          ac_recip Q e o c b ∧ ac_recip Q e o b c ∧
          (SameRow Q c o ↔ Links K x y) ∧ (SameRow Q b o ↔ Links L n y) ∧
          ((∀ p z, am_mul Q e o c p z ↔ am_mul Q e o b z p) ↔ ¬ Links K x y)) ∧
       (∀ U, SameViews Q U →
          SameViews Q (cross U) ∧
          equal (cross U) (ReadThrough Q U (Links K)) ∧
          equal (cross (cross U)) U ∧
          ¬ equal U (cross U) ∧ root (ReadThrough Q U U) (cross U)) ∧
       (∀ U, SameViews Q U →
          SameViews Q (paired U) ∧ equal (paired U) (cross (ReadThrough Q U U)) ∧
          equal (cross (paired U)) (ReadThrough Q U U) ∧
          ∀ V, SameViews Q V →
            (equal (cross U) (cross V) ↔ equal U V) ∧
            (equal (paired U) (paired V) ↔ equal (ReadThrough Q U U) (ReadThrough Q V V)) ∧
            (equal (paired U) (paired V) ↔ equal U V ∨ equal (cross U) V)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R F, stable F →
            (factors m R F ↔ ∀ U, level m R U → (F U ↔ F (cross U))) ∧
            (factors m R F ↔ holds m R F (Links K)) ∧
            (factors m R F ↔ ∀ A, level d R A → ∀ U, root A U →
              (F U ↔ lower F A))) ∧
       (∀ A S, SameViews Q A → SameViews Q S →
          equal (ReadThrough Q (cross S) (cross A)) (ReadThrough Q S A) ∧
          ∀ U, root A U → equal (paired U) (cross A) ∧
            equal (ReadThrough Q U (ReadThrough Q S U)) (ReadThrough Q (cross S) (cross A))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R S, SameViews Q S → ∀ i j,
            factors m R (fun U => ReadThrough Q U (ReadThrough Q S U) i j) ∧
            (finds m R (fun U => ReadThrough Q U (ReadThrough Q S U) i j) ↔
             finds d R (fun A => ReadThrough Q (cross S) (cross A) i j)) ∧
            ∀ A, level d R A → (∃ U, root A U) ∧ ∀ U, root A U →
              level m R U ∧ (ReadThrough Q U (ReadThrough Q S U) i j ↔
                ReadThrough Q (cross S) (cross A) i j)) ∧
       (∀ d R i j, binary d R (fun U => U i j)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R U, level m R U → ∃ j,
            U e j ∧ level m R (cross U) ∧ ¬ cross U e j ∧
            ¬ factors m R (fun V => V e j) ∧
            (∀ V W, level m R V → level m R W →
              (same m (fun A => A e j) V W ↔ equal V W)) ∧
            ∀ V W, level m R V → level m R W → ¬ equal V W →
              ∃ A, level m Q A ∧ ¬ (ReadThrough Q A V e j ↔ ReadThrough Q A W e j)) ∧
       (∀ t n l d m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q n e l → IntrinsicSum Q d d m →
          ∀ R S, SameViews Q S → ∀ U, level m R U → ∃ j,
            ask S j U ∧ binary m R (ask S j) ∧
            ∃ k h, cut t l m R (ask S j) n k d h (lower (ask S j)))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
       let solve := fun A Z i j => ∃ Y, edge A Z Y ∧ Y i j
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let ask := fun S j U => ReadThrough Q U (ReadThrough Q S U) e j
       let whole := fun q h R (F : (X → X → Prop) → Prop) =>
         ∃ Z, level q R Z ∧ ∀ V, level h Z V → F V
       let serves := fun d h R (F : (X → X → Prop) → Prop) A U =>
         level d R U ∧ ∀ B, level h A B → F (ReadThrough Q B U)
       let picks := fun d q h R F (W : (X → X → Prop) → X → X → Prop) =>
         (∀ A, level q Q A → serves d h R F A (W A)) ∧
         ∀ A B, level q Q A → level q Q B → equal A B → equal (W A) (W B)
       let checks := fun d q h R (F : (X → X → Prop) → Prop) =>
         ∀ A, level q Q A → ∀ B C, level h A B → level h A C →
           ∀ U, level d R U → (F (ReadThrough Q B U) ↔ F (ReadThrough Q C U))
       let uniform := fun q h R (F : (X → X → Prop) → Prop) =>
         ∀ Z, level q R Z → ∀ U V, level h Z U → level h Z V → (F U ↔ F V)
       let passes := fun d R (F : (X → X → Prop) → Prop) B =>
         ∃ U, level d R U ∧ F (ReadThrough Q B U)
       let blocked := fun d q h R (F : (X → X → Prop) → Prop) =>
         ∀ A, level q Q A → ∀ U, level d R U →
           ∃ B, level h A B ∧ ¬ F (ReadThrough Q B U)
       let shared := fun d R (F : (X → X → Prop) → Prop) B C =>
         ∃ U, level d R U ∧ F (ReadThrough Q B U) ∧ F (ReadThrough Q C U)
       let agree := fun d R (F : (X → X → Prop) → Prop) B C =>
         ∀ U, level d R U → (F (ReadThrough Q B U) ↔ F (ReadThrough Q C U))
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       (∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
          IntrinsicSum Q j k n → rpow_at Q e o t n d →
          ∀ R U, level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
       (∀ t k h, IntrinsicSum Q e e t → rpow_at Q e o t k h →
          ∃ lift : (X → X → Prop) → X → X → Prop,
            (∀ A, SameViews Q A → level h A (lift A)) ∧
            ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)) ∧
       (∀ A Z, SameViews Q A → SameViews Q Z →
          edge A Z (solve A Z) ∧ (∀ Y, edge A Z Y ↔ equal (solve A Z) Y) ∧
          ∀ B W, equal A B → equal Z W → equal (solve A Z) (solve B W)) ∧
       (∀ q, rc_count Q e o q → ∀ R A Z, level q Q A → level q R Z →
          level q R (solve A Z) ∧ equal (ReadThrough Q A (solve A Z)) Z) ∧
       (∀ h A Y U, (∃ B, level h A B) → level h Y U →
          ∀ V, level h (ReadThrough Q A Y) V ↔
            ∃ B, level h A B ∧ equal (ReadThrough Q B U) V) ∧
       (∀ h A Y U, (∃ B, level h A B) → level h Y U →
          ∀ F, stable F →
            ((∀ B, level h A B → F (ReadThrough Q B U)) ↔
             ∀ V, level h (ReadThrough Q A Y) V → F V) ∧
            ((∃ B, level h A B ∧ F (ReadThrough Q B U)) ↔
             ∃ V, level h (ReadThrough Q A Y) V ∧ F V)) ∧
       (∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
          IntrinsicSum Q j k n → rpow_at Q e o t n d →
          ∀ R F, stable F →
            ((∃ W, picks d q h R F W) ↔ whole q h R F) ∧
            ∀ A, level q Q A → ((∃ U, serves d h R F A U) ↔ whole q h R F)) ∧
       (∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
          IntrinsicSum Q j k n → rpow_at Q e o t n d →
          ∀ R F, stable F →
            (checks d q h R F ↔ uniform q h R F) ∧
            (checks d q h R F → (finds d R F ↔ ∃ W, picks d q h R F W))) ∧
       (∀ d, rc_count Q e o d → ∀ R F, stable F →
          (∀ B, level d Q B → (passes d R F B ↔ finds d R F)) ∧
          (finds d R F ↔ ∃ W : (X → X → Prop) → X → X → Prop,
            (∀ B, level d Q B → level d R (W B) ∧ F (ReadThrough Q B (W B))) ∧
            ∀ B C, level d Q B → level d Q C → equal B C → equal (W B) (W C))) ∧
       (∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
          IntrinsicSum Q j k n → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F, binary d R F →
            ((∃ W, picks d q h R F W) ∨ blocked d q h R F) ∧
            (blocked d q h R F ↔ ¬ ∃ W, picks d q h R F W)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R Z, level m R Z → ∃ j, Z e j ∧
            binary m R (fun V => V e j) ∧ binary m R (fun V => ¬ V e j) ∧
            (∀ B, level m Q B → passes m R (fun V => V e j) B) ∧
            (∀ U, level m R U → ∃ B, level m Q B ∧ ReadThrough Q B U e j) ∧
            (∀ B C, level m Q B → level m Q C →
              (shared m R (fun V => V e j) B C ↔ equal B C) ∧
              (agree m R (fun V => ¬ V e j) B C ↔ equal B C)) ∧
            ∃ W, picks m t d R (fun V => ¬ V e j) W) ∧
       (∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
          IntrinsicSum Q j k n → rpow_at Q e o t n d →
          ∀ R Z F, level q R Z → stable F → (∀ V, level d R V → (F V ↔ level h Z V)) →
            (∃ W, picks d q h R F W) ∧ checks d q h R F ∧
            ∀ A B, level q Q A → level q Q B → ∀ U V, level h A U → level h B V →
              (shared d R F U V ↔ equal A B) ∧ (agree d R F U V ↔ equal A B)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R S, SameViews Q S → ∀ Z, level m R Z → ∃ j,
            ask S j Z ∧ binary m R (ask S j) ∧
            (∀ V, level m R V → (ask S j V ↔ level t (ReadThrough Q Z Z) V)) ∧
            (∃ W, picks m d t R (ask S j) W) ∧ checks m d t R (ask S j) ∧
            ∀ B C, level m Q B → level m Q C →
              (shared m R (ask S j) B C ↔ equal (paired B) (paired C)) ∧
              (agree m R (ask S j) B C ↔ equal B C ∨ equal (cross B) C)) ∧
       (∀ S, SameViews Q S → ∀ i j,
          (∃ x, move S i x) ∧
          (∀ x, move S i x → target S i j x j ∧
            ∀ A, SameViews Q A → (A x j ↔ equal (target S i j) A)) ∧
          ∀ V, SameViews Q V → (query S i j V ↔ equal (target S i j) (ReadThrough Q V V))) ∧
       (∀ d, rc_count Q e o d → ∀ R S, SameViews Q R → SameViews Q S → ∀ i j,
          (level d R (target S i j) ∨ ¬ level d R (target S i j)) ∧
          ∀ x, move S i x →
            (level d R (target S i j) ↔ ∃ A, level d R A ∧ A x j)) ∧
       (∃ lift : (X → X → Prop) → X → X → Prop,
          (∀ A, SameViews Q A → root A (lift A)) ∧
          (∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)) ∧
          ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
            ∀ R S, SameViews Q R → SameViews Q S → ∀ i j,
              (finds m R (query S i j) ↔ level d R (target S i j)) ∧
              ((level m R (lift (target S i j)) ∧ query S i j (lift (target S i j))) ∨
                ∀ V, level m R V → ¬ query S i j V) ∧
              ∀ V, level m R V → query S i j V →
                level m R (lift (target S i j)) ∧
                ∀ T, SameViews Q T → ∀ u v, (query T u v V ↔ equal (target S i j) (target T u v)) ∧
                  (query T u v V ↔ query T u v (lift (target S i j))))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let lower := fun (F : (X → X → Prop) → Prop) R => ∃ U, root R U ∧ F U
       let square := fun U => ReadThrough Q U U
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let factors := fun d R (F : (X → X → Prop) → Prop) =>
         ∃ G, stable G ∧ ∀ U, level d R U → (F U ↔ G (paired U))
       let single := fun m R (B : X → Prop) =>
         binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
         ∀ U, level m R U → (∃ j, query Q e j U) ∧
           ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ R F, SameViews Q R → binary d R F →
           level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
           ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
       let free := fun (B : X → Prop) (A : X → X → Prop) => ∀ j, B j → ¬ A e j
       let seen := fun d R (H : (X → X → Prop) → Prop) (B C : X → Prop) =>
         ∀ j, level d R (target Q e j) → H (target Q e j) → (B j ↔ C j)
       let observed := fun d R (H F G : (X → X → Prop) → Prop) =>
         ∀ A, level d R A → H A → (F A ↔ G A)
       let verifies := fun d m R H U =>
         ∀ B C, binary m R (avoids B) → binary m R (avoids C) →
           seen d R H B C → (avoids B U ↔ avoids C U)
       let decides := fun d m R H =>
         ∀ B C, binary m R (avoids B) → binary m R (avoids C) →
           seen d R H B C → (finds m R (avoids B) ↔ finds m R (avoids C))
       let decidesOne := fun d m R H =>
         ∀ B C, single m R B → single m R C →
           seen d R H B C → (finds m R (avoids B) ↔ finds m R (avoids C))
       let thin := fun d R (H : (X → X → Prop) → Prop) =>
         ∀ A B, level d R A → level d R B → ¬ H A → ¬ H B → equal A B
       let constructs := fun d m R H =>
         ∃ W : (X → Prop) → X → X → Prop,
           ∀ B, binary m R (avoids B) →
             level m R (W B) ∧ (finds m R (avoids B) → avoids B (W B)) ∧
             ∀ C, binary m R (avoids C) → seen d R H B C → equal (W B) (W C)
       let compatible := fun d m R H =>
         ∀ B C, single m R B → single m R C →
           finds m R (avoids B) → finds m R (avoids C) → seen d R H B C →
             ∃ U, level m R U ∧ avoids B U ∧ avoids C U
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       (∀ A, SameViews Q A →
          (∃ j, equal (target Q e j) A) ∧
          ∀ j, A e j ↔ equal (target Q e j) A) ∧
       (∃ lift : (X → X → Prop) → X → X → Prop,
          (∀ A, SameViews Q A → root A (lift A)) ∧
          (∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ F, binary d R F →
            (∀ j, forbid d R F j ∨ ¬ forbid d R F j) ∧
            binary m R (avoids (forbid d R F)) ∧
            (∀ U, level m R U → (avoids (forbid d R F) U ↔ F (square U))) ∧
            (∀ A, level d R A → (F A ↔ lower (avoids (forbid d R F)) A)) ∧
            (finds m R (avoids (forbid d R F)) ↔ finds d R F)) ∧
       (∃ next : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop,
          ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
            ∀ R F, binary m R F →
              binary d R (lower F) ∧ (finds d R (lower F) ↔ finds m R F) ∧
              ∀ A, level d R A →
                root A (next A F) ∧ (F (next A F) ↔ lower F A) ∧
                ∀ B G, equal A B → sameOn m R F G → equal (next A F) (next B G)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ F, binary d R F → single m R (forbid d R F)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ F, binary m R F →
            (factors m R F ↔ ∃ B : X → Prop, single m R B ∧
              ∀ U, level m R U → (F U ↔ avoids B U))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∃ pick, rule d pick) ∧
       ((∀ B, stable (free B) ∧ stable (avoids B) ∧
          ∀ U, SameViews Q U → (avoids B U ↔ free B (square U))) ∧
        ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R (B : X → Prop),
            (binary m R (avoids B) ↔ binary d R (free B)) ∧
            (finds m R (avoids B) ↔ finds d R (free B)) ∧
            ∀ C H, stable H → seen d R H B C → observed d R H (free B) (free C)) ∧
       (∀ d R A, level d R A → binary d R (fun V => equal A V)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∃ B : X → Prop,
            single m R B ∧ (∀ U, level m R U → ¬ avoids B U) ∧
            ∀ A, level d R A → ∃ C : X → Prop,
              single m R C ∧ finds m R (avoids C) ∧
              (∀ U, level m R U → (avoids C U ↔ equal A (square U))) ∧
              ∀ H, stable H → ¬ H A → seen d R H B C) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ H, binary d R H →
            (∀ U, level m R U → (verifies d m R H U ↔ H (square U))) ∧
            (decides d m R H ↔ ∀ A, level d R A → H A) ∧
            (decidesOne d m R H ↔ ∀ A, level d R A → H A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ H, binary d R H → thin d R H →
            ∃ select : ((X → X → Prop) → Prop) → X → X → Prop,
              ∀ F, binary d R F →
                level d R (select F) ∧ (finds d R F → F (select F)) ∧
                ∀ G, binary d R G → observed d R H F G → equal (select F) (select G)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ H, binary d R H →
            (constructs d m R H ↔ thin d R H) ∧
            (compatible d m R H ↔ thin d R H)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            (∀ A, level d R A →
              binary d R (fun U => ¬ equal A U) ∧
              constructs d m R (fun U => ¬ equal A U) ∧
              ¬ decides d m R (fun U => ¬ equal A U)) ∧
            ∀ H, binary d R H →
              ((constructs d m R H ∧ ¬ decides d m R H) ↔
                ∃ A, level d R A ∧ ∀ U, level d R U → (H U ↔ ¬ equal A U)) ∧
              (constructs d m R H → ∃ A p,
                level d R A ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
                indexed p (fun U => level d R U ∧ ¬ equal A U) ∧
                ∀ U, level d R U → ¬ equal A U → H U)) ∧
       (∀ d m q, rc_count Q e o d → IntrinsicSum Q d d m → IntrinsicSum Q m m q →
          ∀ R A, level q R A → ∃ B C, level q R B ∧ level q R C ∧
            ¬ equal A B ∧ ¬ equal A C ∧ ¬ equal B C) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ j k d m q h,
            IntrinsicSum Q n e j ∧ IntrinsicSum Q j e k ∧
            rpow_at Q e o t n d ∧ rpow_at Q e o t k q ∧
            IntrinsicSum Q d d m ∧ IntrinsicSum Q m m q ∧ IntrinsicSum Q q q h ∧
            level h Q Q ∧
            ∀ R U, level h R U →
              binary q R (equal (square U)) ∧
              verifies q h R (equal (square U)) U ∧
              ¬ compatible q h R (equal (square U)) ∧
              ¬ constructs q h R (equal (square U)) ∧
              ¬ decidesOne q h R (equal (square U)) ∧
              constructs q h R (fun A => ¬ equal (square U) A) ∧
              ¬ decides q h R (fun A => ¬ equal (square U) A))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let fits := fun F : (X → X → Prop) → Prop => ∀ U, F U → SameViews Q U
       let joined := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
       let agree := fun F : (X → X → Prop) → Prop => ∀ U V, F U → F V → equal U V
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let covers := fun A B : X → X → Prop => ∀ i j, B i j → A i j
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let seen := fun d R (H : (X → X → Prop) → Prop) (B C : X → Prop) =>
         ∀ j, level d R (target Q e j) → H (target Q e j) → (B j ↔ C j)
       let single := fun m R (B : X → Prop) =>
         binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
         ∀ U, level m R U → (∃ j, query Q e j U) ∧
           ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
       let family := fun m R B T U => equal T U ∨ level m R U ∧ avoids B U
       let overlay := fun m R B (T : X → X → Prop) i j =>
         T i j ∨ level m R (target Q i j) ∧ avoids B (target Q i j)
       let records := fun m R B T A => named A ∧
         ∀ j, query Q e j A ↔ query Q e j (overlay m R B T)
       let restored := fun m R B T => ReadThrough Q (overlay m R B T) Q
       let keeps := fun d m R B H (W : (X → Prop) → X → X → Prop) i j =>
         ∀ C, single m R C → seen d R H B C → W C i j
       let available := fun m R (W : (X → Prop) → X → X → Prop) =>
         ∀ C, single m R C → named (W C)
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let repeats := fun A => named A ∧ equal (ReadThrough Q A A) A
       let combines := fun m R W =>
         ∀ H : X → (X → X → Prop) → ((X → Prop) → X → X → Prop) → Prop,
           (∀ k A j, IntrinsicSum Q e e k → SameViews Q A → A e j →
             H k A (fun B i u => Q i u ∧ B j)) →
           (∀ k l A S T Y Z, IntrinsicSum Q k k l → SameViews Q A →
             root A S → root A T → ¬ equal S T → H k S Y → H k T Z →
             H l A (fun B => ReadThrough Q (Y B) (Z B))) →
           H m R W
       (∀ U V, SameViews Q U → SameViews Q V → ∀ i j, U i j →
          ∀ z, (∀ k, U i k → Q z k) → (∀ k, V i k → Q z k) → equal U V) ∧
       (∀ F, fits F →
          (∀ T, covers T (joined F) ↔ ∀ U, F U → covers T U) ∧
          (blank (joined F) ↔ ¬ ∃ U, F U) ∧
          (SameViews Q (joined F) ↔ (∃ U, F U) ∧ agree F) ∧
          (∀ T, named T → covers T (joined F) → agree F) ∧
          ∀ U, F U → (equal (joined F) U ↔ agree F)) ∧
       (∀ F, fits F → ∀ S, SameViews Q S → ∀ i j,
          (ReadThrough Q (joined F) S i j ↔
            agree F ∧ ∃ U, F U ∧ ReadThrough Q U S i j) ∧
          (query S i j (joined F) ↔ agree F ∧ ∃ U, F U ∧ query S i j U)) ∧
       (∀ m R B T, SameViews Q T →
          fits (family m R B T) ∧ equal (overlay m R B T) (joined (family m R B T))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R B T,
            (agree (family m R B T) ↔ ¬ finds m R (avoids B))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R B T, SameViews Q T →
            (named (overlay m R B T) ↔ ¬ finds m R (avoids B)) ∧
            (equal (overlay m R B T) T ↔ ¬ finds m R (avoids B)) ∧
            (∀ A, named A → covers A (overlay m R B T) → ¬ finds m R (avoids B)) ∧
            ∀ S, SameViews Q S → ∀ i j,
              (ReadThrough Q (overlay m R B T) S i j ↔
                ¬ finds m R (avoids B) ∧ ReadThrough Q T S i j) ∧
              (query S i j (overlay m R B T) ↔ ¬ finds m R (avoids B) ∧ query S i j T)) ∧
       (∀ T, SameViews Q T →
          (∃ j, query Q e j T) ∧
          ∀ A, SameViews Q A →
            ((∃ j, query Q e j T ∧ query Q e j A) ↔ equal T A ∨ equal (cross T) A) ∧
            ((equal T A ∨ equal (cross T) A) ↔
              ∀ S, SameViews Q S → ∀ i j, query S i j T ↔ query S i j A)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R B T, SameViews Q T → ∀ A,
            (records m R B T A ↔
              (¬ finds m R (avoids B) ∧ (equal T A ∨ equal (cross T) A)) ∨
              (¬ ¬ finds m R (avoids B) ∧ blank A)) ∧
            (records m R B T A ↔ named A ∧
              ∀ S, SameViews Q S → ∀ i j, query S i j A ↔ query S i j (overlay m R B T))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ T i j,
            (∀ B, overlay m R B T i j ↔ T i j) ∨
            ∃ A k, level d R A ∧ equal (target Q e k) A ∧
              (∀ B, single m R B → (overlay m R B T i j ↔ T i j ∨ ¬ B k)) ∧
              ∀ B C, binary m R (avoids B) → binary m R (avoids C) →
                seen d R (equal A) B C → (overlay m R B T i j ↔ overlay m R C T i j)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R B T, SameViews Q R → binary m R (avoids B) → SameViews Q T →
            records m R B T (restored m R B T) ∧
            (finds m R (avoids B) ↔ blank (restored m R B T)) ∧
            (finds m R (avoids B) ↔ ¬ named (overlay m R B T)) ∧
            (¬ finds m R (avoids B) ↔ equal (restored m R B T) T)) ∧
       (∀ U V, named U → named V → ∀ i j, ReadThrough Q U V i j →
          ∃ k z, U i k ∧ V z j ∧
            ∀ A (C : X → X → Prop), named A → A i k → C z j → ReadThrough Q A C i j) ∧
       (∀ d m R B, single m R B → ∀ W Z, available m R W → available m R Z →
          (∀ i j, ReadThrough Q (W B) (Z B) i j →
            ∃ k z, W B i k ∧ Z B z j ∧
              ∀ F G, keeps d m R B F W i k → keeps d m R B G Z z j →
                keeps d m R B (fun A => F A ∨ G A) (fun C => ReadThrough Q (W C) (Z C)) i j) ∧
          (∀ S, SameViews Q S → ∀ i j, query S i j (W B) →
            ∃ k, W B e k ∧ ∀ H, keeps d m R B H W e k →
              ∀ C, single m R C → seen d R H B C →
                ∀ T, SameViews Q T → ∀ x y, query T x y (W B) ↔ query T x y (W C))) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∃ B, single m R B ∧ ¬ finds m R (avoids B) ∧
            ∀ T, SameViews Q T →
              (∀ W, (∀ C, single m R C → records m R C T (W C)) →
                SameViews Q (W B) ∧ (∃ k, W B e k) ∧
                ∀ i j, W B i j → ∀ H, binary d R H →
                  keeps d m R B H W i j → ∀ A, level d R A → H A) ∧
              (∀ C, single m R C → records m R C T (restored m R C T)) ∧
              ∀ i j, T i j → ∀ H, binary d R H →
                (keeps d m R B H (fun C => restored m R C T) i j ↔
                  ∀ A, level d R A → H A)) ∧
       ((∀ A, repeats A ↔ equal A Q ∨ blank A) ∧
        ∀ A B, repeats A → repeats B →
          repeats (ReadThrough Q A B) ∧
          ∀ i j, ReadThrough Q A B i j ↔ Q i j ∧ A e e ∧ B e e) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∃ W, combines m R W) ∧
       (∀ m R W, combines m R W → rc_count Q e o m ∧
          ∀ B, single m R B → repeats (W B) ∧ (blank (W B) → finds m R (avoids B)) ∧
            ∀ i j, W B i j ↔ Q i j ∧ ¬ finds m R (avoids B)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            (∃ W, combines m R W) ∧
            ∀ W, combines m R W → ∀ B, single m R B →
              repeats (W B) ∧ equal (W B) (restored m R B Q) ∧
              records m R B Q (W B) ∧
              (finds m R (avoids B) ↔ blank (W B)) ∧
              (¬ finds m R (avoids B) ↔ W B e e))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let off := fun _ : X → X → Prop => ¬ Q e e
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let built := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ T, SameViews Q T → P (fun _ => T)) →
           (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
             P (fun F => choose (F A) U V)) →
           (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
       let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
       let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → SameViews Q (W F)) ∧
         ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
           shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let nested := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → F U → G U
       let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
       let chain := fun d R (Z : X → (X → X → Prop) → Prop) =>
         (∀ i, within d i → binary d R (Z i)) ∧
         (∀ U, level d R U → ¬ Z o U) ∧ (∀ U, level d R U → Z d U) ∧
         (∀ i j, within d i → within d j →
           ((sameOn d R (Z i) (Z j) ↔ SameRow Q i j) ∧
           (ro_less Q e o i j → nested d R (Z i) (Z j) ∧ ∃ A, level d R A ∧ Z j A ∧ ¬ Z i A))) ∧
         ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
           ∃ A, level d R A ∧ ¬ Z i A ∧
             ∀ U, level d R U → (Z j U ↔ Z i U ∨ equal A U)
       let edge := fun A B T => SameViews Q T ∧ equal (ReadThrough Q A T) B
       let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F →
           (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
         ∀ A, level d R A → marks t e (W (equal A))
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level d R (get T) ∧ (finds d R F → F (get T))
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let appendBit := fun D (p : Prop) U => ReadThrough Q U (choose p D Q)
       let fills := fun t d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)) ∧
         ∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (W F)
       let tracks := fun d R (H : (X → X → Prop) → Prop) (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G →
           (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let single := fun m R (B : X → Prop) =>
         binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
         ∀ U, level m R U → (∃ j, query Q e j U) ∧
           ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let thin := fun d R (H : (X → X → Prop) → Prop) =>
         ∀ A B, level d R A → level d R B → ¬ H A → ¬ H B → equal A B
       (∀ t i A B, marks t i A → equal A B → marks t i B) ∧
       (∀ t, IntrinsicSum Q e e t →
          marks t o Q ∧ (∃ D, marks t e D) ∧
          (∀ i A, marks t i A → rc_count Q e o i ∧ (∃ x, A x x) ∧
            (A e e ↔ SameRow Q i o) ∧
            (ReadThrough Q A A e e ↔ A e e) ∧
            ∃ Z, SameViews Q Z ∧ equal (ReadThrough Q A Z) Q ∧ equal (ReadThrough Q Z A) Q) ∧
          ∀ i j A B, marks t i A → marks t j B →
            (equal A B ↔ SameRow Q i j) ∧
            (equal (ReadThrough Q A A) (ReadThrough Q B B) ↔ equal A B) ∧
            (∀ k, IntrinsicSum Q i j k → marks t k (ReadThrough Q A B)) ∧
            (ReadThrough Q A B e e ↔ A e e ∧ B e e)) ∧
       (∀ A B U V, SameViews Q A → SameViews Q B → SameViews Q U → SameViews Q V →
          equal (ReadThrough Q (ReadThrough Q A B) (ReadThrough Q U V))
            (ReadThrough Q (ReadThrough Q A U) (ReadThrough Q B V))) ∧
       (∀ d R W, built d R W → balanced d R W) ∧
       (∀ d R W, balanced d R W →
          (∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)) ∧
          (detects d R W ↔ ∀ F G, binary d R F → binary d R G → nested d R F G →
            (equal (W F) (W G) ↔ sameOn d R F G))) ∧
       (∀ d, rc_count Q e o d →
          within d o ∧ within d d ∧
          ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
            within d i ∧ ro_less Q e o i d) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ Z, chain d R Z) ∧
       (∀ d R W, balanced d R W →
          ∀ A, level d R A → ∀ T, edge (W off) (W (equal A)) T →
          ∀ F G, binary d R F → binary d R G → ¬ F A →
            (∀ U, level d R U → (G U ↔ F U ∨ equal A U)) →
              equal (ReadThrough Q (W F) T) (W G)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ W,
            balanced d R W ↔ ∃ Y, built d R Y ∧ ∀ F, binary d R F → equal (Y F) (W F)) ∧
       (∀ d m i j k, rc_count Q e o d → IntrinsicSum Q d d m →
          within d i → within d j → IntrinsicSum Q i j k → within m k) ∧
       (∀ t d m, IntrinsicSum Q e e t → rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R S T, SameViews Q R → root R S → root R T → ¬ equal S T →
            ∀ Y Z, built d S Y → codes t d S Y → built d T Z → codes t d T Z →
              built m R (fun F => ReadThrough Q (Y F) (Z F)) ∧
              codes t m R (fun F => ReadThrough Q (Y F) (Z F))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ W, built d R W ∧ codes t d R W) ∧
       (∀ d R Z, chain d R Z → ∀ W, balanced d R W → detects d R W →
          ∀ i j, within d i → within d j → (equal (W (Z i)) (W (Z j)) ↔ SameRow Q i j)) ∧
       (∀ t d, IntrinsicSum Q e e t → rc_count Q e o d →
          ∀ R W, balanced d R W → codes t d R W →
            detects d R W ∧
            (∀ Z, chain d R Z → ∀ i, within d i → marks t i (W (Z i))) ∧
            ∀ F, binary d R F →
              (equal (W F) Q ↔ ¬ finds d R F) ∧
              (ReadThrough Q (W F) (W F) e e ↔ ¬ finds d R F)) ∧
       (∀ d R F G, binary d R F → binary d R G → binary d R (fun U => F U ∧ ¬ G U)) ∧
       (∀ d R W, balanced d R W → detects d R W → selects d R W → reflects d R W) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ W, balanced d R W →
            (detects d R W ∧ selects d R W ↔ reflects d R W)) ∧
       (∀ d R A, level d R A → ∀ F, binary d R F →
          ∃ H J, binary d R H ∧ binary d R J ∧ H A ∧ ¬ J A ∧
            ∀ U, level d R U → ¬ equal A U → (H U ↔ F U) ∧ (J U ↔ F U)) ∧
       (∀ t d b, IntrinsicSum Q e e t → ∀ R (Y W : ((X → X → Prop) → Prop) → X → X → Prop),
          (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (Y F)) →
          (∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (Y F)) →
          (∀ F G, binary d R F → binary d R G → (equal (Y F) (Y G) ↔ equal (W F) (W G))) →
          indexed b (fun T => ∃ F, binary d R F ∧ equal (W F) T)) ∧
       (∀ t b D, IntrinsicSum Q e e t → marks t b D →
          (∀ i U, marks t i U → ∀ p,
            (¬ p → marks t i (appendBit D p U)) ∧
            (p → ∀ k, IntrinsicSum Q b i k → marks t k (appendBit D p U))) ∧
          ∀ i j U V, marks t i U → marks t j V → ro_less Q e o i b → ro_less Q e o j b →
            ∀ p q, (p ∨ ¬ p) → (q ∨ ¬ q) →
              (equal (appendBit D p U) (appendBit D q V) ↔ (p ↔ q) ∧ equal U V)) ∧
       (∀ t d b m, IntrinsicSum Q e e t → rc_count Q e o b → ¬ SameRow Q b o → IntrinsicSum Q b b m →
          ∀ R A H J, level d R A → stable H → ¬ H A →
            (∀ U, level d R U → (J U ↔ H U ∨ equal A U)) →
            ∀ W, built d R W → fills t d R b W → tracks d R H W →
              ∃ Y, built d R Y ∧ fills t d R m Y ∧ tracks d R J Y) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ b, rpow_at Q e o t d b → ∀ R, SameViews Q R →
            ∃ W, built d R W ∧ fills t d R b W ∧ reflects d R W) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ p, IntrinsicSum Q d e p → ∀ R, SameViews Q R →
            (∀ W, balanced d R W → detects d R W →
              ∃ H, indexed p H ∧ ∀ T, H T → outputs d R W T) ∧
            ∃ W, built d R W ∧ codes t d R W ∧ fills t d R p W ∧ detects d R W ∧ indexed p (outputs d R W)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ b, rpow_at Q e o t d b → ∀ R, SameViews Q R →
            (∀ W, balanced d R W → detects d R W → selects d R W → indexed b (outputs d R W)) ∧
            ∃ W, built d R W ∧ fills t d R b W ∧ detects d R W ∧ selects d R W ∧ indexed b (outputs d R W)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ W, balanced d R W →
            balanced d R (across W) ∧
            ∀ F G, binary d R F → binary d R G →
              (equal (across W F) (across W G) ↔ equal (W F) (W G) ∨ equal (cross (W F)) (W G)) ∧
              ((∃ x, W F x x) → (∃ y, W G y y) →
                (equal (across W F) (across W G) ↔ equal (W F) (W G)))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ W, (produces d m R W ↔ selects d R W)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ b W, balanced d R W → fills t d R b W →
            indexed b (outputs d R (across W)) ∧
            (detects d R (across W) ↔ detects d R W) ∧
            (reflects d R (across W) ↔ reflects d R W) ∧
            ∀ F G, binary d R F → binary d R G →
              (equal (across W F) (across W G) ↔ equal (W F) (W G))) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d m p b,
            rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧ IntrinsicSum Q d e p ∧
            rpow_at Q e o t d b ∧ level m Q Q ∧
            ∀ R, SameViews Q R →
              (∀ W, balanced d R W → detects d R (across W) →
                (∃ H, indexed p H ∧ ∀ T, H T → outputs d R (across W) T) ∧
                (produces d m R (across W) ↔ reflects d R (across W)) ∧
                (produces d m R (across W) → indexed b (outputs d R (across W)))) ∧
              (∃ W, built d R W ∧ detects d R (across W) ∧ indexed p (outputs d R (across W)) ∧
                (∀ F, binary d R F → single m R (forbid d R F) ∧
                  (query Q e e (W F) ↔ ¬ finds m R (avoids (forbid d R F))) ∧
                  (¬ query Q e e (W F) ↔ finds m R (avoids (forbid d R F)))) ∧
                ∀ A B, level d R A → level d R B → ¬ equal A B →
                  equal (across W (equal A)) (across W (equal B)) ∧ ¬ produces d m R (across W)) ∧
              ∃ Y, built d R Y ∧ detects d R (across Y) ∧ produces d m R (across Y) ∧
                indexed b (outputs d R (across Y))) ∧
       (∀ d R W, balanced d R W → selects d R W → ∃ A, level d R A ∧
          ∀ F G, binary d R F → binary d R G →
            (sameOn d R F G ↔ equal (W F) (W G) ∧ (F A ↔ G A))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ H, binary d R H → thin d R H →
            ∀ W, tracks d R H W → selects d R W) ∧
       (∀ t d p, IntrinsicSum Q e e t → rc_count Q e o p →
          ∀ R H, binary d R H → indexed p (fun U => level d R U ∧ H U) →
            ∀ b, rpow_at Q e o t p b →
              ∃ W, built d R W ∧ fills t d R b W ∧ tracks d R H W) ∧
       (∀ t d b, IntrinsicSum Q e e t → ∀ R A, level d R A →
          ∀ Y, fills t d R b Y → tracks d R (fun U => ¬ equal A U) Y →
          ∀ W : ((X → X → Prop) → Prop) → X → X → Prop,
            (∀ F G, binary d R F → binary d R G →
              (sameOn d R F G ↔ equal (W F) (W G) ∧ (F A ↔ G A))) →
            ∃ H, indexed b H ∧ ∀ T, H T → outputs d R W T) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R A, level d R A → ∀ b Y, built d R Y → fills t d R b Y →
            tracks d R (fun U => ¬ equal A U) Y →
            ∃ W, built d R W ∧ reflects d R W ∧ tracks d R (fun U => ¬ equal A U) (across W) ∧
              (∀ F, binary d R F → (F A → equal (W F) (cross (Y F))) ∧
                (¬ F A → equal (W F) (Y F))) ∧
              ∀ F, binary d R F → equal (across W F) (across Y F)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d m p b,
            rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ rpow_at Q e o t p b ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (∀ W, balanced d R W → produces d m R (across W) →
                ∃ A, level d R A ∧
                  (∀ F G, binary d R F → binary d R G →
                    (sameOn d R F G ↔ equal (across W F) (across W G) ∧ (F A ↔ G A))) ∧
                  ∃ H, indexed b H ∧ ∀ T, H T → outputs d R (across W) T) ∧
              ∀ A, level d R A →
                ∃ W, built d R W ∧ reflects d R W ∧ detects d R W ∧ produces d m R W ∧
                  tracks d R (fun U => ¬ equal A U) (across W) ∧
                  indexed b (outputs d R (across W)) ∧ produces d m R (across W) ∧
                  equal (across W off) (across W (equal A)) ∧ ¬ detects d R (across W))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let off := fun _ : X → X → Prop => ¬ Q e e
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let walk := fun t n d R M Y H =>
         ∀ P : X → X → (X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
             P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
           (∀ i j k l A S T B C V W J L,
             rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
             SameViews Q A → root A S → root A T → ¬ equal S T →
             P i k S B V J → P i k T C W L →
             P j l A (fun F => ReadThrough Q (B F) (C F))
               (fun F => choose (query Q e e (B F)) (W F) (V F))
               (fun F U => level k S U ∨
                 (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
           P n d R M Y H
       let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
         (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
           (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
       let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
       let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
           (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
       let covers := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop)
           (H : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
         (∀ F U, H F U → level d R U) ∧
         (∀ F G, binary d R F → binary d R G →
           (∀ U, H F U → (F U ↔ G U)) → equal (Y F) (Y G) ∧ ∀ U, H F U ↔ H G U) ∧
         ∀ U, H off U ↔ level d R U ∧ ¬ equal (Y off) U
       let asks := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, SameRow Q j o → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
       let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → SameViews Q (W F)) ∧
         ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
           shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level d R (get T) ∧ (finds d R F → F (get T))
       let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
       let built := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ T, SameViews Q T → P (fun _ => T)) →
           (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
             P (fun F => choose (F A) U V)) →
           (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
       let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F →
           (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
         ∀ A, level d R A → marks t e (W (equal A))
       let traces := fun d R m (Y W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → level m Q (Y F)) ∧
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (W F) (W G)
       let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
         ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
           (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
       let driven := fun n d R Y H =>
         ∀ P : X → X → (X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ j k A, SameRow Q j o → SameRow Q k e → SameViews Q A →
             P j k A (fun _ => A) (fun _ _ => ¬ Q e e)) →
           (∀ i j k l A S T B V W J L,
             rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
             SameViews Q A → root A S → root A T → ¬ equal S T →
             emptyOn k S B → P i k S V J → P i k T W L →
             P j l A (fun F => choose (B F) (W F) (V F))
               (fun F U => level k S U ∨ (B F ∧ L F U) ∨ (¬ B F ∧ J F U))) →
           P n d R Y H
       (∀ d m, rc_count Q e o d → rc_count Q e o m →
          ∀ F G, indexed d F → indexed m G → (∀ U, F U → G U) → ¬ ro_less Q e o m d) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R S T, SameViews Q R → root R S → root R T → ¬ equal S T →
            ∀ U, (level m R U ↔ level d S U ∨ level d T U) ∧
              (level d S U → ¬ level d T U)) ∧
       (∀ t n d j m, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t j m →
          (ro_less Q e o n j ↔ ro_less Q e o d m)) ∧
       (∀ d p, rc_count Q e o d → IntrinsicSum Q d e p →
          ∀ F, indexed d F → ∀ A, (∀ U, F U → ¬ equal A U) →
            indexed p (fun U => F U ∨ equal A U)) ∧
       (∀ d, rc_count Q e o d → ∀ F, indexed d F →
          ∀ Y : (X → X → Prop) → X → X → Prop,
            (∀ A B, F A → F B → equal (Y A) (Y B) → equal A B) →
            ∃ H, indexed d H ∧ ∀ T, H T → ∃ A, F A ∧ equal (Y A) T) ∧
       (∃ name : (X → X → Prop) → Prop → X → X → Prop,
          (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
          ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
            (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → indexed d (level d R)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R h W, asks d R h W →
          ∃ m, rpow_at Q e o t h m ∧ ∃ Y, traces d R m Y W) ∧
       (∀ d m, rc_count Q e o d → ∀ R, indexed d (level d R) →
          ∀ Y W, traces d R m Y W → selects d R W →
            (∃ H, indexed d H ∧ ∀ T, H T → level m Q T) ∧
            (separates d R W → ∀ p, IntrinsicSum Q d e p →
              ∃ H, indexed p H ∧ ∀ T, H T → level m Q T)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h W, asks d R h W → selects d R W →
            ¬ ro_less Q e o h n ∧ (separates d R W → ro_less Q e o n h)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ M Y H, walk t n d R M Y H) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n d R M Y H, walk t n d R M Y H →
          SameViews Q R ∧ built d R M ∧ codes t d R M) ∧
       (∀ d R W, selects d R W → ∀ H, binary d R H →
          (∀ F, binary d R F → (∀ U, level d R U → H U → ¬ F U) → equal (W off) (W F)) →
          (∃ A, level d R A ∧ ∀ U, level d R U → ¬ equal A U → H U) ∧
          (separates d R W → ∀ U, level d R U → H U)) ∧
       (∀ d p, rc_count Q e o d → IntrinsicSum Q d e p →
          ∀ R, indexed d (level d R) → ∀ name, tags name → ∀ Y, chooses d R Y →
            (∀ U, outputs d R Y U ↔ level d R U) ∧ detects d R (report name Y) ∧
              indexed p (outputs d R (report name Y))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R M, codes t d R M →
          emptyOn d R (fun F => query Q e e (M F))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n d R M Y H, walk t n d R M Y H → driven n d R Y H) ∧
       (∀ k S B, emptyOn k S B → ∀ F G, binary k S F → binary k S G →
          sameOn k S F G → (B F ↔ B G)) ∧
       (∀ n d R Y H, driven n d R Y H → chooses d R Y) ∧
       (∀ d m R S, (∀ U, level d S U → level m R U) →
          ∀ n Y, asks d S n Y → asks m R n Y) ∧
       (∀ name, tags name → ∀ n d R Y H, driven n d R Y H →
          asks d R n Y ∧ ∀ j, IntrinsicSum Q n e j → asks d R j (report name Y)) ∧
       (∀ n d R Y H, driven n d R Y H → covers d R Y H) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ name, tags name → ∀ Y, chooses d R Y →
            selects d R Y ∧ selects d R (report name Y) ∧ selects d R (across (report name Y)) ∧
            ¬ separates d R Y ∧ ¬ separates d R (across (report name Y)) ∧
            ∀ F, binary d R F →
              level m R (report name Y F) ∧
              equal (ReadThrough Q (report name Y F) (report name Y F)) (Y F) ∧
              equal (cross (across (report name Y) F)) (Y F) ∧
              (avoids (forbid d R F) (report name Y F) ↔ finds m R (avoids (forbid d R F)))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ name, tags name → ∀ Y, chooses d R Y →
            detects d R (report name Y) → selects d R (report name Y) →
            (balanced d R (report name Y) ↔ SameRow Q n o)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R Y H, chooses d R Y → covers d R Y H → ∀ name, tags name →
            binary d R (H off) ∧
            (∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ indexed p (H off)) ∧
            (∀ U, (H off U ∨ equal (Y off) U) ↔ level d R U) ∧
            ∀ F, binary d R F → (∀ U, H off U → ¬ F U) →
              equal (Y off) (Y F) ∧
              (equal (report name Y off) (report name Y F) ↔ ¬ F (Y off))) ∧
       (∃ t name, IntrinsicSum Q e e t ∧ tags name ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d m j p,
            rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧
            IntrinsicSum Q d e p ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (∀ W, produces d m R W →
                (∀ h, asks d R h W → ¬ ro_less Q e o h n ∧ (separates d R W → ro_less Q e o n h)) ∧
                ∀ G, binary d R G →
                  (∀ F, binary d R F → (∀ U, level d R U → G U → ¬ F U) → equal (W off) (W F)) →
                  (∃ A, level d R A ∧ ∀ U, level d R U → ¬ equal A U → G U) ∧
                  (separates d R W → ∀ U, level d R U → G U)) ∧
              ∃ M Y H, walk t n d R M Y H ∧ chooses d R Y ∧ covers d R Y H ∧
                asks d R n Y ∧ produces d m R Y ∧ ¬ separates d R Y ∧ indexed d (outputs d R Y) ∧
                binary d R (H off) ∧ (∃ q, rc_count Q e o q ∧ IntrinsicSum Q q e d ∧ indexed q (H off)) ∧
                (∀ U, (H off U ∨ equal (Y off) U) ↔ level d R U) ∧
                asks d R j (report name Y) ∧ produces d m R (report name Y) ∧
                detects d R (report name Y) ∧ indexed p (outputs d R (report name Y)) ∧
                (balanced d R (report name Y) ↔ SameRow Q n o) ∧
                produces d m R (across (report name Y)) ∧ ¬ separates d R (across (report name Y)) ∧
                ∀ F, binary d R F →
                  level m R (report name Y F) ∧
                  equal (cross (across (report name Y) F)) (Y F) ∧
                  (avoids (forbid d R F) (report name Y F) ↔ finds m R (avoids (forbid d R F))))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let off := fun _ : X → X → Prop => ¬ Q e e
       let on := fun _ : X → X → Prop => Q e e
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let localAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) F A =>
         ∀ G, binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let viaTable := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∃ W, supplied d R W ∧ cells d R W ∧
           ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → (B F ↔ B G)
       let usesOne := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ A, level d R A ∧ ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → (B F ↔ B G)
       let viaUnit := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W, cells d R W ∧ ∀ F, binary d R F → SameViews Q (W F) ∧ (query Q e e (W F) ↔ B F)
       let scans := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             viaTable d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W, cells d R W ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let returnsViaPair := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level d R (get T) ∧ (finds d R F → F (get T))
       let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let overlay := fun m R B (T : X → X → Prop) i j =>
         T i j ∨ level m R (target Q i j) ∧ avoids B (target Q i j)
       let cover := fun d m R F => overlay m R (forbid d R F) Q
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F →
           (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
         ∀ A, level d R A → marks t e (W (equal A))
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let viaGate := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ A U V, level d R A ∧ SameViews Q U ∧ SameViews Q V ∧
           ∀ F, binary d R F →
             (query Q e e (choose (F A) U V) ↔ B F) ∧
             (cross (paired (choose (F A) U V)) e e ↔ B F)
       let built := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ T, SameViews Q T → P (fun _ => T)) →
           (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
             P (fun F => choose (F A) U V)) →
           (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
       let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
         ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
           (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
       let nested := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → F U → G U
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let chain := fun d R (Z : X → (X → X → Prop) → Prop) =>
         (∀ i, within d i → binary d R (Z i)) ∧
         (∀ U, level d R U → ¬ Z o U) ∧ (∀ U, level d R U → Z d U) ∧
         (∀ i j, within d i → within d j →
           ((sameOn d R (Z i) (Z j) ↔ SameRow Q i j) ∧
           (ro_less Q e o i j → nested d R (Z i) (Z j) ∧ ∃ A, level d R A ∧ Z j A ∧ ¬ Z i A))) ∧
         ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
           ∃ A, level d R A ∧ ¬ Z i A ∧
             ∀ U, level d R U → (Z j U ↔ Z i U ∨ equal A U)
       (∀ d R W, (∀ F, binary d R F → ∃ A, level d R A ∧ localAt d R W F A) ↔
          ∃ A, level d R A ∧ fixedAt d R W A) ∧
       (∀ d R A, level d R A → ∀ h j, rc_count Q e o h → IntrinsicSum Q h e j →
          ∀ H, binary d R H →
          ∀ k, rc_count Q e o k → ¬ ro_less Q e o h k → indexed k H →
            binary d R (fun U => H U ∨ equal A U) ∧
            ∃ l, rc_count Q e o l ∧ ¬ ro_less Q e o j l ∧ indexed l (fun U => H U ∨ equal A U)) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R → ∀ W, selects d R W → ∀ H, binary d R H →
            (∀ F, binary d R F → (∀ U, level d R U → H U → ¬ F U) → equal (W off) (W F)) →
            ∀ k h, rc_count Q e o k → rc_count Q e o h → indexed k H → ¬ ro_less Q e o h k →
              ¬ ro_less Q e o h p ∧ (separates d R W → ¬ ro_less Q e o h d)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ A0, level d R A0 → cells d R (cover d m R)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ((∃ A, level d R A ∧ ∀ F G, binary d R F → binary d R G →
              (F A ↔ G A) → (¬ finds d R F ↔ ¬ finds d R G)) ↔ SameRow Q n o)) ∧
       (∃ D, SameViews Q D ∧ ∀ b : Prop, b ∨ ¬ b →
          SameViews Q (choose b Q D) ∧ (query Q e e (choose b Q D) ↔ b) ∧
          ∀ c : Prop, c ∨ ¬ c → (equal (choose b Q D) (choose c Q D) ↔ (b ↔ c))) ∧
       (∀ d R W, supplied d R W → (cells d R W ↔ ∃ A, level d R A ∧ fixedAt d R W A)) ∧
       (∀ d R B, (∀ F, binary d R F → B F ∨ ¬ B F) →
          (viaTable d R B ↔ usesOne d R B) ∧ (usesOne d R B ↔ viaUnit d R B)) ∧
       (∀ d R h W, scans d R h W → rc_count Q e o h ∧
          ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧
            (∀ F, binary d R F → (∀ U, level d R U → H U → ¬ F U) → equal (W off) (W F)) ∧
            ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H) ∧
       (∀ d, rc_count Q e o d → ∀ R Z, chain d R Z → ∀ k, within d k →
          ∀ T (out : (X → X → Prop) → X → X → Prop),
            ∃ W, scans d R k W ∧ ∀ F, binary d R F →
              (∃ U, level d R U ∧ Z k U ∧ F U ∧ equal (W F) (out U)) ∨
              ((∀ U, level d R U → Z k U → ¬ F U) ∧ equal (W F) T)) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R → ∃ A W, level d R A ∧ scans d R p W ∧ selects d R W ∧
            (∀ F, binary d R F → level d R (W F)) ∧ equal (W off) (W (equal A)) ∧
            ¬ separates d R W) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ A, level d R A →
            ∃ W, scans d R d W ∧ selects d R W ∧ detects d R W ∧
              ∀ F, binary d R F → SameViews Q (W F)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ A, level d R A →
            cells d R (cover d m R) ∧
            (∀ F, binary d R F →
              (named (cover d m R F) ↔ ¬ finds d R F) ∧
              (query Q e e (cover d m R F) ↔ ¬ finds d R F)) ∧
            (viaTable d R (fun F => ¬ finds d R F) ↔ SameRow Q n o) ∧
            (viaUnit d R (fun F => ¬ finds d R F) ↔ SameRow Q n o) ∧
            ∃ M, built d R M ∧ codes t d R M ∧ supplied d R M ∧
              emptyOn d R (fun F => query Q e e (M F)) ∧ (cells d R M ↔ SameRow Q n o)) ∧
       (∀ d R B, (∀ F, binary d R F → B F ∨ ¬ B F) →
          (viaTable d R B ↔ viaPair d R B) ∧
          (∀ U, SameViews Q U → SameViews Q (paired U) ∧
            equal (cross (paired U)) (ReadThrough Q U U) ∧
            (cross (paired U) e e ↔ query Q e e U))) ∧
       (∀ d R,
          (∀ W, supplied d R W → (cells d R W ↔
            ∃ A, level d R A ∧ ∀ F, binary d R F → equal (W F) (choose (F A) (W on) (W off)))) ∧
          ∀ B, (∀ F, binary d R F → B F ∨ ¬ B F) → (viaPair d R B ↔ viaGate d R B)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h W, scans d R h W → separates d R W → ¬ ro_less Q e o h d) ∧
       (∀ d R h W, scans d R h W ↔ returnsViaPair d R h W) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d m p, rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (viaPair d R (fun F => ¬ finds d R F) ↔ SameRow Q n o) ∧
              (∀ h W, scans d R h W ↔ returnsViaPair d R h W) ∧
              (∀ h W, returnsViaPair d R h W →
                (produces d m R W → ¬ ro_less Q e o h p) ∧
                (separates d R W → ¬ ro_less Q e o h d)) ∧
              (∃ A W, level d R A ∧ returnsViaPair d R p W ∧ produces d m R W ∧
                (∀ F, binary d R F → level d R (W F)) ∧ equal (W off) (W (equal A)) ∧
                ¬ separates d R W) ∧
              ∃ W, returnsViaPair d R d W ∧ produces d m R W ∧ detects d R W ∧
                ∀ F, binary d R F → SameViews Q (W F))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
         L W ∨ derives d R V W
       let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let joins := fun d R k L W =>
         ∀ P : X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V, SameRow Q i o → S V → P i S V) →
           (∀ i j (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i (put d R S V) U → P j S U) →
           P k L W
       let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let covered := fun d R h W =>
         ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧ supports d R H W ∧
           ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H
       let bundle := fun (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) k H =>
         ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
           (∀ i j (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) Y,
             rc_count Q e o i → IntrinsicSum Q i e j → L Y → P i D →
             P j (fun F G => D F G ∧ equal (Y F) (Y G))) → P k H
       let layers := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i Y, SameRow Q i o → initial d R Y → P i Y) →
           (∀ i j Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
             combines d R Y Z V → P i Y → P i Z → P j V) → P h W
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let small := fun t d R b (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let factors := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun _ => Q)) →
           (∀ i j A U Y, rc_count Q e o i → IntrinsicSum Q i e j →
             level d R A → SameViews Q U → P i Y →
             P j (fun F => ReadThrough Q (Y F) (choose (F A) U Q))) → P h W
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let carries := fun t d R h b W =>
         ∃ M, factors d R h M ∧ small t d R b M ∧
           (∀ F, binary d R F → SameViews Q (M F) ∧ SameViews Q (across M F) ∧
             equal (cross (across M F)) (ReadThrough Q (M F) (M F))) ∧
           derives d R M (across M) ∧ derives d R (across M) M ∧ derives d R (across M) W
       let built := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ T, SameViews Q T → P (fun _ => T)) →
           (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
             P (fun F => choose (F A) U V)) →
           (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
       let records := fun t d R i b (H : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) W =>
         factors d R i W ∧ small t d R b W ∧
         ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → H F G
       let afterPair := fun t n d p b R W =>
         layers d R n W ∧
         ((SameRow Q p o ∨ SameRow Q p e) → layers d R o W ∧ joins d R o (initial d R) W) ∧
         ∀ k, rc_count Q e o k → IntrinsicSum Q k e p →
           joins d R k (initial d R) W ∧ carries t d R p b W
       let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let off := fun _ : X → X → Prop => ¬ Q e e
       let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let walk := fun t n d R M Y H =>
         ∀ P : X → X → (X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
             P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
           (∀ i j k l A S T B C V W J L,
             rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
             SameViews Q A → root A S → root A T → ¬ equal S T →
             P i k S B V J → P i k T C W L →
             P j l A (fun F => ReadThrough Q (B F) (C F))
               (fun F => choose (query Q e e (B F)) (W F) (V F))
               (fun F U => level k S U ∨
                 (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
           P n d R M Y H
       let bounds := fun n d m p R =>
         ∀ W,
           (∀ k, joins d R k (initial d R) W → ∀ h, IntrinsicSum Q k e h →
             (produces d m R W → ¬ ro_less Q e o h p) ∧
             (separates d R W → ¬ ro_less Q e o h d)) ∧
           (∀ i, layers d R i W →
             (produces d m R W → ro_less Q e o i n → SameRow Q p e ∧ SameRow Q i o) ∧
             (separates d R W → ¬ ro_less Q e o i n))
       let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
         ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
           (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
       let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level d R (get T) ∧ (finds d R F → F (get T))
       (∀ d R h D, bundle (initial d R) h D → rc_count Q e o h ∧
          ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧
            (∀ F G, binary d R F → binary d R G →
              (∀ U, level d R U → H U → (F U ↔ G U)) → D F G) ∧
            ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H) ∧
       (∀ t n d R M Y H, walk t n d R M Y H → layers d R n M) ∧
       (∀ d R k (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop)
            (Y Z V : ((X → X → Prop) → Prop) → X → X → Prop),
          L Y → combines d R Y Z V →
            ∀ H, bundle (put d R L V) k H → ∃ J, bundle L k J ∧
              ∀ F G, binary d R F → binary d R G → J F G → equal (Z F) (Z G) → H F G) ∧
       (∀ d R k L W, joins d R k L W → rc_count Q e o k ∧
          ∀ h, IntrinsicSum Q k e h → ∃ H, bundle L h H ∧
            ∀ F G, binary d R F → binary d R G → H F G → equal (W F) (W G)) ∧
       (∀ d R k L W, joins d R k L W →
          ∀ (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) i V, (∀ Y, L Y → S Y) → rc_count Q e o i →
            (∀ T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), (∀ Y, S Y → T Y) → T W → joins d R i T V) →
            ∃ h, IntrinsicSum Q i k h ∧ joins d R h S V) ∧
       (∀ d R k L W, joins d R k L W → ∀ h, SameRow Q k h → joins d R h L W) ∧
       (∀ d R L p q a b m, rc_count Q e o p → rc_count Q e o q →
          IntrinsicSum Q p e a → IntrinsicSum Q q e b → IntrinsicSum Q a b m →
          ∀ Y Z V, joins d R p L Y → joins d R q L Z → combines d R Y Z V →
            ∃ j, rc_count Q e o j ∧ IntrinsicSum Q j e m ∧ joins d R j L V) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R h W, layers d R h W →
          rc_count Q e o h ∧ ∀ b, rpow_at Q e o t h b →
            ∃ j, rc_count Q e o j ∧ IntrinsicSum Q j e b ∧ joins d R j (initial d R) W) ∧
       (∀ d R k W, joins d R k (initial d R) W →
          ∀ V, derives d R W V → joins d R k (initial d R) V) ∧
       (∀ t d b m, IntrinsicSum Q e e t → rc_count Q e o b → ¬ SameRow Q b o → IntrinsicSum Q b b m →
          ∀ R A, level d R A → ∀ W, small t d R b W →
            ∃ D, SameViews Q D ∧ small t d R m (fun F => ReadThrough Q (W F) (choose (F A) D Q)) ∧
              ∀ F G, binary d R F → binary d R G →
                (equal (ReadThrough Q (W F) (choose (F A) D Q))
                  (ReadThrough Q (W G) (choose (G A) D Q)) ↔ (F A ↔ G A) ∧ equal (W F) (W G))) ∧
       (∀ d R A, level d R A → ∀ h, rc_count Q e o h →
          ∀ k, rc_count Q e o k → ¬ ro_less Q e o h k →
            ∀ H : (X → X → Prop) → Prop, (∀ U, H U → level d R U) → indexed k H →
              ∃ D, bundle (initial d R) h D ∧
                ∀ F G, binary d R F → binary d R G → D F G → ∀ U, H U → (F U ↔ G U)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n d R M Y H, walk t n d R M Y H →
          ∀ W, supports d R (level d R) W → layers d R n W) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R i j, rc_count Q e o i → IntrinsicSum Q i e j →
          ∀ b m, rpow_at Q e o t i b → IntrinsicSum Q b b m →
          ∀ H W, records t d R i b H W → ∀ Y, initial d R Y →
            ∃ V, records t d R j m (fun F G => H F G ∧ equal (Y F) (Y G)) V) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R h D, bundle (initial d R) h D →
          ∀ b, rpow_at Q e o t h b → ∃ W, records t d R h b D W) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R b W, small t d R b W →
          (∀ F, binary d R F → SameViews Q (W F) ∧ SameViews Q (across W F) ∧
            equal (cross (across W F)) (ReadThrough Q (W F) (W F))) ∧
          derives d R W (across W) ∧ derives d R (across W) W) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R → ∀ W H, binary d R H → supports d R H W →
            ∀ k, rc_count Q e o k → indexed k H →
              (selects d R W → ¬ ro_less Q e o k p) ∧ (separates d R W → ¬ ro_less Q e o k d)) ∧
       (∀ d R h W, factors d R h W → built d R W ∧
          (SameRow Q h o → ∀ F G, binary d R F → binary d R G → equal (W F) (W G)) ∧
          ∀ k, rc_count Q e o k → IntrinsicSum Q k e h → joins d R k (initial d R) W) ∧
       (∀ d R k W, joins d R k (initial d R) W → rc_count Q e o k ∧
          ∀ h, IntrinsicSum Q k e h → covered d R h W) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R A, level d R A → ∀ k h b, rc_count Q e o k →
          IntrinsicSum Q k e h → rpow_at Q e o t h b → ∀ W,
            (joins d R k (initial d R) W ↔ covered d R h W) ∧
            (covered d R h W ↔ carries t d R h b W)) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R → ∀ W h, rc_count Q e o h → covered d R h W →
            (selects d R W → ¬ ro_less Q e o h p) ∧
            (separates d R W → ¬ ro_less Q e o h d)) ∧
       (∀ t n d p h b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t h b →
          ¬ ro_less Q e o b p → ro_less Q e o h n → SameRow Q p e ∧ SameRow Q h o) ∧
       (∀ t n d p m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → bounds n d m p R) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R M Y H, walk t n d R M Y H → ∀ W,
            (supports d R (level d R) W ↔ layers d R n W) ∧
            (layers d R n W ↔ joins d R p (initial d R) W)) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d → rc_count Q e o p →
          IntrinsicSum Q p e d → ∀ R A, level d R A → ∀ W, tracks d R (fun U => ¬ equal A U) W →
            covered d R p W ∧ supports d R (level d R) W ∧
            (SameRow Q p o → initial d R W) ∧ (SameRow Q p e → initial d R W)) ∧
       (∀ t n d p b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t p b →
          ∀ R M Y H, walk t n d R M Y H → ∀ A, level d R A →
            ∀ W, tracks d R (fun U => ¬ equal A U) W → afterPair t n d p b R W) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d m p b c,
            rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            rpow_at Q e o t p b ∧ rpow_at Q e o t d c ∧ level d Q Q ∧
            ∀ R, SameViews Q R → bounds n d m p R ∧
              (∃ M Y H, walk t n d R M Y H ∧ layers d R n M ∧ joins d R p (initial d R) M ∧
                emptyOn d R (fun F => query Q e e (M F)) ∧ separates d R M) ∧
              (∃ A, level d R A) ∧
              ∀ A, level d R A → ∃ W,
                produces d m R W ∧ detects d R W ∧ layers d R n W ∧
                joins d R p (initial d R) W ∧ carries t d R d c W ∧
                tracks d R (fun U => ¬ equal A U) (across W) ∧
                produces d m R (across W) ∧ equal (across W off) (across W (equal A)) ∧
                ¬ separates d R (across W) ∧ afterPair t n d p b R (across W))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let built := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ T, SameViews Q T → P (fun _ => T)) →
           (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
             P (fun F => choose (F A) U V)) →
           (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
       let fills := fun t d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)) ∧
         ∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (W F)
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let checksAll := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T → ∀ U, level m R U →
             (check T U ↔ avoids (forbid d R F) U)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W, cells d R W ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let returnsViaPair := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let asks := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, SameRow Q j o → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → level b Q (W F)
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let traces := fun d R m (Y W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → level m Q (Y F)) ∧
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (W F) (W G)
       let conflict := fun d m R (F G : (X → X → Prop) → Prop) =>
         ∃ U, level m R U ∧
           ((avoids (forbid d R F) U ∧ ¬ avoids (forbid d R G) U) ∨
            (avoids (forbid d R G) U ∧ ¬ avoids (forbid d R F) U))
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let protects := fun d R b (W Z : ((X → X → Prop) → Prop) → X → X → Prop) =>
         fits d R b Z ∧ (∀ F, binary d R F → root (W F) (Z F) ∧ equal (cross (across Z F)) (W F)) ∧
           ∀ F G, binary d R F → binary d R G →
             (equal (across Z F) (across Z G) ↔ equal (W F) (W G))
       let retains := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let viaTable := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∃ W, supplied d R W ∧ cells d R W ∧
           ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → (B F ↔ B G)
       let scans := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             viaTable d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
       let nested := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → F U → G U
       let chain := fun d R (Z : X → (X → X → Prop) → Prop) =>
         (∀ i, within d i → binary d R (Z i)) ∧
         (∀ U, level d R U → ¬ Z o U) ∧ (∀ U, level d R U → Z d U) ∧
         (∀ i j, within d i → within d j →
           ((sameOn d R (Z i) (Z j) ↔ SameRow Q i j) ∧
           (ro_less Q e o i j → nested d R (Z i) (Z j) ∧ ∃ A, level d R A ∧ Z j A ∧ ¬ Z i A))) ∧
         ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
           ∃ A, level d R A ∧ ¬ Z i A ∧
             ∀ U, level d R U → (Z j U ↔ Z i U ∨ equal A U)
       let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
       let loses := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∃ G, binary d R G ∧ ¬ sameOn d R F G ∧
           equal (cross (W F)) (W G) ∧ equal (across W F) (across W G)
       let recovers := fun (H get : (X → X → Prop) → X → X → Prop) =>
         ∀ U, SameViews Q U → ∀ T, equal (paired U) T → equal (H U) (get T)
       let invariant := fun H : (X → X → Prop) → X → X → Prop =>
         (∀ U V, SameViews Q U → SameViews Q V → equal U V → equal (H U) (H V)) ∧
         ∀ U, SameViews Q U → equal (H U) (H (cross U))
       let signal := fun D (U : X → X → Prop) (F : (X → X → Prop) → Prop) =>
         choose (F (ReadThrough Q U U)) Q D
       let off := fun _ : X → X → Prop => ¬ Q e e
       (∀ d, rc_count Q e o d → ∀ F, indexed d F →
          ∀ Y : (X → X → Prop) → (X → X → Prop) → Prop,
            (∀ A, F A → ∃ U, Y A U) →
            (∀ A B U V, F A → F B → Y A U → Y B V → equal U V → equal A B) →
            ∃ H, indexed d H ∧ ∀ T, H T → ∃ A U, F A ∧ Y A U ∧ equal U T) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ W, checksAll d m R W ↔ retains d R W) ∧
       (∀ d, rc_count Q e o d → ∀ R Z, chain d R Z → ∀ k, within d k →
          ∀ W, supports d R (Z k) W → ∃ Y, scans d R k Y ∧ asks d R k Y ∧
            ∀ F, binary d R F → equal (Y F) (W F)) ∧
       (∀ b, rc_count Q e o b → ∀ H G, indexed b H → indexed b G →
          (∀ U, H U → G U) → (∀ T U, G T → G U → equal T U ∨ ¬ equal T U) →
          ∀ T, G T → ∃ U, H U ∧ equal U T) ∧
       (∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∀ W, retains d R W →
            ∀ S : (X → X → Prop) → Prop,
              (∀ F, binary d R F → ∃ G, binary d R G ∧ sameOn d R F G ∧ S (W G)) →
              ∃ H, indexed b H ∧ ∀ T, H T → ∃ G, binary d R G ∧ S (W G) ∧ equal (W G) T) ∧
       (∃ D, SameViews Q D ∧ ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            ∀ U, level m R U → cells d R (signal D U) ∧
              ∀ F, binary d R F → SameViews Q (signal D U F) ∧
                (cross (paired (signal D U F)) e e ↔ avoids (forbid d R F) U) ∧
                ∀ V, level m R V → ∀ G, binary d R G →
                  (equal (paired (signal D U F)) (paired (signal D V G)) ↔
                    (avoids (forbid d R F) U ↔ avoids (forbid d R G) V))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ U, level m R U →
            viaPair d R (fun F => avoids (forbid d R F) U) ∧
            (∃ F, binary d R F ∧ avoids (forbid d R F) U) ∧
            (∃ F, binary d R F ∧ ¬ avoids (forbid d R F) U)) ∧
       (∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∀ W, retains d R W →
            (∀ h c, rpow_at Q e o t h c → fits d R c W → ¬ ro_less Q e o h d) ∧
            (fits d R b W → reflects d R W ∧ ∀ T, outputs d R W T ↔ level b Q T)) ∧
       (∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∀ W, retains d R W → fits d R b W →
            reflects d R W ∧ (∀ T, outputs d R W T ↔ level b Q T) ∧ loses d R W) ∧
       (∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R W, fits d R b W → ∃ Z, protects d R c W Z) ∧
       (∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∀ h c, rpow_at Q e o t h c →
            ∀ W, fits d R c W → retains d R (across W) → ro_less Q e o d h) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ W, (∀ F, binary d R F → SameViews Q (W F)) →
            (checksAll d m R (across W) ↔ checksAll d m R W ∧
              ∀ F G, binary d R F → binary d R G → equal (cross (W F)) (W G) → sameOn d R F G)) ∧
       (∀ t n d m b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → rpow_at Q e o t d b →
          ∀ R, SameViews Q R →
            ∃ M W, built d R M ∧ fills t d R b M ∧ indexed b (outputs d R (across M)) ∧
              checksAll d m R (across M) ∧ produces d m R (across M) ∧
              (∀ F, binary d R F → equal (W F) (across M F)) ∧
              returnsViaPair d R d W ∧ asks d R d W ∧ checksAll d m R W) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ F G, binary d R F → binary d R G →
            (¬ sameOn d R F G ↔ conflict d m R F G)) ∧
       (∃ lift : (X → X → Prop) → X → X → Prop,
          (∀ T, SameViews Q T → SameViews Q (lift T) ∧ equal (paired (lift T)) T) ∧
          (∀ U, SameViews Q U → ∀ T, equal (paired U) T →
            equal U (lift T) ∨ equal (cross U) (lift T)) ∧
          (∀ H, ((∃ get, recovers H get) ↔ invariant H) ∧
            (invariant H ↔ recovers H (fun T => H (lift T)))) ∧
          recovers (fun U => ReadThrough Q U U) cross ∧
          ¬ ∃ get, recovers (fun U => U) get) ∧
       (∀ t n d m b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → rpow_at Q e o t d b →
          ∀ R, SameViews Q R →
            ∀ h W, asks d R h W → checksAll d m R W →
              ¬ ro_less Q e o h d ∧
              (SameRow Q h d → ∃ Y, traces d R b Y W ∧ checksAll d m R Y)) ∧
       (∀ t n d m b c, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → rpow_at Q e o t d b → IntrinsicSum Q b b c →
          ∀ R, SameViews Q R →
            ∀ Y, fits d R b Y → checksAll d m R Y →
              reflects d R Y ∧ (∀ T, outputs d R Y T ↔ level b Q T) ∧
              ¬ checksAll d m R (across Y) ∧
              (¬ finds m R (avoids (forbid d R off)) ∧
                ∃ G, binary d R G ∧ finds m R (avoids (forbid d R G)) ∧
                  equal (across Y off) (across Y G)) ∧
              (∀ F, binary d R F → ∃ G, binary d R G ∧ conflict d m R F G ∧
                equal (cross (Y F)) (Y G) ∧ equal (across Y F) (across Y G)) ∧
              ∃ Z, protects d R c Y Z ∧ checksAll d m R (across Z)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d m b j c,
            rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧ rpow_at Q e o t d b ∧
            IntrinsicSum Q d e j ∧ IntrinsicSum Q b b c ∧ rpow_at Q e o t j c ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (∀ U, level m R U →
                viaPair d R (fun F => avoids (forbid d R F) U) ∧
                (∃ F, binary d R F ∧ avoids (forbid d R F) U) ∧
                (∃ F, binary d R F ∧ ¬ avoids (forbid d R F) U)) ∧
              (∀ h W, asks d R h W → checksAll d m R W →
                ¬ ro_less Q e o h d ∧
                (SameRow Q h d → ∃ Y, traces d R b Y W ∧ checksAll d m R Y)) ∧
              (∀ h k, rpow_at Q e o t h k → ∀ Y, fits d R k Y →
                checksAll d m R (across Y) → ro_less Q e o d h) ∧
              (∀ Y, fits d R b Y → checksAll d m R Y →
                reflects d R Y ∧ (∀ T, outputs d R Y T ↔ level b Q T) ∧
                ¬ checksAll d m R (across Y) ∧
                (¬ finds m R (avoids (forbid d R off)) ∧
                  ∃ G, binary d R G ∧ finds m R (avoids (forbid d R G)) ∧
                    equal (across Y off) (across Y G)) ∧
                (∀ F, binary d R F → ∃ G, binary d R G ∧ conflict d m R F G ∧
                  equal (cross (Y F)) (Y G) ∧ equal (across Y F) (across Y G)) ∧
                ∃ Z, protects d R c Y Z ∧ checksAll d m R (across Z)) ∧
              ∃ M W, built d R M ∧ fills t d R b M ∧ indexed b (outputs d R (across M)) ∧
                checksAll d m R (across M) ∧ produces d m R (across M) ∧
                (∀ F, binary d R F → equal (W F) (across M F)) ∧
                returnsViaPair d R d W ∧ asks d R d W ∧ checksAll d m R W)) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
         L W ∨ derives d R V W
       let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
       let runs := fun d R k h L W =>
         ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a S T, SameRow Q i o → SameRow Q a o → P i a S (fun _ => T)) →
           (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
           (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → reads d R M B → P i a S Y → P i a S Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j b S V) → P k h L W
       let bounded := fun d R k h L W =>
         ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a S T, rc_count Q e o i → rc_count Q e o a → P i a S (fun _ => T)) →
           (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
           (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → reads d R M B → P i a S Y → P i a S Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j b S V) → P k h L W
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let off := fun _ : X → X → Prop => ¬ Q e e
       let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let checksAll := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T → ∀ U, level m R U →
             (check T U ↔ avoids (forbid d R F) U)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let answers := fun d R W B =>
         reads d R W B ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let accepts := fun d m R F => finds m R (avoids (forbid d R F))
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let walk := fun t n d R M Y H =>
         ∀ P : X → X → (X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
             P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
           (∀ i j k l A S T B C V W J L,
             rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
             SameViews Q A → root A S → root A T → ¬ equal S T →
             P i k S B V J → P i k T C W L →
             P j l A (fun F => ReadThrough Q (B F) (C F))
               (fun F => choose (query Q e e (B F)) (W F) (V F))
               (fun F U => level k S U ∨
                 (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
           P n d R M Y H
       let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
         (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
           (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
       let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
           (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
       let joins := fun d R k L W =>
         ∀ P : X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V, SameRow Q i o → S V → P i S V) →
           (∀ i j (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i (put d R S V) U → P j S U) →
           P k L W
       let possible := fun d R k h W =>
         ∀ S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), (∀ U, initial d R U → S U) → runs d R k h S W
       let forkAt := fun d R (B : ((X → X → Prop) → Prop) → Prop)
           (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
       let bundle := fun (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) k H =>
         ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
           (∀ i j (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) Y,
             rc_count Q e o i → IntrinsicSum Q i e j → L Y → P i D →
             P j (fun F G => D F G ∧ equal (Y F) (Y G))) → P k H
       let asks := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, SameRow Q j o → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let held := fun d R k (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F →
           ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧
             (∀ G, binary d R G → (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)) ∧
             ∃ i, rc_count Q e o i ∧ ¬ ro_less Q e o k i ∧ indexed i H
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W, cells d R W ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let returnsViaPair := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let routed := fun d R k h L W =>
         ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a S T, SameRow Q i o → SameRow Q a o → P i a S (fun _ => T)) →
           (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
           (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → answers d R M B → P i a S Y → P i a S Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j b S V) → P k h L W
       (∀ d R k h L W, bounded d R k h L W → rc_count Q e o k ∧ asks d R h W ∧
          ∀ K, L K → ∀ F, binary d R F → ∃ H, bundle L k H ∧
            ∀ G, binary d R G → H F G → equal (W F) (W G)) ∧
       (∀ d R k h L W, runs d R k h L W →
          ∀ i a, SameRow Q k i → SameRow Q h a → runs d R i a L W) ∧
       (∀ d R k L W, joins d R k L W →
          ∀ (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) i h V,
            (∀ Y, L Y → S Y) → rc_count Q e o i →
            (∀ T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop),
              (∀ Y, S Y → T Y) → T W → runs d R i h T V) →
            ∃ j, IntrinsicSum Q i k j ∧ runs d R j h S V) ∧
       (∀ name, tags name → ∀ d R A, level d R A →
          ∀ S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
            (∀ W, initial d R W → S W) → ∀ i j, SameRow Q i o → IntrinsicSum Q i e j →
              runs d R e j S (report name (fun _ => A))) ∧
       (∀ d R k M, joins d R k (initial d R) M →
          ∀ B, reads d R M B → ∀ i j a b s,
            rc_count Q e o i → IntrinsicSum Q i e j →
            rc_count Q e o a → IntrinsicSum Q a e b → IntrinsicSum Q j k s →
            ∀ Y Z V, possible d R i a Y → possible d R i a Z → forkAt d R B Y Z V →
              possible d R s b V) ∧
       (∀ t n d R M Y H, walk t n d R M Y H →
          ∀ m A, (∀ U, level d R U → level m A U) →
            ∃ k, rc_count Q e o k ∧ IntrinsicSum Q k e d ∧ joins m A k (initial m A) M) ∧
       (∀ d R A, level d R A → ∀ k h W, bounded d R k h (initial d R) W →
          rc_count Q e o k ∧ asks d R h W ∧ held d R k W) ∧
       (∀ t n d p m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            ∀ k h W, bounded d R k h (initial d R) W →
              (separates d R W → ¬ ro_less Q e o k d) ∧
              (produces d m R W → ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n ∧
                (separates d R W → ro_less Q e o n h)) ∧
              (checksAll d m R W → ¬ ro_less Q e o h d)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n d R M Y H, walk t n d R M Y H →
          ∀ m A, (∀ U, level d R U → level m A U) →
            reads m A M (fun F => query Q e e (M F)) ∧
            ∀ F, binary m A F → SameViews Q (M F) ∧
              (cross (paired (M F)) e e ↔ query Q e e (M F))) ∧
       (∀ name, tags name → ∀ d R B Y Z V, forkAt d R B Y Z V →
          (∀ F, binary d R F → level d R (Y F)) →
          (∀ F, binary d R F → level d R (Z F)) →
            forkAt d R B (report name Y) (report name Z) (report name V)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ name, tags name →
          ∀ n d R M Y H, walk t n d R M Y H →
            ∀ p, rc_count Q e o p → IntrinsicSum Q p e d →
              possible d R p n Y ∧
              ∀ j, IntrinsicSum Q n e j → possible d R d j (report name Y)) ∧
       (∀ d R k h L W, bounded d R k h L W →
          ∀ B, reads d R W B → (∃ F, binary d R F ∧ B F) → (∃ G, binary d R G ∧ ¬ B G) →
            ¬ ro_less Q e o k e ∧ ¬ ro_less Q e o h e) ∧
       (∀ d R p k, rc_count Q e o p → IntrinsicSum Q p e k →
          ∀ M, joins d R p (initial d R) M → ∀ B, reads d R M B →
            ∃ W, runs d R k e (initial d R) W ∧ answers d R W B) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            ∀ U, level m R U →
              (∃ W, runs d R e e (initial d R) W ∧
                answers d R W (fun F => avoids (forbid d R F) U)) ∧
              ∀ k h W, bounded d R k h (initial d R) W →
                reads d R W (fun F => avoids (forbid d R F) U) →
                ¬ ro_less Q e o k e ∧ ¬ ro_less Q e o h e) ∧
       (∀ t n d p m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ M Y H, walk t n d R M Y H →
            (∃ W, runs d R d e (initial d R) W ∧ answers d R W (accepts d m R)) ∧
            ∀ k h W, bounded d R k h (initial d R) W → reads d R W (accepts d m R) →
              ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h e) ∧
       (∀ d R k h L W, runs d R k h L W →
          ¬ ro_less Q e o k h ∧
          (SameRow Q k h → (∀ V, L V → initial d R V) → returnsViaPair d R h W)) ∧
       (∀ d R A, level d R A → ∀ h W,
          (runs d R h h (initial d R) W ↔ returnsViaPair d R h W)) ∧
       (∀ t n d p m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            (∃ W, runs d R d d (initial d R) W ∧ checksAll d m R W ∧ produces d m R W) ∧
            ∀ k h W, bounded d R k h (initial d R) W → checksAll d m R W →
              ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
       (∃ t name, IntrinsicSum Q e e t ∧ tags name ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d p m j,
            rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (∀ U, level m R U →
                (∃ W, runs d R e e (initial d R) W ∧
                  answers d R W (fun F => avoids (forbid d R F) U)) ∧
                ∀ k h W, bounded d R k h (initial d R) W →
                  reads d R W (fun F => avoids (forbid d R F) U) →
                  ¬ ro_less Q e o k e ∧ ¬ ro_less Q e o h e) ∧
              (∀ k h W, bounded d R k h (initial d R) W →
                (separates d R W → ¬ ro_less Q e o k d) ∧
                (produces d m R W → ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n ∧
                  (separates d R W → ro_less Q e o n h)) ∧
                (checksAll d m R W → ¬ ro_less Q e o h d)) ∧
              ((∃ W, runs d R d e (initial d R) W ∧ answers d R W (accepts d m R)) ∧
              ∀ k h W, bounded d R k h (initial d R) W → reads d R W (accepts d m R) →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h e) ∧
              ((∃ W, runs d R d d (initial d R) W ∧ checksAll d m R W ∧ produces d m R W) ∧
              ∀ k h W, bounded d R k h (initial d R) W → checksAll d m R W →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
              ∃ M Y H, walk t n d R M Y H ∧
                runs d R p n (initial d R) Y ∧ produces d m R Y ∧ ¬ separates d R Y ∧
                runs d R d j (initial d R) (report name Y) ∧
                produces d m R (report name Y) ∧ detects d R (report name Y) ∧
                separates d R (report name Y) ∧
                ∀ F, binary d R F → level m R (report name Y F) ∧
                  equal (cross (paired (report name Y F))) (Y F) ∧
                  (avoids (forbid d R F) (report name Y F) ↔ accepts d m R F)) ∧
       (∀ d R k h W,
          (runs d R k h (initial d R) W ↔ routed d R k h (initial d R) W)) ∧
       (∀ d R k h L W, runs d R k h L W → bounded d R k h L W)) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let fixAt := fun (A : X → X → Prop) (p : Prop) (F : ((X → X → Prop) → Prop)) U =>
         (equal A U ∧ p) ∨ (¬ equal A U ∧ F U)
       let localOn := fun d R (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → C (g F)) ∧
         ∀ M, S M → initial d R (fun F => M (g F))
       let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
       let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, C F → B F ∨ ¬ B F) ∧
         ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
       let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
       let adaptive := fun k h C L W =>
         ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
           (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
           (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → probe D M B →
             P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
             routes D B Y Z V → P j b D S V) → P k h C L W
       let direct := fun d R k W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
           (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
             level d R A → P i Y → P i Z →
             (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
             P j V) → P k W
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
         L W ∨ derives d R V W
       let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
       let bounded := fun d R k h L W =>
         ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a S T, rc_count Q e o i → rc_count Q e o a → P i a S (fun _ => T)) →
           (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
           (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → reads d R M B → P i a S Y → P i a S Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j b S V) → P k h L W
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W, cells d R W ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let returnsViaPair := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let restrictTo := fun (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A p F => g (fixAt A p F)
       let unchanged := fun d R (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A p =>
         ∀ F, binary d R F → (F A ↔ p) →
           ∀ M, S M → equal (M (g F)) (M (restrictTo g A p F))
       let reduces := fun d R k C S (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ g, localOn d R C S g → direct d R k (fun F => W (g F))
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let asks := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, SameRow Q j o → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → level b Q (W F)
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
       let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, binary d R F → C F ∨ ¬ C F) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
       let resolves := fun d R => ∀ C, clear d R C →
         (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
       let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
       let stored := fun d R b H V => binary d R H ∧ fits d R b V ∧ tracks d R H V
       let records := fun d R b => ∀ H, binary d R H → ∃ V, stored d R b H V
       let covers := fun d R b (C : (((X → X → Prop) → Prop) → Prop)) (S T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
         ∀ M, S M → ∃ H V, stored d R b H V ∧ T V ∧
           ∀ F G, C F → C G → equal (V F) (V G) → equal (M F) (M G)
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let protects := fun d R b (W Z : ((X → X → Prop) → Prop) → X → X → Prop) =>
         fits d R b Z ∧ (∀ F, binary d R F → root (W F) (Z F) ∧ equal (cross (across Z F)) (W F)) ∧
           ∀ F G, binary d R F → binary d R G →
             (equal (across Z F) (across Z G) ↔ equal (W F) (W G))
       let recorded := fun d R b V => ∃ H, stored d R b H V
       let transmitted := fun (lift : ((X → X → Prop) → X → X → Prop)) (V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         across (fun F => lift (V F))
       let clean := fun d R b c (lift : ((X → X → Prop) → X → X → Prop)) (V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         recorded d R b V ∧ protects d R c V (fun F => lift (V F))
       let transit := fun d R b c lift k h L W =>
         ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a S T, rc_count Q e o i → rc_count Q e o a → P i a S (fun _ => T)) →
           (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → clean d R b c lift Y → clean d R b c lift Z → clean d R b c lift V →
             combines d R (transmitted lift Y) (transmitted lift Z) V →
             P i a (put d R S V) U → P j a S U) →
           (∀ i j a x (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e x →
             S M → clean d R b c lift M → reads d R (transmitted lift M) B →
             P i a S Y → P i a S Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j x S V) → P k h L W
       let ready := fun d R b c (lift : ((X → X → Prop) → X → X → Prop)) => ∀ V, fits d R b V →
         protects d R c V (fun F => lift (V F))
       let extendsOn := fun d R b c lift k h (C : (((X → X → Prop) → Prop) → Prop)) T (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∃ V, transit d R b c lift k h T V ∧ ∀ F, C F → equal (W F) (V F)) ∧
         ((∀ F, binary d R F → C F) → transit d R b c lift k h T W)
       let region := fun d R b (C : (((X → X → Prop) → Prop) → Prop)) S T =>
         (∀ F, C F → binary d R F) ∧ clear d R C ∧ covers d R b C S T
       let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
         (∀ A, SameViews Q A → root A (lift A)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let off := fun _ : X → X → Prop => ¬ Q e e
       let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let checksAll := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T → ∀ U, level m R U →
             (check T U ↔ avoids (forbid d R F) U)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let answers := fun d R W B =>
         reads d R W B ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let accepts := fun d m R F => finds m R (avoids (forbid d R F))
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let walk := fun t n d R M Y H =>
         ∀ P : X → X → (X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
             P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
           (∀ i j k l A S T B C V W J L,
             rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
             SameViews Q A → root A S → root A T → ¬ equal S T →
             P i k S B V J → P i k T C W L →
             P j l A (fun F => ReadThrough Q (B F) (C F))
               (fun F => choose (query Q e e (B F)) (W F) (V F))
               (fun F U => level k S U ∨
                 (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
           P n d R M Y H
       let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
         (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
           (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
       let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
           (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
       let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∀ F, C F → named (W F)) ∧
         ∀ F, C F → ∀ i j, ∃ M, S M ∧
           ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
       let flexible := fun k h C L W =>
         ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
           (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
           (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
           (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → probe D M B →
             P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
             routes D B Y Z V → P j b D S V) → P k h C L W
       (∀ d R i j, rc_count Q e o i → IntrinsicSum Q i e j →
          ∀ A, level d R A → ∀ W : (((X → X → Prop) → Prop) → X → X → Prop),
            (∀ p : Prop, p ∨ ¬ p → ∃ V, direct d R i V ∧
              ∀ F, binary d R F → (F A ↔ p) → equal (W F) (V F)) →
            direct d R j W) ∧
       (∀ k h C L W, adaptive k h C L W → ∀ F G, C F → C G →
          (∀ M, L M → equal (M F) (M G)) → equal (W F) (W G)) ∧
       (∀ d R k h L W, bounded d R k h L W → adaptive k h (binary d R) L W) ∧
       (∀ d R A, level d R A → ∀ p : Prop, p ∨ ¬ p →
          (∀ F, binary d R F → binary d R (fixAt A p F)) ∧
          (∀ F, fixAt A p F A ↔ p) ∧
          (∀ (F G : (X → X → Prop) → Prop) U, (F U ↔ G U) → (fixAt A p F U ↔ fixAt A p G U)) ∧
          ∀ F, binary d R F → (F A ↔ p) → sameOn d R F (fixAt A p F)) ∧
       (∀ d R k W, direct d R k W → returnsViaPair d R k W) ∧
       (∀ d R k h C L W, adaptive k h C L W →
          (∀ F, binary d R F → C F ∨ ¬ C F) →
          ∃ V, asks d R h V ∧ ∀ F, binary d R F → C F → equal (V F) (W F)) ∧
       (∀ d R C S g, localOn d R C S g → ∀ A, level d R A → ∀ p : Prop, p ∨ ¬ p →
          localOn d R C S (restrictTo g A p) ∧ unchanged d R S g A p ∧
            ∀ M : (((X → X → Prop) → Prop) → X → X → Prop), fixedAt d R (fun F => M (g F)) A →
              ∀ F G, binary d R F → binary d R G →
                equal (M (restrictTo g A p F)) (M (restrictTo g A p G))) ∧
       (∀ d R C S g, localOn d R C S g → ∀ Y Z V, S Y → S Z → mix C Y Z V →
          ∃ A, level d R A ∧ ∀ p : Prop, p ∨ ¬ p →
            localOn d R C (enlarge C S V) (restrictTo g A p) ∧ unchanged d R S g A p) ∧
       (∀ d R C S g, localOn d R C S g → ∀ M B, S M → probe C M B →
          ∃ A, level d R A ∧ ∀ p : Prop, p ∨ ¬ p →
            unchanged d R S g A p ∧
              (localOn d R (fun F => C F ∧ B F) S (restrictTo g A p) ∨
               localOn d R (fun F => C F ∧ ¬ B F) S (restrictTo g A p))) ∧
       (∀ d R k h C L W, adaptive k h C L W → reduces d R k C L W) ∧
       (∀ d R A, level d R A → ∀ k W,
          ((∃ h, adaptive k h (binary d R) (initial d R) W) ↔ direct d R k W) ∧
          (direct d R k W ↔ returnsViaPair d R k W) ∧
          (returnsViaPair d R k W ↔ ∃ h, bounded d R k h (initial d R) W)) ∧
       (∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∃ Y, archive d R b Y) ∧
       (∀ t d b, IntrinsicSum Q e e t → rpow_at Q e o t d b →
          ∀ R Y, archive d R b Y → resolves d R) ∧
       (∀ d R b Y, archive d R b Y → records d R b) ∧
       (∀ d R b, records d R b → covers d R b (binary d R) (initial d R) (initial d R)) ∧
       (∀ d R b, records d R b →
          ∀ (C : ((X → X → Prop) → Prop) → Prop) S T,
            (∀ F, C F → binary d R F) → covers d R b C S T →
            ∀ Y Z V, S Y → S Z → mix C Y Z V →
              ∃ U W A, T U ∧ T W ∧ recorded d R b U ∧ recorded d R b W ∧ recorded d R b A ∧
                combines d R U W A ∧
                covers d R b C (enlarge C S V) (put d R T A)) ∧
       (∀ d R b, resolves d R → ∀ (C : ((X → X → Prop) → Prop) → Prop) S T,
          (∀ F, C F → binary d R F) → clear d R C → covers d R b C S T →
          ∀ M B, S M → probe C M B → ∃ V E, T V ∧ recorded d R b V ∧
            reads d R V E ∧ ∀ F, C F → (B F ↔ E F)) ∧
       (∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R, ready d R b c lift) ∧
       (∀ d R b c lift k h L W, transit d R b c lift k h L W → bounded d R k h L W) ∧
       (∀ d R b C S T, region d R b C S T → ∀ M (B : (((X → X → Prop) → Prop) → Prop)) E, recorded d R b M → reads d R M E →
          (∀ F, C F → (B F ↔ E F)) →
          region d R b (fun F => C F ∧ B F) S T ∧ region d R b (fun F => C F ∧ ¬ B F) S T) ∧
       (∀ d R b c lift i j a x (C : (((X → X → Prop) → Prop) → Prop)) (T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M (B : (((X → X → Prop) → Prop) → Prop)) E Y Z W,
          rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o a → IntrinsicSum Q a e x →
          (∀ F, C F → binary d R F) → T M → clean d R b c lift M →
          reads d R (transmitted lift M) E → (∀ F, C F → (B F ↔ E F)) →
          extendsOn d R b c lift i a (fun F => C F ∧ B F) T Y →
          extendsOn d R b c lift i a (fun F => C F ∧ ¬ B F) T Z → routes C B Y Z W →
          extendsOn d R b c lift j x C T W) ∧
       (∀ d R b c lift, ready d R b c lift → records d R b → resolves d R →
          ∀ k h C S W, adaptive k h C S W → ∀ T, region d R b C S T →
            extendsOn d R b c lift k h C T W) ∧
       (∀ lift, orients lift → ∀ t n d b c, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rpow_at Q e o t d b → IntrinsicSum Q b b c → ∀ R, SameViews Q R →
          ∀ k h W, (adaptive k h (binary d R) (initial d R) W ↔
            transit d R b c lift k h (initial d R) W) ∧
            (transit d R b c lift k h (initial d R) W ↔ bounded d R k h (initial d R) W)) ∧
       (∃ lift t name, orients lift ∧ IntrinsicSum Q e e t ∧ tags name ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d p m j b c,
            rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧ level d Q Q ∧
            rpow_at Q e o t d b ∧ IntrinsicSum Q b b c ∧
            ∀ R, SameViews Q R →
              (∀ k h W, (adaptive k h (binary d R) (initial d R) W ↔
                transit d R b c lift k h (initial d R) W) ∧
                (transit d R b c lift k h (initial d R) W ↔ bounded d R k h (initial d R) W)) ∧
              (∀ k W, ((∃ h, adaptive k h (binary d R) (initial d R) W) ↔ direct d R k W) ∧
                (direct d R k W ↔ returnsViaPair d R k W)) ∧
              (∀ U, level m R U →
                (∃ W, transit d R b c lift e e (initial d R) W ∧
                  answers d R W (fun F => avoids (forbid d R F) U)) ∧
                ∀ k h W, adaptive k h (binary d R) (initial d R) W →
                  reads d R W (fun F => avoids (forbid d R F) U) →
                  ¬ ro_less Q e o k e ∧ ¬ ro_less Q e o h e) ∧
              (∀ k h W, adaptive k h (binary d R) (initial d R) W →
                (separates d R W → ¬ ro_less Q e o k d) ∧
                (produces d m R W → ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n ∧
                  (separates d R W → ro_less Q e o n h)) ∧
                (checksAll d m R W → ¬ ro_less Q e o h d)) ∧
              ((∃ W, transit d R b c lift d e (initial d R) W ∧ answers d R W (accepts d m R)) ∧
              ∀ k h W, adaptive k h (binary d R) (initial d R) W → reads d R W (accepts d m R) →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h e) ∧
              ((∃ W, transit d R b c lift d d (initial d R) W ∧ checksAll d m R W ∧ produces d m R W) ∧
              ∀ k h W, adaptive k h (binary d R) (initial d R) W → checksAll d m R W →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
              ∃ M Y H, walk t n d R M Y H ∧
                transit d R b c lift p n (initial d R) Y ∧ produces d m R Y ∧ ¬ separates d R Y ∧
                transit d R b c lift d j (initial d R) (report name Y) ∧
                produces d m R (report name Y) ∧ detects d R (report name Y) ∧
                separates d R (report name Y) ∧
                ∀ F, binary d R F → level m R (report name Y F) ∧
                  equal (cross (paired (report name Y F))) (Y F) ∧
                  (avoids (forbid d R F) (report name Y F) ↔ accepts d m R F)) ∧
       (∀ k h C L W, flexible k h C L W → ∀ F G, C F → C G →
          (∀ M, L M → equal (M F) (M G)) → equal (W F) (W G)) ∧
       (∀ d R W, offers d R W ↔ initial d R W) ∧
       (∀ d R C S g, localOn d R C S g → ∀ V, fresh C S V →
          localOn d R C (enlarge C S V) g) ∧
       (∀ d R k h C L W, flexible k h C L W →
          (∀ F, binary d R F → C F ∨ ¬ C F) →
          ∃ V, asks d R h V ∧ ∀ F, binary d R F → C F → equal (V F) (W F)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → ∀ R, SameViews Q R →
            ∀ h (W : ((X → X → Prop) → Prop) → X → X → Prop),
              (∃ V, asks d R h V ∧ ∀ F, binary d R F → equal (V F) (W F)) →
              (produces d m R W → ¬ ro_less Q e o h n ∧
                (separates d R W → ro_less Q e o n h)) ∧
              (checksAll d m R W → ¬ ro_less Q e o h d)) ∧
       (∀ d R k h C L W, flexible k h C L W → reduces d R k C L W) ∧
       (∀ k h C S W, adaptive k h C S W → ∀ T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), (∀ M, S M → T M) → flexible k h C T W) ∧
       (∀ d R A, level d R A → ∀ k W,
          ((∃ h, flexible k h (binary d R) (offers d R) W) ↔ direct d R k W) ∧
          (direct d R k W ↔ returnsViaPair d R k W) ∧
          ((∃ h, flexible k h (binary d R) (offers d R) W) ↔
            ∃ h, bounded d R k h (initial d R) W)) ∧
       (∀ k h C S W, flexible k h C S W → ro_less Q e o h e → ∀ T, adaptive o h C T W) ∧
       (∃ lift t name, orients lift ∧ IntrinsicSum Q e e t ∧ tags name ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d p m j b c,
            rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧ level d Q Q ∧
            rpow_at Q e o t d b ∧ IntrinsicSum Q b b c ∧
            ∀ R, SameViews Q R →
              (∀ k h W, transit d R b c lift k h (initial d R) W →
                flexible k h (binary d R) (offers d R) W) ∧
              (∀ k W, ((∃ h, flexible k h (binary d R) (offers d R) W) ↔ direct d R k W) ∧
                (direct d R k W ↔ returnsViaPair d R k W)) ∧
              (∀ U, level m R U →
                (∃ W, transit d R b c lift e e (initial d R) W ∧
                  answers d R W (fun F => avoids (forbid d R F) U)) ∧
                ∀ k h W, flexible k h (binary d R) (offers d R) W →
                  reads d R W (fun F => avoids (forbid d R F) U) →
                  ¬ ro_less Q e o k e ∧ ¬ ro_less Q e o h e) ∧
              (∀ k h W, flexible k h (binary d R) (offers d R) W →
                (separates d R W → ¬ ro_less Q e o k d) ∧
                (produces d m R W → ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n ∧
                  (separates d R W → ro_less Q e o n h)) ∧
                (checksAll d m R W → ¬ ro_less Q e o h d)) ∧
              ((∃ W, transit d R b c lift d e (initial d R) W ∧ answers d R W (accepts d m R)) ∧
              ∀ k h W, flexible k h (binary d R) (offers d R) W → reads d R W (accepts d m R) →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h e) ∧
              ((∃ W, transit d R b c lift d d (initial d R) W ∧ checksAll d m R W ∧ produces d m R W) ∧
              ∀ k h W, flexible k h (binary d R) (offers d R) W → checksAll d m R W →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
              ∃ M Y H, walk t n d R M Y H ∧
                transit d R b c lift p n (initial d R) Y ∧ produces d m R Y ∧ ¬ separates d R Y ∧
                transit d R b c lift d j (initial d R) (report name Y) ∧
                produces d m R (report name Y) ∧ detects d R (report name Y) ∧
                separates d R (report name Y) ∧
                ∀ F, binary d R F → level m R (report name Y F) ∧
                  equal (cross (paired (report name Y F))) (Y F) ∧
                  (avoids (forbid d R F) (report name Y F) ↔ accepts d m R F))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → level b Q (W F)
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
         L W ∨ derives d R V W
       let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
       let runs := fun d R k h L W =>
         ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a S T, SameRow Q i o → SameRow Q a o → P i a S (fun _ => T)) →
           (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
           (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → reads d R M B → P i a S Y → P i a S Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j b S V) → P k h L W
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
         (∀ A, SameViews Q A → root A (lift A)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → equal (Y F) (W F)
       let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
       let recordsAt := fun d R b W => ∃ Y, fits d R b Y ∧ derives d R Y W
       let crossesAt := fun d R b W => ∃ Z, fits d R b Z ∧ derives d R (across Z) W
       let expresses := fun d R b W => ∃ Y, fits d R b Y ∧ visible d R Y ∧ derives d R Y W
       let selectsAt := fun (S : ((X → X → Prop) → Prop)) (B : (X → X → Prop) → (X → X → Prop) → Prop)
           (get : ((X → X → Prop) → X → X → Prop)) =>
         (∀ A, S A → ∃ T, B A T ∧ equal (get A) T) ∧
         ∀ A U, S A → S U → equal A U → equal (get A) (get U)
       let lastBit := fun (lift : ((X → X → Prop) → X → X → Prop)) (U : X → X → Prop) =>
         equal U (lift (ReadThrough Q U U))
       let joins := fun d R k L W =>
         ∀ P : X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V, SameRow Q i o → S V → P i S V) →
           (∀ i j (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i (put d R S V) U → P j S U) →
           P k L W
       let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
       let covered := fun d R h W =>
         ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧ supports d R H W ∧
           ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H
       let formed := fun d R p b W => ∃ Y, joins d R p (initial d R) Y ∧ fits d R b Y ∧ derives d R Y W
       let passed := fun d R p c W => ∃ Z, joins d R p (initial d R) Z ∧ fits d R c Z ∧
         derives d R (across Z) W
       let executed := fun d R p h W => ∃ k V, IntrinsicSum Q h p k ∧
         runs d R k h (initial d R) V ∧ agrees d R V W
       let resolvesOn := fun d R (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → D F G → equal (W F) (W G)
       let readings := fun d R M h D =>
         ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
           (∀ i j C B, rc_count Q e o i → IntrinsicSum Q i e j → reads d R M B →
             P i C → P j (fun F G => C F G ∧ (B F ↔ B G))) → P h D
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
       let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
       let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, C F → B F ∨ ¬ B F) ∧
         ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
       let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
       let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∀ F, C F → named (W F)) ∧
         ∀ F, C F → ∀ i j, ∃ M, S M ∧
           ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
       let flexible := fun k h C L W =>
         ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
           (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
           (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
           (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → probe D M B →
             P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
             routes D B Y Z V → P j b D S V) → P k h C L W
       let attainable := fun d R h W => ∃ k V, flexible k h (binary d R) (offers d R) V ∧
         agrees d R V W
       let asks := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, SameRow Q j o → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let staged := fun d R p h W => ∃ M D, joins d R p (initial d R) M ∧
         readings d R M h D ∧ resolvesOn d R D W
       let readsOut := fun d R M h W =>
         ∃ V, agrees d R V W ∧ asks d R h V ∧
           ∀ S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), S M → runs d R h h S V
       let answered := fun d R h W => ∃ V, asks d R h V ∧ agrees d R V W
       let square := fun U => ReadThrough Q U U
       let digits := fun lift h D =>
         ∀ P : X → ((X → X → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
           (∀ i j C, rc_count Q e o i → IntrinsicSum Q i e j → P i C →
             P j (fun U V => C (square U) (square V) ∧ (lastBit lift U ↔ lastBit lift V))) → P h D
       let separatesOn := fun b (D : ((X → X → Prop) → (X → X → Prop) → Prop)) =>
         ∀ U V, level b Q U → level b Q V → (D U V ↔ equal U V)
       let congruent := fun d R (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, binary d R F → D F F) ∧
         ∀ F G, binary d R F → binary d R G → D F G →
           ∀ H, binary d R H → (D F H ↔ D G H)
       let fromList := fun d R h W => ∃ M D, readings d R M h D ∧ resolvesOn d R D W
       let secured := fun d R c W => ∃ Z, fits d R c Z ∧ visible d R Z ∧ derives d R (across Z) W
       let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
       let sends := fun d R (S : ((X → X → Prop) → Prop)) W =>
         ∃ Y : (((X → X → Prop) → Prop) → X → X → Prop), (∀ F, binary d R F → represented S (Y F)) ∧
           derives d R Y W
       let fitsSize := fun d R k W => ∃ S, indexed k S ∧ sends d R S W
       let carried := fun d R S (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → represented S (Y F)
       let inherited := fun d R (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
         ∀ W Y, P W → derives d R Y W → P Y
       let minimum := fun d R a (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
         (∃ W, fitsSize d R a W ∧ P W) ∧
           ∀ k W, rc_count Q e o k → fitsSize d R k W → P W → ¬ ro_less Q e o k a
       let possibleOn := fun d R S (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
         ∃ Y, carried d R S Y ∧ P Y
       let decodes := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) (get : ((X → X → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → ∀ T, equal (Y F) T → equal (W F) (get T)
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let off := fun _ : X → X → Prop => ¬ Q e e
       let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let checksAll := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T → ∀ U, level m R U →
             (check T U ↔ avoids (forbid d R F) U)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let accepts := fun d m R F => finds m R (avoids (forbid d R F))
       (∀ d, rc_count Q e o d → ∀ S, indexed d S →
          (∀ A U, S A → S U → equal A U ∨ ¬ equal A U) →
          ∀ B : (X → X → Prop) → (X → X → Prop) → Prop,
            (∀ A, S A → ∃ T, B A T) →
            (∀ A U T, S A → S U → equal A U → B A T → B U T) →
            ∃ get, selectsAt S B get) ∧
       (∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ U, level c Q U → (lastBit lift U ∨ ¬ lastBit lift U) ∧
            (¬ lastBit lift U → equal U (cross (lift (ReadThrough Q U U)))) ∧
            ∀ V, level c Q V → equal U V → (lastBit lift U ↔ lastBit lift V)) ∧
       (∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∀ d R W, (∃ V, asks d R h V ∧ agrees d R V W) → recordsAt d R b W) ∧
       (∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R W, recordsAt d R b W ↔ crossesAt d R c W) ∧
       (∀ t d b, IntrinsicSum Q e e t → rpow_at Q e o t d b →
          ∀ R M, archive d R b M → ∀ a W,
            (visible d R W ∧ recordsAt d R a W ↔ expresses d R a W)) ∧
       (∀ d R M h D, readings d R M h D → congruent d R D) ∧
       (∀ d R M h D, readings d R M h D → ∀ W, resolvesOn d R D W → readsOut d R M h W) ∧
       (∀ lift, orients lift → ∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∃ D, digits lift h D ∧ separatesOn b D ∧
            ∀ d R M Y, fits d R b Y → derives d R M Y →
              readings d R M h (fun F G => D (Y F) (Y G))) ∧
       (∀ lift, orients lift → ∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∀ d R Y W, fits d R b Y → derives d R Y W →
            ∃ D, digits lift h D ∧ separatesOn b D ∧
              ∀ M, derives d R M Y →
                readings d R M h (fun F G => D (Y F) (Y G)) ∧ readsOut d R M h W) ∧
       (∀ t h b c, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          IntrinsicSum Q b b c → ∀ d R W,
            (answered d R h W ↔ recordsAt d R b W) ∧
            (recordsAt d R b W ↔ crossesAt d R c W) ∧
            (fromList d R h W ↔ answered d R h W)) ∧
       (∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R W, (expresses d R b W ↔ secured d R c W) ∧
            (expresses d R b W → ∃ Y Z, fits d R b Y ∧ visible d R Y ∧
              fits d R c Z ∧ visible d R Z ∧ derives d R (across Z) W ∧
              ∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧ equal (cross (across Z F)) (Y F))) ∧
       (∀ d R p h W, staged d R p h W →
          (joins d R p (initial d R) W ∧ answered d R h W) ∧
          (rc_count Q e o h → executed d R p h W)) ∧
       (∀ d R a b W, covered d R a W → expresses d R b W →
          ∃ Y, covered d R a Y ∧ fits d R b Y ∧ derives d R Y W) ∧
       (∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R p W, formed d R p b W ↔ passed d R p c W) ∧
       (∀ d R h W, attainable d R h W → visible d R W ∧ answered d R h W) ∧
       (∀ lift, orients lift → ∀ t d z, IntrinsicSum Q e e t → rpow_at Q e o t d z →
          ∀ R A, level d R A → ∀ M, archive d R z M →
            ∀ h b c, rpow_at Q e o t h b → IntrinsicSum Q b b c →
              ∀ p, rc_count Q e o p → ∀ W,
                (staged d R p h W ↔ joins d R p (initial d R) W ∧ answered d R h W) ∧
                (staged d R p h W ↔ formed d R p b W) ∧
                (formed d R p b W ↔ passed d R p c W)) ∧
       (∀ d R p h W, executed d R p h W → attainable d R h W) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → ∀ R, SameViews Q R →
            ∀ W, visible d R W ↔ joins d R p (initial d R) W) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ h b c, rpow_at Q e o t h b → IntrinsicSum Q b b c →
            ∀ W, (attainable d R h W ↔ visible d R W ∧ answered d R h W) ∧
              (attainable d R h W ↔ expresses d R b W) ∧
              (expresses d R b W ↔ secured d R c W) ∧
              (attainable d R h W ↔ staged d R p h W) ∧
              (staged d R p h W ↔ executed d R p h W) ∧
              (∀ i, rc_count Q e o i →
                (staged d R i h W ↔ joins d R i (initial d R) W ∧ answered d R h W) ∧
                (staged d R i h W ↔ formed d R i b W) ∧
                (formed d R i b W ↔ passed d R i c W))) ∧
       (∀ k S, indexed k S → indexed k (represented S)) ∧
       (∀ k b, rc_count Q e o k → rc_count Q e o b → ¬ ro_less Q e o b k →
          ∀ S T, indexed k S → indexed b T →
            ∃ get : (X → X → Prop) → X → X → Prop,
              (∀ A, represented S A → represented T (get A)) ∧
              ∀ A B, represented S A → represented S B →
                (equal (get A) (get B) ↔ equal A B)) ∧
       (∀ t n d m j b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → IntrinsicSum Q d e j → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∀ k W, rc_count Q e o k → fitsSize d R k W →
            (produces d m R W → ¬ ro_less Q e o k d ∧
              (separates d R W → ¬ ro_less Q e o k j)) ∧
            (checksAll d m R W → ¬ ro_less Q e o k b)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R (B : ((X → X → Prop) → Prop) → Prop),
          (∀ F, binary d R F → B F ∨ ¬ B F) →
          (∃ F, binary d R F ∧ B F) → (∃ F, binary d R F ∧ ¬ B F) →
          (∃ W, fitsSize d R t W ∧ reads d R W B) ∧
          ∀ k W, rc_count Q e o k → fitsSize d R k W → reads d R W B → ¬ ro_less Q e o k t) ∧
       (∀ d R Y W, derives d R Y W ↔ ∃ get, decodes d R Y W get) ∧
       (∀ d R a b, rc_count Q e o a → rc_count Q e o b → ¬ ro_less Q e o b a →
          ∀ W, fitsSize d R a W → ∀ S, indexed b S → sends d R S W) ∧
       (∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b → ∀ d R W,
          (recordsAt d R b W ↔ fitsSize d R b W) ∧
          (fitsSize d R b W ↔ ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ fitsSize d R k W)) ∧
       (∀ d R a, rc_count Q e o a → ∀ P, inherited d R P → minimum d R a P →
          ∀ k S, rc_count Q e o k → indexed k S →
            (possibleOn d R S P ↔ ¬ ro_less Q e o k a)) ∧
       (∀ d m R,
          (∀ B, inherited d R (fun W => reads d R W B)) ∧
          inherited d R (produces d m R) ∧
          inherited d R (fun W => produces d m R W ∧ separates d R W) ∧
          inherited d R (checksAll d m R)) ∧
       (∀ t n d m j b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → IntrinsicSum Q d e j → rpow_at Q e o t d b →
          ∀ R, SameViews Q R →
            (∃ W, fitsSize d R d W ∧ produces d m R W) ∧
            (∃ W, fitsSize d R j W ∧ produces d m R W ∧ separates d R W) ∧
            (∃ W, fitsSize d R b W ∧ checksAll d m R W)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            minimum d R t (fun W => reads d R W (accepts d m R)) ∧
            ∀ U, level m R U →
              minimum d R t (fun W => reads d R W (fun F => avoids (forbid d R F) U))) ∧
       (∀ t n d m j b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → IntrinsicSum Q d e j → rpow_at Q e o t d b →
          ∀ R, SameViews Q R →
            ∀ k S, rc_count Q e o k → indexed k S →
              (possibleOn d R S (fun W => reads d R W (accepts d m R)) ↔ ¬ ro_less Q e o k t) ∧
              (∀ U, level m R U →
                (possibleOn d R S (fun W => reads d R W (fun F => avoids (forbid d R F) U)) ↔
                  ¬ ro_less Q e o k t)) ∧
              (possibleOn d R S (produces d m R) ↔ ¬ ro_less Q e o k d) ∧
              (possibleOn d R S (fun W => produces d m R W ∧ separates d R W) ↔
                ¬ ro_less Q e o k j) ∧
              (possibleOn d R S (checksAll d m R) ↔ ¬ ro_less Q e o k b)) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ h b c, rpow_at Q e o t h b → IntrinsicSum Q b b c →
            ∀ W, ∀ k S, rc_count Q e o k → indexed k S → ¬ ro_less Q e o k b →
              (attainable d R h W ↔
                ∃ Y Z V get, fits d R b Y ∧ visible d R Y ∧ fits d R c Z ∧ visible d R Z ∧
                  carried d R S V ∧ executed d R p h V ∧ decodes d R V W get ∧
                  (∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧
                    equal (cross (across Z F)) (Y F)) ∧
                  ∀ F G, binary d R F → binary d R G →
                    (equal (V F) (V G) ↔ equal (cross (across Z F)) (cross (across Z G))))) ∧
       (∀ t, IntrinsicSum Q e e t →
          ∀ h, rc_count Q e o h → ∃ b n d m,
            rpow_at Q e o t h b ∧ IntrinsicSum Q h e n ∧ rpow_at Q e o t n d ∧
            IntrinsicSum Q d d m ∧ ro_less Q e o b d ∧
            ∀ R, SameViews Q R →
              (∃ U, level m R U) ∧
              possibleOn d R (level t Q) (fun W => reads d R W (accepts d m R)) ∧
              (∀ U, level m R U →
                possibleOn d R (level t Q) (fun W => reads d R W (fun F => avoids (forbid d R F) U))) ∧
              ¬ possibleOn d R (level b Q) (produces d m R) ∧
              (¬ ∃ W, answered d R h W ∧ produces d m R W) ∧
              ∃ W, attainable d R n W ∧ produces d m R W) ∧
       (∃ lift t, orients lift ∧ IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          (∀ h, rc_count Q e o h → ∃ b n d m,
            rpow_at Q e o t h b ∧ IntrinsicSum Q h e n ∧ rpow_at Q e o t n d ∧
            IntrinsicSum Q d d m ∧ ro_less Q e o b d ∧
            ∀ R, SameViews Q R →
              (∃ U, level m R U) ∧
              possibleOn d R (level t Q) (fun W => reads d R W (accepts d m R)) ∧
              (∀ U, level m R U →
                possibleOn d R (level t Q) (fun W => reads d R W (fun F => avoids (forbid d R F) U))) ∧
              ¬ possibleOn d R (level b Q) (produces d m R) ∧
              (¬ ∃ W, answered d R h W ∧ produces d m R W) ∧
              ∃ W, attainable d R n W ∧ produces d m R W) ∧
          (∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
            level b Q Q ∧ indexed b (level b Q) ∧
            (∃ D, digits lift h D ∧ separatesOn b D ∧
                ∀ d R M Y, fits d R b Y → derives d R M Y →
                  readings d R M h (fun F G => D (Y F) (Y G))) ∧
            ∀ d R W, (answered d R h W ↔ fitsSize d R b W) ∧
              (answered d R h W ↔ crossesAt d R c W) ∧
              (fromList d R h W ↔ answered d R h W)) ∧
          ∀ n, rc_count Q e o n → ∃ d p m j z, rpow_at Q e o t n d ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
            IntrinsicSum Q d e j ∧ rpow_at Q e o t d z ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (∃ U, level m R U) ∧
              (∀ k S, rc_count Q e o k → indexed k S →
                  (possibleOn d R S (fun W => reads d R W (accepts d m R)) ↔ ¬ ro_less Q e o k t) ∧
                  (∀ U, level m R U →
                    (possibleOn d R S (fun W => reads d R W (fun F => avoids (forbid d R F) U)) ↔
                      ¬ ro_less Q e o k t)) ∧
                  (possibleOn d R S (produces d m R) ↔ ¬ ro_less Q e o k d) ∧
                  (possibleOn d R S (fun W => produces d m R W ∧ separates d R W) ↔
                    ¬ ro_less Q e o k j) ∧
                  (possibleOn d R S (checksAll d m R) ↔ ¬ ro_less Q e o k z)) ∧
              ∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
                (∀ W, (attainable d R h W ↔ visible d R W ∧ answered d R h W) ∧
                    (attainable d R h W ↔ expresses d R b W) ∧
                    (expresses d R b W ↔ secured d R c W) ∧
                    (attainable d R h W ↔ staged d R p h W) ∧
                    (staged d R p h W ↔ executed d R p h W) ∧
                    (∀ i, rc_count Q e o i →
                      (staged d R i h W ↔ joins d R i (initial d R) W ∧ answered d R h W) ∧
                      (staged d R i h W ↔ formed d R i b W) ∧
                      (formed d R i b W ↔ passed d R i c W))) ∧
                ∀ W, ∀ k S, rc_count Q e o k → indexed k S → ¬ ro_less Q e o k b →
                  (attainable d R h W ↔
                    ∃ Y Z V get, fits d R b Y ∧ visible d R Y ∧ fits d R c Z ∧ visible d R Z ∧
                      carried d R S V ∧ executed d R p h V ∧ decodes d R V W get ∧
                      (∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧
                        equal (cross (across Z F)) (Y F)) ∧
                      ∀ F G, binary d R F → binary d R G →
                        (equal (V F) (V G) ↔ equal (cross (across Z F)) (cross (across Z G)))))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
       let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
       let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, C F → B F ∨ ¬ B F) ∧
         ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
       let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
       let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∀ F, C F → named (W F)) ∧
         ∀ F, C F → ∀ i j, ∃ M, S M ∧
           ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
       let flexible := fun k h C L W =>
         ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
           (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
           (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
           (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → probe D M B →
             P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
             routes D B Y Z V → P j b D S V) → P k h C L W
       let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
       let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → level b Q (W F)
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
         (∀ A, SameViews Q A → root A (lift A)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
         (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
         ∀ A, level m S A → H A ∨ ¬ H A
       let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
       let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
       let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
       let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
         ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
       let shared := fun d R m S V Y =>
         ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
       let solvesAt := fun d R m S k h V =>
         ∃ W, pathAt d R k h W ∧ serves d R m S V W
       let hasCommon := fun d R m S k h V =>
         ∃ Y, pathAt d R k h Y ∧ shared d R m S V Y
       let hasRecord := fun d R m S k h b V =>
         ∃ Y, pathAt d R k h Y ∧ fits d R b Y ∧ shared d R m S V Y
       let hasReturn := fun d R m S k h c V =>
         ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ shared d R m S V (across Z)
       let retains := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
       let completeAt := fun d R k h =>
         ∃ Y, pathAt d R k h Y ∧ retains d R Y
       let coherent := fun get : (X → X → Prop) → X → X → Prop =>
         ∀ A B, equal A B → equal (get A) (get B)
       let recoversHit := fun d R m S V (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∃ get, coherent get ∧ serves d R m S V (fun F => get (Y F))
       let verifies := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
           ∀ F, binary d R F → ∀ T, equal (Y F) T → binary m S (check T) ∧
             ∀ A B, level m S A → equal A B → (check T A ↔ V F B)
       let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
       let checksAt := fun d R m S k h V =>
         ∃ Y, pathAt d R k h Y ∧ verifies d R m S V Y
       let checksGiven := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ A, level m S A → ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => V F A)
       let testRecord := fun d R m S k h c V =>
         ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ verifies d R m S V (across Z)
       let respectsPair := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (cross (Y F)) (Y G) →
           sameOn m S (V F) (V G)
       let overlap := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (cross (Y F)) (Y G) →
           finds m S (V F) → finds m S (V G) → ∃ A, level m S A ∧ V F A ∧ V G A
       let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
       let carried := fun d R S (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → represented S (Y F)
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let exclusions := fun d R F => avoids (forbid d R F)
       let prices := fun n d p m R =>
         checksGiven d R m R e e (exclusions d R) ∧
         solvesAt d R m R p n (exclusions d R) ∧
         (∀ k h, solvesAt d R m R k h (exclusions d R) →
           ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n) ∧
         completeAt d R d d ∧
         ∀ k h, completeAt d R k h → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
       let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
       let withUnit := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal Q A ∨ equal (Y F) A
       let excluding := fun A U => ¬ equal A U
       let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → equal (Y F) (W F)
       let delivers := fun d R k h W => ∃ Y, pathAt d R k h Y ∧ agrees d R Y W
       let before := fun d R k h b W =>
         ∃ Y, pathAt d R k h Y ∧ fits d R b Y ∧ derives d R Y W
       let through := fun d R k h c W =>
         ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ derives d R (across Z) W
       let regular := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → binary m S (V F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
       let tested := fun d R (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) ∨ ¬ equal (Y F) (Y G)
       let preserves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → sameOn m S (V F) (V G)
       let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, binary d R F → C F ∨ ¬ C F) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
       let resolves := fun d R => ∀ C, clear d R C →
         (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
       let definiteHit := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ F, binary d R F → finds m S (V F) ∨ ¬ finds m S (V F)
       let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ R F, SameViews Q R → binary d R F →
           level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
           ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
       let decodes := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) (get : ((X → X → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → ∀ T, equal (Y F) T → equal (W F) (get T)
       let restrictTo := fun m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (F : ((X → X → Prop) → Prop)) A =>
         level m S A ∧ V F A
       let oppositeTest := fun d R (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           equal (cross (Y F)) (Y G) ∨ ¬ equal (cross (Y F)) (Y G)
       let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
         (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
           (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
       let records := fun (C : (((X → X → Prop) → Prop) → Prop)) b (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∀ F, C F → level b Q (Y F)) ∧
         ∀ F G, C F → C G → equal (Y F) (Y G) → equal (W F) (W G)
       let trail := fun k h C L W b =>
         ∃ Y, flexible k h C L Y ∧ records C b Y W
       (∀ k (T : (X → X → Prop) → Prop), indexed k T →
          ∀ A B, represented T A → represented T B → equal A B ∨ ¬ equal A B) ∧
       (∀ d R m S (V : ((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))
            (Y : ((X → X → Prop) → Prop) → X → X → Prop),
          (∃ A, level m S A) →
          (∀ F, binary d R F → SameViews Q (Y F)) →
          (∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → sameOn m S (V F) (V G)) →
          (∀ F, binary d R F → finds m S (V F) ∨ ¬ finds m S (V F)) →
          (∀ F, binary d R F →
            (∃ G, binary d R G ∧ equal (cross (Y F)) (Y G) ∧ finds m S (V G)) ∨
            ¬ (∃ G, binary d R G ∧ equal (cross (Y F)) (Y G) ∧ finds m S (V G))) →
          ((∀ F, binary d R F → ∃ A, level m S A ∧
              ∀ G, binary d R G → equal (across Y F) (across Y G) → finds m S (V G) → V G A) ↔
            ∀ F G, binary d R F → binary d R G → equal (cross (Y F)) (Y G) →
              finds m S (V F) → finds m S (V G) → ∃ A, level m S A ∧ V F A ∧ V G A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ro_less Q e o t d →
          ∀ R, SameViews Q R →
            (∃ A, level d R A) ∧
            (∀ A, level d R A → binary d R (excluding A) ∧ finds d R (excluding A)) ∧
            (∀ A B, level d R A → level d R B →
              (sameOn d R (excluding A) (excluding B) ↔ equal A B)) ∧
            (∀ A B, level d R A → level d R B →
              ∃ U, level d R U ∧ excluding A U ∧ excluding B U) ∧
            (∀ A U, level d R A → level d R U →
              ((∀ B, level d R B → ¬ equal A B → excluding B U) ↔ equal A U)) ∧
            ¬ (∃ U, level d R U ∧ ∀ A, level d R A → excluding A U)) ∧
       (∀ d R m S V, regular d R m S V → ∀ pick, rule m pick → SameViews Q S →
          (∃ A, level m S A) ∧ definiteHit d R m S V ∧ clear d R (fun F => finds m S (V F))) ∧
       (∀ d R, resolves d R → ∀ m S V, regular d R m S V →
          clear d R (fun F => finds m S (V F)) →
          ∀ Y, visible d R Y → tested d R Y →
          ∀ F, binary d R F → binary m S (common d R m S V Y F)) ∧
       (∀ d R Y W, derives d R Y W ↔ ∃ get, coherent get ∧ decodes d R Y W get) ∧
       (∀ d R m S V, regular d R m S V → ∀ Y,
          (recoversHit d R m S V Y ↔ ∃ W, derives d R Y W ∧ serves d R m S V W) ∧
          (recoversHit d R m S V Y → shared d R m S V Y)) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, regular d R m S V → ∀ Y, visible d R Y → tested d R Y →
            (recoversHit d R m S V Y ↔ shared d R m S V Y)) ∧
       (∀ k h C L Y, flexible k h C L Y → ∀ get, coherent get →
          flexible k h C L (fun F => get (Y F))) ∧
       (∀ d R m S V Y, visible d R Y →
          (verifies d R m S V Y ↔ legal d R m S V ∧ preserves d R m S V Y)) ∧
       (∀ d R m S V, (legal d R m S V ↔ regular d R m S (restrictTo m S V)) ∧
          (∀ F, finds m S (V F) ↔ finds m S (restrictTo m S V F)) ∧
          (∀ Y, preserves d R m S V Y ↔ preserves d R m S (restrictTo m S V) Y) ∧
          (∀ Y, shared d R m S V Y ↔ shared d R m S (restrictTo m S V) Y) ∧
          (∀ W, serves d R m S V W ↔ serves d R m S (restrictTo m S V) W) ∧
          (∀ Y, recoversHit d R m S V Y ↔ recoversHit d R m S (restrictTo m S V) Y)) ∧
       (∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R T Y, visible d R Y → (∀ F, binary d R F → level c T (Y F)) →
            (∀ F, binary d R F → SameViews Q (Y F)) ∧
            tested d R Y ∧ oppositeTest d R Y ∧ visible d R (across Y) ∧ tested d R (across Y)) ∧
       (∀ d R, resolves d R → ∀ m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))),
          clear d R (fun F => finds m S (V F)) →
          ∀ Y, visible d R Y → oppositeTest d R Y →
          ∀ F, binary d R F →
            (∃ G, binary d R G ∧ equal (cross (Y F)) (Y G) ∧ finds m S (V G)) ∨
            ¬ (∃ G, binary d R G ∧ equal (cross (Y F)) (Y G) ∧ finds m S (V G))) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ T V Y, visible d R Y → (∀ F, binary d R F → level c T (Y F)) →
          verifies d R m S V Y →
            (verifies d R m S V (across Y) ↔ respectsPair d R m S V Y) ∧
            (recoversHit d R m S V (across Y) ↔ overlap d R m S V Y)) ∧
       (∀ f : (X → X → Prop) → X → X → Prop,
          (∀ A B, SameViews Q A → SameViews Q B → equal A B → equal (f A) (f B)) →
          ∃ get, coherent get ∧ ∀ A, SameViews Q A → equal (get A) (f A)) ∧
       (∀ name, tags name → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ i j a h, rc_count Q e o i → IntrinsicSum Q i e j →
            rc_count Q e o a → IntrinsicSum Q a e h →
          ∀ C (L : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V, L M → probe C M B →
            trail i a (fun F => C F ∧ B F) L Y b →
            trail i a (fun F => C F ∧ ¬ B F) L Z b →
            routes C B Y Z V → trail j h C L V c) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ k h C L W, flexible k h C L W →
          ∀ b, rpow_at Q e o t h b → trail k h C L W b) ∧
       (∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R k h Y, pathAt d R k h Y → fits d R b Y →
            ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ pathAt d R k h (across Z) ∧
              (∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧
                equal (cross (across Z F)) (Y F)) ∧
              ∀ F G, binary d R F → binary d R G →
                (equal (across Z F) (across Z G) ↔ equal (Y F) (Y G))) ∧
       (∀ lift, orients lift → ∀ t h b c, IntrinsicSum Q e e t →
          rpow_at Q e o t h b → IntrinsicSum Q b b c →
          ∀ d R k W,
            (delivers d R k h W ↔ before d R k h b W) ∧
            (before d R k h b W ↔ through d R k h c W) ∧
            (delivers d R k h W ↔ ∃ Y, pathAt d R k h Y ∧ derives d R Y W)) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V Y, visible d R Y → verifies d R m S V Y →
            recoversHit d R m S V Y) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → ∀ Y, visible d R Y →
            (tested d R Y → (recoversHit d R m S V Y ↔ shared d R m S V Y)) ∧
            (∀ k T, indexed k T → carried d R T Y →
              (recoversHit d R m S V Y ↔ shared d R m S V Y))) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ k h V Y, pathAt d R k h Y → verifies d R m S V Y →
            ∃ get, coherent get ∧ pathAt d R k h (fun F => get (Y F)) ∧
              serves d R m S V (fun F => get (Y F))) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ lift, orients lift → ∀ t h b c, IntrinsicSum Q e e t →
            rpow_at Q e o t h b → IntrinsicSum Q b b c → ∀ k V, legal d R m S V →
            (solvesAt d R m S k h V ↔ hasCommon d R m S k h V) ∧
            (hasCommon d R m S k h V ↔ hasRecord d R m S k h b V) ∧
            (hasRecord d R m S k h b V ↔ hasReturn d R m S k h c V)) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ lift, orients lift → ∀ t h b c, IntrinsicSum Q e e t →
            rpow_at Q e o t h b → IntrinsicSum Q b b c → ∀ k V,
            (checksAt d R m S k h V ↔ testRecord d R m S k h c V) ∧
            (checksAt d R m S k h V → solvesAt d R m S k h V ∧ checksGiven d R m S k h V)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d p m, rpow_at Q e o t n d ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
            ∀ R, SameViews Q R → prices n d p m R) ∧
       (∀ d R, completeAt d R d d → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V,
            (legal d R m S V ↔ ∃ k h, checksAt d R m S k h V) ∧
            (legal d R m S V ↔ checksAt d R m S d d V) ∧
            (legal d R m S V → solvesAt d R m S d d V)) ∧
       (∀ n d p m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → prices n d p m R →
            legal d R m R (exclusions d R) ∧
            checksAt d R m R d d (exclusions d R) ∧
            (∀ k h, checksAt d R m R k h (exclusions d R) →
              ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
            (ro_less Q e o e n → checksGiven d R m R e e (exclusions d R) ∧
              ¬ solvesAt d R m R e e (exclusions d R))) ∧
       (∀ d R, completeAt d R d d → ∀ b M, archive d R b M →
          ∃ Y, pathAt d R d d Y ∧ archive d R b Y) ∧
       (∀ d R b, level b Q Q → ∀ Y, fits d R b Y →
          verifies d R b Q (pinned Y) Y ∧ verifies d R b Q (withUnit Y) Y) ∧
       (∀ u b, rc_count Q e o u → rc_count Q e o b → IntrinsicSum Q u u b → ∀ d R Y, archive d R b Y →
            (∃ F G, binary d R F ∧ binary d R G ∧ equal (Y F) Q ∧
              equal (Y G) (cross Q) ∧ equal (across Y F) (across Y G) ∧ ¬ equal (Y F) (Y G)) ∧
            verifies d R b Q (pinned Y) Y ∧ verifies d R b Q (withUnit Y) Y ∧
            ¬ recoversHit d R b Q (pinned Y) (across Y) ∧
            recoversHit d R b Q (withUnit Y) (across Y) ∧
            ¬ verifies d R b Q (withUnit Y) (across Y)) ∧
       (∀ d R, (∀ k h, completeAt d R k h → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) →
          ∀ b Y, pathAt d R d d Y → archive d R b Y →
            solvesAt d R b Q d d (pinned Y) ∧
            ∀ k h, solvesAt d R b Q k h (pinned Y) → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
       (∀ lift, orients lift → ∀ t, IntrinsicSum Q e e t →
          ∀ d R, resolves d R → completeAt d R d d →
            ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ level m Q Q ∧
              ∀ S, SameViews Q S →
                (∀ V,
                  (legal d R m S V ↔ ∃ k h, checksAt d R m S k h V) ∧
                  (legal d R m S V ↔ checksAt d R m S d d V) ∧
                  (legal d R m S V → solvesAt d R m S d d V)) ∧
                (∀ k h V Y, pathAt d R k h Y → verifies d R m S V Y →
                    ∃ get, coherent get ∧ pathAt d R k h (fun F => get (Y F)) ∧
                      serves d R m S V (fun F => get (Y F))) ∧
                (∀ V, legal d R m S V → ∀ Y, visible d R Y →
                  ∀ k P, indexed k P → carried d R P Y →
                    (recoversHit d R m S V Y ↔ shared d R m S V Y)) ∧
                ∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
                  (∀ k V,
                    (checksAt d R m S k h V ↔ testRecord d R m S k h c V) ∧
                    (checksAt d R m S k h V → solvesAt d R m S k h V ∧ checksGiven d R m S k h V)) ∧
                  (∀ k V, legal d R m S V →
                    (solvesAt d R m S k h V ↔ hasCommon d R m S k h V) ∧
                    (hasCommon d R m S k h V ↔ hasRecord d R m S k h b V) ∧
                    (hasRecord d R m S k h b V ↔ hasReturn d R m S k h c V)) ∧
                  ∀ T V Y, visible d R Y → (∀ F, binary d R F → level c T (Y F)) →
                    verifies d R m S V Y →
                    (verifies d R m S V (across Y) ↔ respectsPair d R m S V Y) ∧
                    (recoversHit d R m S V (across Y) ↔ overlap d R m S V Y)) ∧
       (∃ lift t, orients lift ∧ IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          (∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
            ∀ d R k h Y, pathAt d R k h Y → fits d R b Y →
              ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ pathAt d R k h (across Z) ∧
                (∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧
                  equal (cross (across Z F)) (Y F)) ∧
                ∀ F G, binary d R F → binary d R G →
                  (equal (across Z F) (across Z G) ↔ equal (Y F) (Y G))) ∧
          (∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
            ∀ d R k W,
              (delivers d R k h W ↔ before d R k h b W) ∧
              (before d R k h b W ↔ through d R k h c W) ∧
              (delivers d R k h W ↔ ∃ Y, pathAt d R k h Y ∧ derives d R Y W)) ∧
          (∀ h, rc_count Q e o h → ∃ n d m, IntrinsicSum Q h e n ∧
            rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧
            ∀ R, SameViews Q R →
              checksGiven d R m R e e (exclusions d R) ∧
              (∀ k, ¬ solvesAt d R m R k h (exclusions d R)) ∧
              ∃ k, solvesAt d R m R k n (exclusions d R)) ∧
          ∀ n, rc_count Q e o n → ∃ d p m z, rpow_at Q e o t n d ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
            rpow_at Q e o t d z ∧ level d Q Q ∧
            ∀ R, SameViews Q R → prices n d p m R ∧
              (legal d R m R (exclusions d R) ∧
                checksAt d R m R d d (exclusions d R) ∧
                (∀ k h, checksAt d R m R k h (exclusions d R) →
                  ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
                (ro_less Q e o e n → checksGiven d R m R e e (exclusions d R) ∧
                  ¬ solvesAt d R m R e e (exclusions d R))) ∧
              (ro_less Q e o e n →
                (∃ A, level d R A) ∧
                (∀ A, level d R A → binary d R (excluding A) ∧ finds d R (excluding A)) ∧
                (∀ A B, level d R A → level d R B →
                  (sameOn d R (excluding A) (excluding B) ↔ equal A B)) ∧
                (∀ A B, level d R A → level d R B →
                  ∃ U, level d R U ∧ excluding A U ∧ excluding B U) ∧
                (∀ A U, level d R A → level d R U →
                  ((∀ B, level d R B → ¬ equal A B → excluding B U) ↔ equal A U)) ∧
                ¬ (∃ U, level d R U ∧ ∀ A, level d R A → excluding A U)) ∧
              (∃ Y, pathAt d R d d Y ∧ archive d R z Y ∧
                (∃ F G, binary d R F ∧ binary d R G ∧ equal (Y F) Q ∧
                  equal (Y G) (cross Q) ∧ equal (across Y F) (across Y G) ∧ ¬ equal (Y F) (Y G)) ∧
                verifies d R z Q (pinned Y) Y ∧ verifies d R z Q (withUnit Y) Y ∧
                ¬ recoversHit d R z Q (pinned Y) (across Y) ∧
                recoversHit d R z Q (withUnit Y) (across Y) ∧
                ¬ verifies d R z Q (withUnit Y) (across Y) ∧
                solvesAt d R z Q d d (pinned Y) ∧
                ∀ k h, solvesAt d R z Q k h (pinned Y) → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
              ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ level m Q Q ∧
                ∀ S, SameViews Q S →
                  (∀ V,
                    (legal d R m S V ↔ ∃ k h, checksAt d R m S k h V) ∧
                    (legal d R m S V ↔ checksAt d R m S d d V) ∧
                    (legal d R m S V → solvesAt d R m S d d V)) ∧
                  (∀ k h V Y, pathAt d R k h Y → verifies d R m S V Y →
                      ∃ get, coherent get ∧ pathAt d R k h (fun F => get (Y F)) ∧
                        serves d R m S V (fun F => get (Y F))) ∧
                  (∀ V, legal d R m S V → ∀ Y, visible d R Y →
                    ∀ k P, indexed k P → carried d R P Y →
                      (recoversHit d R m S V Y ↔ shared d R m S V Y)) ∧
                  ∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
                    (∀ k V,
                      (checksAt d R m S k h V ↔ testRecord d R m S k h c V) ∧
                      (checksAt d R m S k h V → solvesAt d R m S k h V ∧ checksGiven d R m S k h V)) ∧
                    (∀ k V, legal d R m S V →
                      (solvesAt d R m S k h V ↔ hasCommon d R m S k h V) ∧
                      (hasCommon d R m S k h V ↔ hasRecord d R m S k h b V) ∧
                      (hasRecord d R m S k h b V ↔ hasReturn d R m S k h c V)) ∧
                    ∀ T V Y, visible d R Y → (∀ F, binary d R F → level c T (Y F)) →
                      verifies d R m S V Y →
                      (verifies d R m S V (across Y) ↔ respectsPair d R m S V Y) ∧
                      (recoversHit d R m S V (across Y) ↔ overlap d R m S V Y))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
       let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
       let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, C F → B F ∨ ¬ B F) ∧
         ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
       let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
       let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∀ F, C F → named (W F)) ∧
         ∀ F, C F → ∀ i j, ∃ M, S M ∧
           ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
       let flexible := fun k h C L W =>
         ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
           (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
           (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
           (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → probe D M B →
             P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
             routes D B Y Z V → P j b D S V) → P k h C L W
       let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
         (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
         ∀ A, level m S A → H A ∨ ¬ H A
       let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
       let solvesAt := fun d R m S k h V =>
         ∃ W, pathAt d R k h W ∧ serves d R m S V W
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let hitsWithin := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
         ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧
           (∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
           ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T
       let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
       let checksGiven := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ A, level m S A → ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => V F A)
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let exclusions := fun d R F => avoids (forbid d R F)
       let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → level b Q (W F)
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
       let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
       let matchesAt := fun t d R k h =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
           checksGiven d R m S k h V → solvesAt d R m S k h V
       let matchesQuestions := fun t d R h =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
           (∃ k, rc_count Q e o k ∧ checksGiven d R m S k h V) →
             ∃ k, rc_count Q e o k ∧ solvesAt d R m S k h V
       let oneAnswer := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∃ A, level m S A ∧ ∀ F, binary d R F → finds m S (V F) → V F A
       let coherent := fun get : (X → X → Prop) → X → X → Prop =>
         ∀ A B, equal A B → equal (get A) (get B)
       let listing := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b H =>
         coherent H ∧ (∀ A, level b Q A → level m S (H A)) ∧
         ∀ F, binary d R F → finds m S (V F) → ∃ A, level b Q A ∧ V F (H A)
       let coversAt := fun d R m S V b => ∃ H, listing d R m S V b H
       let localAt := fun d R (B : (((X → X → Prop) → Prop) → Prop)) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → (B F ↔ B G)
       let singleAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ U, level m S U → ∃ A, level d R A ∧ localAt d R (fun F => V F U) A
       let parentTests := fun d R b (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → binary b Q (g F)) ∧
         ∀ T, level b Q T → ∃ A, level d R A ∧ localAt d R (fun F => g F T) A
       let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, binary d R F → C F ∨ ¬ C F) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
       let resolves := fun d R => ∀ C, clear d R C →
         (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
       let atSlot := fun b (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
           (H : (X → X → Prop) → X → X → Prop) (F : ((X → X → Prop) → Prop)) A =>
         level b Q A ∧ V F (H A)
       let regular := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → binary m S (V F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
       let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ R F, SameViews Q R → binary d R F →
           level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
           ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
       let expresses := fun d R b W => ∃ Y, fits d R b Y ∧ visible d R Y ∧ derives d R Y W
       let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
       let covered := fun d R h W =>
         ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧ supports d R H W ∧
           ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H
       let retains := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
       let completeAt := fun d R k h =>
         ∃ Y, pathAt d R k h Y ∧ retains d R Y
       (∀ (g : ((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) k h C L Y,
          flexible k h C L Y →
          ∀ (D : ((X → X → Prop) → Prop) → Prop)
              (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)),
            (∀ F, D F → C (g F)) →
            (∀ M, L M → S (fun F => M (g F))) →
            flexible k h D S (fun F => Y (g F))) ∧
       (∀ d R m S b, resolves d R → (∃ A, level m S A) →
          ∀ Y, visible d R Y → fits d R b Y → ∀ get, coherent get →
            (∀ F, binary d R F → level m S (get (Y F))) →
            ∃ H, coherent H ∧ (∀ T, level b Q T → level m S (H T)) ∧
              ∀ F, binary d R F → equal (H (Y F)) (get (Y F))) ∧
       (∀ d R A, level d R A → ∀ Y, pathAt d R e e Y →
          ∃ U, level d R U ∧ fixedAt d R Y U) ∧
       (∀ d R m S V, legal d R m S V → ∀ b H, listing d R m S V b H →
          regular d R b Q (atSlot b V H) ∧
          ∀ F, binary d R F → (finds b Q (atSlot b V H F) ↔ finds m S (V F))) ∧
       (∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∀ d R, resolves d R → ∀ m S, (∃ A, level m S A) →
            ∀ V, legal d R m S V → ∀ k, solvesAt d R m S k h V → coversAt d R m S V b) ∧
       (∀ d R m S V, legal d R m S V → ∀ b, coversAt d R m S V b →
          ∀ pick, rule b pick → ∃ W, serves d R m S V W ∧ expresses d R b W) ∧
       (∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ m S, (∃ A, level m S A) → ∀ V, legal d R m S V →
          ∀ h b, rpow_at Q e o t h b →
            (coversAt d R m S V b ↔ ∃ k, solvesAt d R m S k h V) ∧
            (coversAt d R m S V b ↔ ∃ k, IntrinsicSum Q h p k ∧ solvesAt d R m S k h V)) ∧
       (∀ d R A, level d R A → ∀ m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))),
          (checksGiven d R m S e e V ↔
            singleAt d R m S V ∧
            ∀ U, level m S U → ∀ F, binary d R F → V F U ∨ ¬ V F U)) ∧
       (∀ d R b g, parentTests d R b g → ∀ k h Y, pathAt b Q k h Y →
          pathAt d R k h (fun F => Y (g F))) ∧
       (∀ d R m S V, legal d R m S V → singleAt d R m S V →
          ∀ b H, listing d R m S V b H → parentTests d R b (atSlot b V H)) ∧
       (∀ b k h Y, pathAt b Q k h Y →
          (∀ F, binary b Q F → level b Q (Y F) ∧ (F (Y F) ↔ finds b Q F)) →
          ∀ d R m S V, legal d R m S V → singleAt d R m S V →
            coversAt d R m S V b → solvesAt d R m S k h V) ∧
       (∀ i a C L W, flexible i a C L W →
          ∀ k h, rc_count Q e o k → rc_count Q e o h →
            ¬ ro_less Q e o k i → ¬ ro_less Q e o h a → flexible k h C L W) ∧
       (∀ k h C L W, flexible k h C L W → SameRow Q k o ∨ SameRow Q h o →
          ∀ F G, C F → C G → equal (W F) (W G)) ∧
       (∀ b m S, rc_count Q e o b → ∀ H, coherent H →
          (∀ A, level b Q A → level m S (H A)) → indexed b (level b Q) →
          ∃ T, binary m S T ∧ (∀ B, T B → level m S B) ∧ (∀ A, level b Q A → T (H A)) ∧
            ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T) ∧
       (∀ b m S, rc_count Q e o b → indexed b (level b Q) → (∃ A, level m S A) →
          ∀ T : (X → X → Prop) → Prop, (∀ B, T B → level m S B) →
          ∀ k, rc_count Q e o k → ¬ ro_less Q e o b k → indexed k T →
          ∃ H, coherent H ∧ (∀ A, level b Q A → level m S (H A)) ∧
            ∀ B, T B → ∃ A, level b Q A ∧ equal B (H A)) ∧
       (∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∀ d R m S, (∃ A, level m S A) → ∀ V, legal d R m S V →
            (hitsWithin d R m S V b ↔ coversAt d R m S V b)) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → ∀ k h, rc_count Q e o k → rc_count Q e o h →
            (SameRow Q k o ∨ SameRow Q h o) →
            (solvesAt d R m S k h V ↔ oneAnswer d R m S V) ∧
            (checksGiven d R m S k h V → oneAnswer d R m S V)) ∧
       (∀ t h b q, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          rc_count Q e o q → IntrinsicSum Q q e b →
          ∀ d R A, level d R A → ∀ m S, (∃ U, level m S U) →
            ∀ V, legal d R m S V → checksGiven d R m S e e V →
              hitsWithin d R m S V b → solvesAt d R m S q h V) ∧
       (∀ t h b q, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          rc_count Q e o q → IntrinsicSum Q q e b →
          ∀ n d p z, rpow_at Q e o t n d → rc_count Q e o p →
            IntrinsicSum Q p e d → rpow_at Q e o t d z →
            ∀ R, SameViews Q R → ∀ m S, (∃ A, level m S A) → ∀ V, legal d R m S V →
              (hitsWithin d R m S V b ↔ ∃ k, solvesAt d R m S k h V) ∧
              (hitsWithin d R m S V b ↔ ∃ k, IntrinsicSum Q h p k ∧ solvesAt d R m S k h V) ∧
              (checksGiven d R m S e e V →
                (hitsWithin d R m S V b ↔ solvesAt d R m S q h V))) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ b, rc_count Q e o b →
            (hitsWithin d R m R (exclusions d R) b ↔ ¬ ro_less Q e o b d)) ∧
       (∀ t i j b, IntrinsicSum Q e e t → rc_count Q e o i → IntrinsicSum Q i e j →
          rpow_at Q e o t j b → ∀ d R A, level d R A →
            ∀ B : ((X → X → Prop) → Prop) → Prop,
              (∀ F, binary d R F → B F ∨ ¬ B F) →
              covered d R j (fun F (_ _ : X) => B F) →
              ∃ Y, pathAt d R j e Y ∧ reads d R Y B) ∧
       (∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ m S V, legal d R m S V →
            checksGiven d R m S d e V) ∧
       (∀ t d R, IntrinsicSum Q e e t → rc_count Q e o d → completeAt d R d d →
          ∀ z, rpow_at Q e o t d z → ∀ V, legal d R z Q V →
            checksGiven d R z Q d e V →
            (∀ k h, solvesAt d R z Q k h V → ¬ ro_less Q e o h d) →
            ∀ h, rc_count Q e o h →
              (matchesQuestions t d R h ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d) ∧
              ∀ k, rc_count Q e o k → ¬ ro_less Q e o k d →
                (matchesAt t d R k h ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d)) ∧
       (∀ t d z, IntrinsicSum Q e e t → rpow_at Q e o t d z →
          ∀ R Y, archive d R z Y → ∀ b, rc_count Q e o b →
            (hitsWithin d R z Q (pinned Y) b ↔ ¬ ro_less Q e o b z)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d p m z, rpow_at Q e o t n d ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
            rpow_at Q e o t d z ∧ level d Q Q ∧ ∀ R, SameViews Q R →
            (∀ b, rc_count Q e o b →
              (hitsWithin d R m R (exclusions d R) b ↔ ¬ ro_less Q e o b d)) ∧
            (∃ Y, archive d R z Y ∧ legal d R z Q (pinned Y) ∧
              checksGiven d R z Q d e (pinned Y) ∧ solvesAt d R z Q d d (pinned Y) ∧
              (∀ k h, solvesAt d R z Q k h (pinned Y) →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
              ∀ b, rc_count Q e o b →
                (hitsWithin d R z Q (pinned Y) b ↔ ¬ ro_less Q e o b z)) ∧
            (∀ h, rc_count Q e o h →
              (matchesQuestions t d R h ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d) ∧
              ∀ k, rc_count Q e o k → ¬ ro_less Q e o k d →
                (matchesAt t d R k h ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d)) ∧
            ∀ a, rc_count Q e o a → ∃ l, rpow_at Q e o t a l ∧
              ∀ S, SameViews Q S → (∃ A, level l S A) ∧ ∀ V, legal d R l S V →
              checksGiven d R l S d e V ∧
              (∀ k h, rc_count Q e o k → rc_count Q e o h →
                (SameRow Q k o ∨ SameRow Q h o) →
                (solvesAt d R l S k h V ↔ oneAnswer d R l S V) ∧
                (checksGiven d R l S k h V → oneAnswer d R l S V)) ∧
              ∀ h, rc_count Q e o h → ∃ b q, rpow_at Q e o t h b ∧
                rc_count Q e o q ∧ IntrinsicSum Q q e b ∧
                (hitsWithin d R l S V b ↔ ∃ k, solvesAt d R l S k h V) ∧
                (hitsWithin d R l S V b ↔ ∃ k, IntrinsicSum Q h p k ∧ solvesAt d R l S k h V) ∧
                (checksGiven d R l S e e V →
                  (hitsWithin d R l S V b ↔ solvesAt d R l S q h V)))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
         (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
         ∀ A, level m S A → H A ∨ ¬ H A
       let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let hitsWithin := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
         ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧
           (∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
           ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T
       let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → level b Q (W F)
       let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
       let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
         ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
       let shared := fun d R m S V Y =>
         ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
       let via := fun d R m S V b =>
         ∃ Y, fits d R b Y ∧ visible d R Y ∧ shared d R m S V Y
       let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
           (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
           equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
       let after := fun d R m S V Y c =>
         ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
       let joint := fun d R m S V b c =>
         ∃ Y, fits d R b Y ∧ visible d R Y ∧ after d R m S V Y c
       let restricted := fun (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
           (Y : (((X → X → Prop) → Prop) → X → X → Prop)) A F U =>
         equal A (Y F) ∧ V F U
       let perValue := fun d R m S V b Y c =>
         ∀ A, level b Q A → hitsWithin d R m S (restricted V Y A) c
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let serial := fun d R m S V b c =>
         ∃ Y Z, fits d R b Y ∧ visible d R Y ∧ fits d R c Z ∧
           derives d R Y Z ∧ shared d R m S V Z
       let minimum := fun d R m S V l => rc_count Q e o l ∧
         ∀ b, rc_count Q e o b → (hitsWithin d R m S V b ↔ ¬ ro_less Q e o b l)
       let depth := fun t l r => rc_count Q e o r ∧
         ∀ i b, rpow_at Q e o t i b → (¬ ro_less Q e o b l ↔ ¬ ro_less Q e o i r)
       let interfaces := fun t d R m S V r =>
         (∀ i b, rpow_at Q e o t i b →
           (via d R m S V b ↔ ¬ ro_less Q e o i r)) ∧
         ∀ i b j c, rpow_at Q e o t i b → rpow_at Q e o t j c →
           (serial d R m S V b c ↔ ¬ ro_less Q e o i r ∧ ¬ ro_less Q e o j r) ∧
           (∀ Y, fits d R b Y → visible d R Y →
             (after d R m S V Y c ↔ perValue d R m S V b Y c)) ∧
           ∀ h, IntrinsicSum Q i j h →
             (joint d R m S V b c ↔ ¬ ro_less Q e o h r) ∧
             (¬ ro_less Q e o h r ↔
               ∃ Y, fits d R b Y ∧ visible d R Y ∧ perValue d R m S V b Y c)
       let measured := fun t d R m S V l r =>
         minimum d R m S V l ∧ depth t l r ∧ interfaces t d R m S V r ∧
         (∀ k, minimum d R m S V k → SameRow Q l k) ∧
         ∀ h, depth t l h → SameRow Q r h
       let suppliedVia := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
         ∃ W : ((X → X → Prop) → Prop) → (X → X → Prop) → X → X → Prop,
           ∀ F U, binary d R F → level m S U → level b Q (W F U) ∧
             ∀ G T, binary d R G → level m S T →
               (equal (W F U) (W G T) ↔ (V F U ↔ V G T))
       let transfers := fun t d R b =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
           ∀ V, legal d R m S V → suppliedVia d R m S V b → via d R m S V b
       let constantAnswer := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ F U G T, binary d R F → level m S U → binary d R G → level m S T →
           (V F U ↔ V G T)
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
       let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
       let withUnit := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal Q A ∨ equal (Y F) A
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let exclusions := fun d R F => avoids (forbid d R F)
       let rectangle := fun b c a
           (pack : (X → X → Prop) → (X → X → Prop) → X → X → Prop)
           (left right : (X → X → Prop) → X → X → Prop) =>
         (∀ U V, level b Q U → level c Q V → level a Q (pack U V)) ∧
         (∀ W, level a Q W → level b Q (left W) ∧ level c Q (right W)) ∧
         ∀ U V W, level b Q U → level c Q V → level a Q W →
           (equal (pack U V) W ↔ equal U (left W) ∧ equal V (right W))
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
         (∀ A, SameViews Q A → root A (lift A)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
       let lastBit := fun (lift : ((X → X → Prop) → X → X → Prop)) (U : X → X → Prop) =>
         equal U (lift (ReadThrough Q U U))
       let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
         (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
           (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
       let mark := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
         lastBit (fun A => name A (Q e e))
       let square := fun A => ReadThrough Q A A
       let loss := fun t d R m S V Y j =>
         ∀ k u, rpow_at Q e o t k u →
           (after d R m S V Y u ↔ ¬ ro_less Q e o k j)
       let optimalCuts := fun t d R m S V r =>
         ∃ a, rpow_at Q e o t r a ∧ via d R m S V a ∧
           (∀ Y, fits d R a Y → visible d R Y → shared d R m S V Y →
             (after d R m S V (across Y) e ↔ SameRow Q r o) ∧
             after d R m S V (across Y) t) ∧
           ∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j r →
             ∃ b c, rpow_at Q e o t i b ∧ rpow_at Q e o t j c ∧
             ∃ pack left right, rectangle b c a pack left right ∧
               (∀ W, level a Q W → level c (left W) W ∧
                 ∀ U, level c U W → equal U (left W)) ∧
               ∀ Y, fits d R a Y → visible d R Y → shared d R m S V Y →
                 together d R m S V (fun F => left (Y F)) (fun F => right (Y F)) ∧
                 loss t d R m S V (fun F => left (Y F)) j
       let coherent := fun get : (X → X → Prop) → X → X → Prop =>
         ∀ A B, equal A B → equal (get A) (get B)
       let listing := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b H =>
         coherent H ∧ (∀ A, level b Q A → level m S (H A)) ∧
         ∀ F, binary d R F → finds m S (V F) → ∃ A, level b Q A ∧ V F (H A)
       let coversAt := fun d R m S V b => ∃ H, listing d R m S V b H
       let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, binary d R F → C F ∨ ¬ C F) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
       let resolves := fun d R => ∀ C, clear d R C →
         (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
       let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ R F, SameViews Q R → binary d R F →
           level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
           ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
       let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
       let hits := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
           (H : (X → X → Prop) → Prop) =>
         ∀ F, binary d R F → finds m S (V F) → ∃ A, level m S A ∧ H A ∧ V F A
       let boundedSet := fun m S (H : (X → X → Prop) → Prop) b =>
         ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k (fun A => level m S A ∧ H A)
       let squareOf := fun (Y : ((X → X → Prop) → Prop) → X → X → Prop) F =>
         ReadThrough Q (Y F) (Y F)
       let remaining := fun t d R m S V Y j =>
         rc_count Q e o j ∧ loss t d R m S V Y j
       let available := fun t d R Y => ∃ i b,
         rpow_at Q e o t i b ∧ fits d R b Y ∧ visible d R Y
       let offsets := fun t d R m S V Y Z i =>
         ∀ k c h a, rpow_at Q e o t k c → IntrinsicSum Q i k h → rpow_at Q e o t h a →
           after d R m S V Z c → after d R m S V Y a
       let replaces := fun t d R Y Z i =>
         ∀ j m, rpow_at Q e o t j m → ∀ S, SameViews Q S →
           ∀ V, legal d R m S V → offsets t d R m S V Y Z i
       let chain := fun (E : (((X → X → Prop) → Prop) → X → X → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → X → Prop) Y Z i =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → X → Prop,
           (∀ A B j, rc_count Q e o j → E A B j → P A B j) →
           (∀ A B C j k h, P A B j → P B C k → IntrinsicSum Q j k h → P A C h) →
             P Y Z i
       let reaches := fun t d R m S V Y E i =>
         ∃ Z, available t d R Z ∧ shared d R m S V Z ∧ chain E Y Z i
       let universalAt := fun t d R Y b =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
           ∀ V, legal d R m S V → suppliedVia d R m S V b → after d R m S V Y b
       let outcome := fun t d R m S V Y j =>
         remaining t d R m S V Y j ∧
         (∀ k, remaining t d R m S V Y k → SameRow Q j k) ∧
         (SameRow Q j o ↔ shared d R m S V Y) ∧
         ∀ i, rc_count Q e o i →
           (reaches t d R m S V Y (offsets t d R m S V) i ↔ ¬ ro_less Q e o i j) ∧
           (reaches t d R m S V Y (replaces t d R) i ↔ ¬ ro_less Q e o i j)
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
       let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, C F → B F ∨ ¬ B F) ∧
         ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
       let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
       let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∀ F, C F → named (W F)) ∧
         ∀ F, C F → ∀ i j, ∃ M, S M ∧
           ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
       let flexible := fun k h C L W =>
         ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
           (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
           (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
           (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → probe D M B →
             P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
             routes D B Y Z V → P j b D S V) → P k h C L W
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
       let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
       let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
       let solvesAt := fun d R m S k h V =>
         ∃ W, pathAt d R k h W ∧ serves d R m S V W
       let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → equal (Y F) (W F)
       let respects := fun (H : (X → X → Prop) → (X → X → Prop) → X → X → Prop) =>
         ∀ A B U V, equal A B → equal U V → equal (H A U) (H B V)
       let follows := fun d R m S V Y k h =>
         ∃ W, pathAt d R k h W ∧ together d R m S V Y W
       let combined := fun d R m S V Y W p s =>
         ∃ l U get, IntrinsicSum Q s p l ∧ pathAt d R l s U ∧
           derives d R U Y ∧ derives d R U W ∧ coherent get ∧
           serves d R m S V (fun F => get (U F)) ∧ pathAt d R l s (fun F => get (U F))
       let built := fun d R m S V Y k h c v p s =>
         ∃ W Z H, pathAt d R k h W ∧ fits d R c W ∧ visible d R W ∧
           together d R m S V Y W ∧ pathAt d R k h Z ∧ fits d R v Z ∧
           pathAt d R k h (across Z) ∧ agrees d R (fun F => cross (across Z F)) W ∧
           respects H ∧ serves d R m S V (fun F => H (Y F) (W F)) ∧
           serves d R m S V (fun F => H (Y F) (cross (across Z F))) ∧
           (∀ l q T, pathAt d R l q T → agrees d R T Y → ∀ x y,
             IntrinsicSum Q l k x → IntrinsicSum Q q h y → solvesAt d R m S x y V) ∧
           combined d R m S V Y W p s
       let directAnswer := fun d R m S V (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∃ H, respects H ∧ serves d R m S V (fun F => H (Y F) (W F)) ∧
           ∀ k h, pathAt d R k h W → ∀ l q T, pathAt d R l q T → agrees d R T Y →
             ∀ x y, IntrinsicSum Q l k x → IntrinsicSum Q q h y →
               pathAt d R x y (fun F => H (T F) (W F)) ∧
               serves d R m S V (fun F => H (T F) (W F))
       let comparison := fun d R m S V Y j b k h c v p s =>
         ((∃ l, follows d R m S V Y l h) ↔ ¬ ro_less Q e o h j) ∧
         (follows d R m S V Y k h ↔ ¬ ro_less Q e o h j) ∧
         (built d R m S V Y k h c v p s ↔ ¬ ro_less Q e o h j) ∧
         ((∀ A, level b Q A → solvesAt d R m S k h (restricted V Y A)) ↔ ¬ ro_less Q e o h j)
       let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
       let checksGiven := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ A, level m S A → ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => V F A)
       let localAt := fun d R (B : (((X → X → Prop) → Prop) → Prop)) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → (B F ↔ B G)
       let singleAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ U, level m S U → ∃ A, level d R A ∧ localAt d R (fun F => V F U) A
       let retains := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
       let completeAt := fun d R k h =>
         ∃ Y, pathAt d R k h Y ∧ retains d R Y
       let prices := fun n d p m R =>
         checksGiven d R m R e e (exclusions d R) ∧
         solvesAt d R m R p n (exclusions d R) ∧
         (∀ k h, solvesAt d R m R k h (exclusions d R) →
           ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n) ∧
         completeAt d R d d ∧
         ∀ k h, completeAt d R k h → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d
       let upAt := fun d R m S
           (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U =>
         level m S U ∧ ∀ F, binary d R F → F A → V F U
       let downAt := fun d R m S
           (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U =>
         level m S U ∧ ∀ F, binary d R F → ¬ F A → V F U
       let side := fun d R m S V A U => upAt d R m S V A U ∨ downAt d R m S V A U
       let doubleAt := fun d R m S V A =>
         level d R A ∧ finds m S (upAt d R m S V A) ∧ finds m S (downAt d R m S V A)
       let chosen := fun d R m S V
           (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) A =>
         pick S (side d R m S V A)
       let covered := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (H : (X → X → Prop) → X → X → Prop) =>
         (∀ A B, level d R A → level d R B → equal A B → equal (H A) (H B)) ∧
         (∀ A, level d R A → level m S (H A)) ∧
         ∀ F, binary d R F → finds m S (V F) → ∃ A, level d R A ∧ V F (H A)
       let room := fun (B : X → X → Prop) i j =>
         ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
           ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
       let checkIn := fun d R m S V (B : X → X → Prop) =>
         ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ checksGiven d R m S k h V
       let solveIn := fun d R m S V (B : X → X → Prop) =>
         ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ solvesAt d R m S k h V
       let fromOne := fun t d R B =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
           checksGiven d R m S e e V → solveIn d R m S V B
       let allAt := fun t d R B =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
           solveIn d R m S V B
       let parentTests := fun d R b (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → binary b Q (g F)) ∧
         ∀ T, level b Q T → ∃ A, level d R A ∧ localAt d R (fun F => g F T) A
       let selects := fun t
           (choose : X → (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ n d, rpow_at Q e o t n d → rule d (choose n)
       let rates := fun t =>
         ∀ n, rc_count Q e o n → ∃ d p m, rpow_at Q e o t n d ∧
           rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
           ∀ R, SameViews Q R → prices n d p m R
       let pattern := fun d R z V =>
         legal d R z Q V ∧ checksGiven d R z Q d e V ∧
         ∀ k h, solvesAt d R z Q k h V → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d
       let accommodates := fun t (B C : X → X → X → Prop) =>
         ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
           checkIn d R m S V (B n) → solveIn d R m S V (C n)
       let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
       let enough := fun t (B : X → X → X → Prop) =>
         ∀ n d, rpow_at Q e o t n d → room (B n) d d
       let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
         ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
           B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
       let generated := fun (L : (X → X → X → Prop) → Prop) B =>
         ∀ P : (X → X → X → Prop) → Prop, P oneBudget → (∀ A, L A → P A) →
           (∀ A C, P A → P C → P (combinedBudget A C)) → P B
       let acrossLevels := fun t L =>
         ∀ B, generated L B → ∃ C, generated L C ∧ accommodates t B C
       let completeScale := fun t L => ∃ B, generated L B ∧ enough t B
       let works := fun t (P : X → X → (X → X → Prop) → X → X → (X → X → Prop) →
           (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → Prop)
           (test : X → (X → X → Prop) → X → (X → X → Prop) →
           (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → (X → X → Prop) → Prop)
           (B : X → X → X → Prop) =>
         ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
           P n d R a m S V → test d R m S V (B n)
       let passesFamilies := fun t L =>
         ∀ P, (∃ B, generated L B ∧ works t P checkIn B) →
           ∃ C, generated L C ∧ works t P solveIn C
       let allFamilies := fun t L =>
         ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d →
           ∀ R, SameViews Q R → allAt t d R (B n)
       let small := fun (_ : X → X → X → Prop) => ¬ Q e e
       let whole := fun t => fun (B : X → X → X → Prop) =>
         ∀ n k h, B n k h ↔ rpow_at Q e o t n k ∧ SameRow Q k h
       let sameFamilies := fun t L =>
         ∀ P, (∃ B, generated L B ∧ works t P solveIn B) ↔
           ∃ C, generated L C ∧ works t P checkIn C
       let injects := fun (T : (X → X → Prop) → Prop) b =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           (∀ A, T A → level b Q (get A)) ∧
           ∀ A B, T A → T B → (equal (get A) (get B) ↔ equal A B)
       let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
       let lossless := fun d R b => ∃ Y, fits d R b Y ∧ reflects d R Y
       let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
         ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
       let parentSize := fun t R n r =>
         ∃ d, rpow_at Q e o t n d ∧ width t (injects (level d R)) r
       let inputSize := fun t R n r =>
         ∃ d, rpow_at Q e o t n d ∧ width t (lossless d R) r
       let laterAt := fun d R k h =>
         ∃ Y, pathAt d R k h Y ∧ ∀ A, level d R A → reads d R Y (fun F => F A)
       let laterEverywhere := fun t L =>
         ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
           ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B n k h ∧ laterAt d R k h
       let tower := fun t i n => ∃ x, rpow_at Q e o t i x ∧ rpow_at Q e o t x n
       let baseBudget := fun (size : X → X → Prop) n k h => size n k ∧ SameRow Q k h
       let productBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
         ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
           B n i j ∧ C n a b ∧ am_mul Q e o i a k ∧ am_mul Q e o j b h
       let underBudget := fun (A C : X → X → X → Prop) =>
         ∀ n k h, rc_count Q e o n → rc_count Q e o k → rc_count Q e o h → C n k h → room (A n) k h
       let computed := fun size B => ∀ P : (X → X → X → Prop) → Prop,
         P oneBudget → P (baseBudget size) →
         (∀ A C, P A → P C → P (combinedBudget A C)) →
         (∀ A C, P A → P C → P (productBudget A C)) →
         (∀ A C, P A → underBudget A C → P C) → P B
       let bounded := fun t (B : X → X → X → Prop) r => rc_count Q e o r ∧
         ∀ i n j y, tower t i n → IntrinsicSum Q i r j → tower t j y →
           ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h → within y k ∧ within y h
       let exclusionFamily := fun (_ : X) d R (_ : X) m S
           (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         IntrinsicSum Q d d m ∧ (∀ A, level m S A ↔ level m R A) ∧
         ∀ F A, binary d R F → level m S A → (V F A ↔ exclusions d R F A)
       let positions := fun d R (I : X → (X → X → Prop) → Prop) =>
         (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
         (∀ U, level d R U ↔ ∃ i, I i U) ∧
         ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
           ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let prefixMark := fun (I : X → (X → X → Prop) → Prop) i
           (F : (X → X → Prop) → Prop) a (_ : X) => ro_less Q e o a i ∧ ∃ A, I a A ∧ F A
       let bitTable := fun (B : (((X → X → Prop) → Prop) → Prop)) F (_ _ : X) => B F
       let verdictAt := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => finds m S (V F))
       let verdictIn := fun d R m S V (B : X → X → Prop) =>
         ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ verdictAt d R m S k h V
       let verdictScale := fun t L =>
         ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d → room (B n) d e
       let passesDecisions := fun t L =>
         ∀ P, (∃ B, generated L B ∧ works t P checkIn B) →
           ∃ C, generated L C ∧ works t P verdictIn C
       let singleQuestion := fun t (B : X → X → X → Prop) =>
         ∀ n k h, B n k h ↔ rpow_at Q e o t n k ∧ SameRow Q h e
       let direct := fun d R k W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
           (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
             level d R A → P i Y → P i Z →
             (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
             P j V) → P k W
       let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W, cells d R W ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let returnsViaPair := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let top := fun d R i (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∃ A Y Z, level d R A ∧ direct d R i Y ∧ direct d R i Z ∧
           ∀ F, binary d R F → (F A → equal (W F) (Y F)) ∧ (¬ F A → equal (W F) (Z F))
       let unanimous := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
           (C : (((X → X → Prop) → Prop) → Prop)) =>
         ∃ A, level m S A ∧ ∀ F, binary d R F → C F → finds m S (V F) → V F A
       let accepted := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
           (C : (((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → C F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
       let canGive := fun d R m S V C k => ∃ W, direct d R k W ∧ accepted d R m S V C W
       let yesSide := fun (C : (((X → X → Prop) → Prop) → Prop)) (A : X → X → Prop)
           (F : (X → X → Prop) → Prop) => C F ∧ F A
       let noSide := fun (C : (((X → X → Prop) → Prop) → Prop)) (A : X → X → Prop)
           (F : (X → X → Prop) → Prop) => C F ∧ ¬ F A
       let splitsAt := fun d R m S V C i A =>
         canGive d R m S V (yesSide C A) i ∧ canGive d R m S V (noSide C A) i
       let height := fun d R m S V C j => rc_count Q e o j ∧
         ∀ k, rc_count Q e o k → (canGive d R m S V C k ↔ ¬ ro_less Q e o k j)
       let allInputs := fun (_ : (X → X → Prop) → Prop) => Q e e
       let branchLaw := fun d R m S V
           (J : ((((X → X → Prop) → Prop) → Prop) → X → Prop)) =>
         (∀ C, clear d R C → ∀ k, SameRow Q k o → (J C k ↔ unanimous d R m S V C)) ∧
         ∀ C, clear d R C → ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j →
           (J C j ↔ ∃ A, level d R A ∧ J (yesSide C A) i ∧ J (noSide C A) i)
       let tagTask := fun (U Z : X → X → Prop)
           (B : (((X → X → Prop) → Prop) → Prop)) F A =>
         (B F ∧ equal U A) ∨ (¬ B F ∧ equal Z A)
       let reports := fun d R B k => ∃ Y, direct d R k Y ∧ reads d R Y B
       let threshold := fun (H : X → Prop) i =>
         rc_count Q e o i ∧ ∀ k, rc_count Q e o k → (H k ↔ ¬ ro_less Q e o k i)
       let rangeTest := fun (H : X → Prop) d =>
         (∀ k, rc_count Q e o k → H k ∨ ¬ H k) ∧
         (∀ i j, rc_count Q e o i → rc_count Q e o j → ¬ ro_less Q e o j i → H i → H j) ∧ H d
       let checkedAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) k =>
         ∀ A, level m S A → reports d R (fun F => V F A) k
       let answerable := fun d R m S V => canGive d R m S V allInputs
       let existsAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         reports d R (fun F => finds m S (V F))
       let leastHeight := fun (H : X → Prop) d i =>
         threshold H i ∧ H i ∧ ¬ ro_less Q e o d i ∧ ∀ j, threshold H j → SameRow Q i j
       let triple := fun d R m S V i j k =>
         leastHeight (checkedAt d R m S V) d i ∧ leastHeight (existsAt d R m S V) d j ∧
         leastHeight (answerable d R m S V) d k
       let byDepth := fun (H : X → (X → X → Prop) → X → (X → X → Prop) →
           (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → X → Prop)
           d R m S V (B : X → X → Prop) =>
         ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ H d R m S V k
       let coversDepth := fun t (B : X → X → X → Prop) =>
         ∀ n d, rpow_at Q e o t n d →
           ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B n k h ∧ ¬ ro_less Q e o k d
       let primitiveScale := fun t L => ∃ B, generated L B ∧ coversDepth t B
       let coversWidth := fun t R L =>
         ∃ B, generated L B ∧ ∀ n, rc_count Q e o n → ∃ d, inputSize t R n d ∧
           ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B n k h ∧ ¬ ro_less Q e o k d
       let primitivePass := fun t L H =>
         ∀ P, (∃ B, generated L B ∧ works t P (byDepth checkedAt) B) →
           ∃ A, generated L A ∧ works t P (byDepth H) A
       let primitiveSame := fun t L =>
         ∀ P, (∃ B, generated L B ∧ works t P (byDepth answerable) B) ↔
           ∃ A, generated L A ∧ works t P (byDepth checkedAt) A
       let off := fun _ : X → X → Prop => ¬ Q e e
       let viaTable := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∃ W, supplied d R W ∧ cells d R W ∧
           ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → (B F ↔ B G)
       let scans := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             viaTable d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let point := fun A => fun V => equal A V
       let separatesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ A B, level d R A → level d R B → equal (W (point A)) (W (point B)) → equal A B
       let seesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ A, level d R A → ¬ equal (W off) (W (point A))
       let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
           (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
       let sparse := fun d R (F : (X → X → Prop) → Prop) =>
         ∀ A B, level d R A → level d R B → F A → F B → equal A B
       let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
         C off ∧ ∀ A, level d R A → C (point A)
       let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let skip := fun A (F : (X → X → Prop) → Prop) U => F U ∧ ¬ equal A U
       let choosesParent := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level d R (get T) ∧ (finds d R F → F (get T))
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let unpack := fun (T : X → X → Prop) => cross (paired T)
       let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
       let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
       let appears := fun d R (F : (X → X → Prop) → Prop) T =>
         named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
       let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         localCells d R C W ∧ ∀ F, C F → named (W F)
       let answersAny := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, C F → appears d R F (unpack (W F))
       let saysYes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, C F → C G → equal (unpack (W F)) (unpack (W G)) → (finds d R F ↔ finds d R G)
       let reserve := fun (A T : X → X → Prop) i j => T i j ∨ blank T ∧ A i j
       let sendsChild := fun d m R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop)
           (get : (X → X → Prop) → X → X → Prop) =>
         ∀ F, C F → ∀ T, equal (unpack (W F)) T → level m R (get T) ∧
           (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let trimmed := fun d R lift A (F : (X → X → Prop) → Prop) => stream d R lift (skip A F)
       let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
       let withReserve := fun d R A F => binary d R F ∧ sparse d R (skip A F)
       let canDecide := fun d R C => ∃ W, takes d R C W ∧ saysYes d R C W
       let canPick := fun d m R C => ∃ W get, takes d R C W ∧ sendsChild d m R C W get
       let agreesThere := fun (C : ((X → X → Prop) → Prop) → Prop)
           (Y Z : ((X → X → Prop) → Prop) → X → X → Prop) => ∀ F, C F → equal (Y F) (Z F)
       let columnInput := fun d R (F : (X → X → Prop) → Prop) =>
         ∃ j, Contact.A Q e j ∧ ∀ A, level d R A → (F A ↔ A e j)
       let unitInput := fun m R (F : (X → X → Prop) → Prop) =>
         ∃ j, Contact.A Q e j ∧ ∀ U, level m R U → (F (square U) ↔ query Q e j U)
       let literalAt := fun m R (F : (X → X → Prop) → Prop) S i j =>
         ∀ U, level m R U → (F (square U) ↔ query S i j U)
       let oneProbe := fun m R F => ∃ S i j, SameViews Q S ∧ literalAt m R F S i j
       let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
       let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
         ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun U => U)) →
           (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
           (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
             P i A → P j (fun U => tie S (A U))) → P h J
       let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
         SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
         ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
       let merged := fun (J : (X → X → Prop) → X → X → Prop) U V =>
         named V ∧ equal (J U) (J V)
       let survives := fun (J : (X → X → Prop) → X → X → Prop)
           (F : (X → X → Prop) → Prop) =>
         ∃ G, stable G ∧ ∀ U, SameViews Q U → (F U ↔ G (J U))
       let passAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop)
           (J : (X → X → Prop) → X → X → Prop) i j =>
         ∀ F, C F → (J (W F) i j ↔ finds d R F)
       let emptyAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop)
           (J : (X → X → Prop) → X → X → Prop) i j =>
         ∀ F, C F → (J (W F) i j ↔ ¬ finds d R F)
       let rowHit := fun (U : X → X → Prop) => ∃ j, Contact.A Q e j ∧ U e j
       let atSomeDepth := fun d R C =>
         ∃ h J W i j, cycles h J ∧ takes d R C W ∧ passAt d R C W J i j
       let getMarked := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, C F → finds d R F → ∀ T, equal (W F) T → level d R (get T) ∧ F (get T)
       let flip := fun (A : X → X → Prop) i j => A j i
       let diag := fun A => ReadThrough Q A (flip A)
       let pos := fun A => SameViews Q A ∧ ∃ z, A z z
       let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
         ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
       let matchAt := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j F x =>
         move (W F) i x ∧ Y F x j
       let matched := fun (C : ((X → X → Prop) → Prop) → Prop) W Y i j x =>
         ∃ F, C F ∧ matchAt W Y i j F x
       let indexedRows := fun d (H : X → Prop) =>
         ∃ I : X → X → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ x, I i x) ∧
           (∀ x, H x ↔ ∃ i, I i x) ∧
           ∀ i x, I i x → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j y, I j y → (SameRow Q i j ↔ SameRow Q x y)
       let recoverAt := fun d R (C : ((X → X → Prop) → Prop) → Prop) W Y i j =>
         ∃ get : X → X → X → Prop, ∀ F, C F → ∀ x, matchAt W Y i j F x →
           ∀ y, SameRow Q x y → level d R (get y) ∧ F (get y)
       let oneProduct := fun d R C =>
         ∃ W Y i j, takes d R C W ∧ takes d R C Y ∧ productAt d R C W Y i j
       let bothOrders := fun d R C j =>
         takes d R C (raw d R) ∧ takes d R C (fun F => flip (raw d R F)) ∧
         productAt d R C (raw d R) (fun F => flip (raw d R F)) e j ∧
         productAt d R C (fun F => flip (raw d R F)) (raw d R) e j
       let directCell := fun d R C =>
         ∃ W i j, takes d R C W ∧ ∀ F, C F → (W F i j ↔ finds d R F)
       let duo := fun A B U => point A U ∨ point B U
       let acrossPair := fun A B (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         SameViews Q (W off) ∧
         equal (ReadThrough Q (W (point A)) (W (point B)))
           (ReadThrough Q (W off) (W (duo A B)))
       let threeLive := fun A B (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         SameViews Q (W (point A)) ∧ SameViews Q (W (point B)) ∧ SameViews Q (W (duo A B))
       let products := fun d R C W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ Z, takes d R C Z → P Z) →
           (∀ Z, P Z → P (fun F => flip (Z F))) →
           (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
       let reportsAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
         ∀ F, C F → (Z F i j ↔ finds d R F)
       let throughTree := fun d R C => ∃ Z i j, products d R C Z ∧ reportsAt d R C Z i j
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let walk := fun t n d R M Y H =>
         ∀ P : X → X → (X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
             P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
           (∀ i j k l A S T B C V W J L,
             rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
             SameViews Q A → root A S → root A T → ¬ equal S T →
             P i k S B V J → P i k T C W L →
             P j l A (fun F => ReadThrough Q (B F) (C F))
               (fun F => choose (query Q e e (B F)) (W F) (V F))
               (fun F U => level k S U ∨
                 (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
           P n d R M Y H
       let productLayers := fun d R C h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i Z, SameRow Q i o → takes d R C Z → P i Z) →
           (∀ i Z, P i Z → P i (fun F => flip (Z F))) →
           (∀ i j Z, rc_count Q e o i → IntrinsicSum Q i e j → P i Z → P j Z) →
           (∀ i j U V, rc_count Q e o i → IntrinsicSum Q i e j → P i U → P i V →
             P j (fun F => ReadThrough Q (U F) (V F))) → P h W
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
       let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let layers := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i Y, SameRow Q i o → initial d R Y → P i Y) →
           (∀ i j Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
             combines d R Y Z V → P i Y → P i Z → P j V) → P h W
       let shadow := fun d R (W V : ((X → X → Prop) → Prop) → X → X → Prop) =>
         V off e e ∧ ∀ F, binary d R F → V F e e →
           ∀ A, level d R A → F A → equal (W off) (W (point A))
       let signalsEmpty := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
         ∀ F, C F → (W F i j ↔ ¬ finds d R F)
       let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
       let readsExistence := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
         ∀ F G, C F → C G → (Z F i j ↔ Z G i j) → (finds d R F ↔ finds d R G)
       let decidesBy := fun d R C h =>
         ∃ k W i j, ¬ ro_less Q e o h k ∧ productLayers d R C k W ∧ readsExistence d R C W i j
       let readsParents := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (J : (((X → X → Prop) → Prop) → Prop) → Prop) =>
         (∀ B, J B → (∀ F, C F → B F ∨ ¬ B F) ∧ ∃ A, level d R A ∧
           ∀ F G, C F → C G → (F A ↔ G A) → (B F ↔ B G)) ∧
         ∀ A, level d R A → ∃ B, J B ∧ ∀ F, C F → (B F ↔ F A)
       let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
           (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
           (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
             (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
             P j W) → P h V
       let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
         ∀ U, equal T U → L F U
       let delivers := fun C J h L => ∃ V, inquiries C J h V ∧ ∀ F, C F → agreeable L F (V F)
       let plan := fun d R (C : ((X → X → Prop) → Prop) → Prop) h L =>
         ∃ H k T, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧
           ¬ ro_less Q e o h k ∧ indexed k H ∧
           (∀ F, C F → (∀ A, H A → ¬ F A) → agreeable L F T) ∧
           ∀ A, H A → ∃ U, ∀ F, C F → F A → agreeable L F U
       let cellTests := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop)
           (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ u v, (∀ F, B F ↔ W F u v) ∨ (∀ F, B F ↔ Y F u v)
       let rowTests := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j
           (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ x, ∀ F, B F ↔ matchAt W Y i j F x
       let markTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ A, level d R A ∧ ∀ F, B F ↔ F A
       let unitRow := fun x (T : X → X → Prop) => ∀ u v, T u v ↔ Q x v
       let returnRow := fun W Y i j F T => ∀ x, matchAt W Y i j F x → unitRow x T
       let returnBit := fun d R F (T : X → X → Prop) => T e e ↔ finds d R F
       let exactRow := fun d R W Y i j F T => returnRow W Y i j F T ∧ (¬ finds d R F → blank T)
       let silentSupport := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           h (V : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧
           ¬ ro_less Q e o h k ∧ indexed k H ∧
           (∀ F, C F → (∀ A, H A → ¬ F A) → equal (V off) (V F)) ∧
           ∀ A, level d R A → ∀ F, C F → F A → equal (V (point A)) (V F)
       let answersAt := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
         ∀ A, level d R A → ∃ T, ∀ F, C F → F A → agreeable L F T
       let misses := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
         ∃ T, ∀ F, C F → ¬ finds d R F → agreeable L F T
       let apartOff := fun d R L =>
         ∀ A, level d R A → ∀ T, agreeable L off T → ¬ agreeable L (point A) T
       let apartPoints := fun d R L =>
         ∀ A B, level d R A → level d R B → ∀ T,
           agreeable L (point A) T → agreeable L (point B) T → equal A B
       let rowLaw := fun d R C W Y i j J p =>
         ∀ h, rc_count Q e o h →
           (delivers C J h (returnRow W Y i j) ↔ ¬ ro_less Q e o h p) ∧
           (delivers C J h (exactRow d R W Y i j) ↔ ¬ ro_less Q e o h d) ∧
           (delivers C J h (returnBit d R) ↔ ¬ ro_less Q e o h d)
       let soluble := fun d R (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
         ∀ F, binary d R F → ∃ T, ∀ G, binary d R G → sameOn d R F G → agreeable L G T
       let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
         U e e ↔ B F
       let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
         level m S T ∧ (finds m S (V F) → V F T)
       let verification := fun C J h m S
           (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
         ∀ T, level m S T → delivers C J h (markedBit (fun F => V F T))
       let construction := fun C J h m S V => delivers C J h (candidate m S V)
       let decision := fun C J h m S V => delivers C J h (markedBit (fun F => finds m S (V F)))
       let tasks := fun t d R
           (P : X → (X → X → Prop) → (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop) =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V → P m S V
       let identityTask := fun (F : (X → X → Prop) → Prop) => F
       let extraTask := fun d R A F B => equal A B ∨ ¬ finds d R F
       let verificationLaw := fun t d R C J p =>
         ∀ h, rc_count Q e o h →
           (tasks t d R (fun m S V => verification C J h m S V → construction C J h m S V) ↔
              SameRow Q h o ∨ ¬ ro_less Q e o h p) ∧
           (tasks t d R (fun m S V => verification C J h m S V → decision C J h m S V) ↔
              SameRow Q h o ∨ ¬ ro_less Q e o h d)
       let comparisonLaw := fun t d R C J =>
         ∀ h, rc_count Q e o h →
           (tasks t d R (fun m S V => construction C J h m S V → verification C J h m S V) ↔
             ¬ ro_less Q e o h d) ∧
           (tasks t d R (fun m S V => construction C J h m S V ↔ verification C J h m S V) ↔
             ¬ ro_less Q e o h d)
       let inquiryLaw := fun t d R C W Y i j J p =>
         readsParents d R C J ∧ (∀ h, rc_count Q e o h → ∀ L, delivers C J h L ↔ plan d R C h L) ∧
         rowLaw d R C W Y i j J p ∧ verificationLaw t d R C J p ∧ comparisonLaw t d R C J
       let allTests := fun d R B =>
         ∃ W Y i j, takes d R (oneSource d R) W ∧ takes d R (oneSource d R) Y ∧
           productAt d R (oneSource d R) W Y i j ∧ (rowTests W Y i j B ∨ cellTests W Y B)
       let contactCheck := fun d R m S V h => verification (oneSource d R) (allTests d R) h m S V
       let contactMake := fun d R m S V h => construction (oneSource d R) (allTests d R) h m S V
       let contactDecide := fun d R m S V h => decision (oneSource d R) (allTests d R) h m S V
       let contactBase := fun d R =>
         basic d R (oneSource d R) ∧ (∀ F, oneSource d R F → binary d R F) ∧
         (∀ F, oneSource d R F → sparse d R F) ∧ readsParents d R (oneSource d R) (allTests d R)
       let atScale := fun t L P H => ∃ B, generated L B ∧ works t P (byDepth H) B
       let passesTo := fun t L H K => ∀ P, atScale t L P H → atScale t L P K
       let contactSame := fun t L =>
         ∀ P, atScale t L P contactMake ↔ atScale t L P contactCheck
       let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
       let contactSize := fun t R n r =>
         ∃ d, rpow_at Q e o t n d ∧ width t (injects (contactRecords d R)) r
       let exceeds := fun t R (B : X → X → X → Prop) =>
         ∃ n d p j, rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
           IntrinsicSum Q n e j ∧ contactSize t R n j ∧
           legal d R d R identityTask ∧ contactCheck d R d R identityTask e ∧
           ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h →
             ro_less Q e o k p ∧ ¬ contactMake d R d R identityTask k ∧
               ¬ contactDecide d R d R identityTask k
       let productTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
         ∃ W j, Contact.A Q e j ∧ takes d R (oneSource d R) W ∧
           takes d R (oneSource d R) (fun F => flip (W F)) ∧
           ∀ F, oneSource d R F → (diag (W F) e j ↔ B F) ∧ (diag (flip (W F)) e j ↔ B F)
       let productCheck := fun d R m S V h => verification (oneSource d R) (productTests d R) h m S V
       let productMake := fun d R m S V h => construction (oneSource d R) (productTests d R) h m S V
       let productDecide := fun d R m S V h => decision (oneSource d R) (productTests d R) h m S V
       let triangle := fun x y z => Q x y ∧ Q x z ∧ Q y z ∧
         ¬ SameRow Q x y ∧ ¬ SameRow Q x z ∧ ¬ SameRow Q y z
       let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
       let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
         ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
       let observes := fun d R (J : (X → X → Prop) → X → X → Prop) i j
           (B : ((X → X → Prop) → Prop) → Prop) =>
         ∀ F T, appears d R F T → (J T i j ↔ B F)
       let sourceTests := fun t d R B =>
         ∃ h j, rc_count Q e o h ∧ Contact.A Q e j ∧ observes d R (atStage t h) e j B
       let reading := fun t d R i B =>
         ∃ j, Contact.A Q e j ∧ observes d R (atStage t i) e j B
       let downward := fun t d R h V =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
           (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → reading t d R i B →
             P i Y → P i Z →
             (∀ F, oneSource d R F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
             P j W) → P h V
       let returnsFrom := fun t d R h L =>
         ∃ V, downward t d R h V ∧ ∀ F, oneSource d R F → agreeable L F (V F)
       let labelsHere := fun d R L =>
         ∀ F, oneSource d R F → ∃ T, ∀ G, oneSource d R G → sameOn d R F G → agreeable L G T
       let settles := fun d R (J : (X → X → Prop) → X → X → Prop) i j =>
         ∀ U V, named U → named V → (J U i j ↔ J V i j) → (level d R U ↔ level d R V)
       let sourceCheck := fun t d R m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) h =>
         ∀ T, level m S T → returnsFrom t d R h (markedBit (fun F => V F T))
       let sourceMake := fun t d R m S V h => returnsFrom t d R h (candidate m S V)
       let sourceDecide := fun t d R m S V h => returnsFrom t d R h (markedBit (fun F => finds m S (V F)))
       let poolTerm := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           P (raw d R) → (∀ S, named S → P (fun _ => S)) →
           (∀ U, P U → P (fun F => flip (U F))) →
           (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
       let poolImage := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∃ lift, (∀ A, level d R A → SameViews Q (lift A)) ∧
           (∀ A B, level d R A → level d R B → equal (lift A) (lift B) → equal A B) ∧
           ∀ F, equal (W F) (stream d R lift F)) ∧
         ∀ i j, ∃ x y, ∀ F, W F i j ↔ raw d R F x y
       let onlySingle := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F i j, W F i j → sparse d R F ∧ finds d R F
       let fixedLive := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
         ∃ S, SameViews Q S ∧ ∀ F, equal (W F) S
       let poolForm := fun d R W => fixedLive W ∨ poolImage d R W ∨ onlySingle d R W
       let rightRow := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
         ∀ F i j, W F i j → ∃ k, Q i k
       let poolTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W i j, poolTerm d R W ∧ ∀ F, binary d R F → (W F i j ↔ B F)
       let splits := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         (B off ∨ ¬ B off) ∧
         ((∃ A, level d R A ∧ ∀ F, binary d R F → ¬ F A → (B off ↔ B F)) ∨
           ∀ F, binary d R F → ¬ sparse d R F → (B off ↔ B F))
       let guards := fun d R (C : ((X → X → Prop) → Prop) → Prop) h
           (V : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧ indexed k H ∧
           ((¬ ro_less Q e o h k ∧ ∀ F, C F → (∀ A, H A → ¬ F A) → equal (V off) (V F)) ∨
             (ro_less Q e o k h ∧ ∀ F, C F → (∀ A, H A → ¬ F A) →
               ¬ sparse d R F → equal (V off) (V F)))
       let poolBound := fun d R (C : ((X → X → Prop) → Prop) → Prop) h =>
         ¬ ro_less Q e o h d ∨ ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧
           rc_count Q e o k ∧ indexed k H ∧ ro_less Q e o k h ∧
           ∀ F, C F → (∀ A, H A → ¬ F A) → sparse d R F
       let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
       let bothChildren := fun m R F => raw m R (siblings F)
       let childTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ m W i j, IntrinsicSum Q d d m ∧ poolTerm m R W ∧
           ∀ F, binary d R F → (W (siblings F) i j ↔ B F)
       let parentCheck := fun d R m S V h => verification (oneSource d R) (poolTests d R) h m S V
       let parentMake := fun d R m S V h => construction (oneSource d R) (poolTests d R) h m S V
       let parentDecide := fun d R m S V h => decision (oneSource d R) (poolTests d R) h m S V
       let childCheck := fun d R m S V h => verification (oneSource d R) (childTests d R) h m S V
       let childMake := fun d R m S V h => construction (oneSource d R) (childTests d R) h m S V
       let childDecide := fun d R m S V h => decision (oneSource d R) (childTests d R) h m S V
       let mergedTables := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
       let memberSquare := fun T i j => ∃ U, SameViews Q U ∧ contact U T ∧ square U i j
       let respectsPools := fun H : (X → X → Prop) → X → X → Prop =>
         (∀ U, SameViews Q U → equal (H U) (square U)) ∧
         ∀ F, (∀ U, F U → SameViews Q U) → ∀ T, equal T (mergedTables F) →
           ∀ i j, H T i j ↔ ∃ U, F U ∧ H U i j
       let lowerMarks := fun (F : (X → X → Prop) → Prop) A => ∃ U, root A U ∧ F U
       let invariantMarks := fun m R (F : (X → X → Prop) → Prop) A =>
         ∀ U, level m R U → (F U ↔ F (ReadThrough Q U A))
       let memberSteps := fun (H : (X → X → Prop) → X → X → Prop) n J =>
         ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun T => T)) →
           (∀ i j K, rc_count Q e o i → IntrinsicSum Q i e j → P i K → P j (fun T => K (H T))) →
           P n J
       let sameKind := fun i j => Origin Q i ↔ Origin Q j
       let fixedSide := fun B : X → X → Prop =>
         (∀ i j, SameRow Q i j → ∀ k, B i k ↔ B j k) ∧ (∀ i j, ¬ move B i j) ∧
         ∀ i j k, Origin Q i → sameKind j k → (B i j ↔ B i k)
       let blocked := fun B => fixedSide B ∧ fixedSide (flip B) ∧ ∀ i j, B i j ∨ ¬ B i j
       let flat := fun S : X → X → Prop =>
         (∀ i j k l, sameKind i k → sameKind j l → (S i j ↔ S k l)) ∧ ∀ i j, S i j ∨ ¬ S i j
       let batch := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, C F → ¬ finds d R F) ∨ (∀ F, C F → finds d R F ∧ ¬ sparse d R F)
       let steady := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ C, batch d R C → ∃ S, (blocked S ∨ flat S) ∧ ∀ F, C F → equal (W F) S
       let matchForm := fun d R W => fixedLive W ∨ poolImage d R W ∨ steady d R W
       let kindBit := fun I : X → Prop =>
         (∀ i j, sameKind i j → (I i ↔ I j)) ∧ ∀ i, I i ∨ ¬ I i
       let matchTerm := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           P (raw d R) → (∀ S, named S → P (fun _ => S)) →
           P (fun _ => SameRow Q) → P (fun _ => Contact.A Q) →
           (∀ U, P U → P (fun F => flip (U F))) →
           (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
       let matchTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ m W i j, IntrinsicSum Q d d m ∧ matchTerm m R W ∧
           ∀ F, binary d R F → (W (siblings F) i j ↔ B F)
       let splitTests := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (J : (((X → X → Prop) → Prop) → Prop) → Prop) =>
         ∀ B, J B → (∀ F, C F → finds d R F → B F) ∨
           (∀ F, C F → finds d R F → ¬ B F) ∨
           ∃ A, level d R A ∧ ∀ F, C F → finds d R F → (B F ↔ F A)
       let portion := fun b S (F : (X → X → Prop) → Prop) U => level b S U ∧ F U
       let matchCheck := fun d R m S V h => verification (oneSource d R) (matchTests d R) h m S V
       let matchMake := fun d R m S V h => construction (oneSource d R) (matchTests d R) h m S V
       let matchDecide := fun d R m S V h => decision (oneSource d R) (matchTests d R) h m S V
       let unseen := fun d R h L =>
         ∃ H k T, binary d R H ∧ rc_count Q e o k ∧ indexed k H ∧
           (∀ b, ro_less Q e o h b → ro_less Q e o k b) ∧
           ∀ A, level d R A → ¬ H A → agreeable L (point A) T
       let halves := fun d R b S T => ∀ A, (level d R A ↔ level b S A ∨ level b T A) ∧
         ¬ (level b S A ∧ level b T A)
       let twiceNext := fun B => combinedBudget (combinedBudget B oneBudget) (combinedBudget B oneBudget)
       let gate := fun i j => Q i j ∨ Links K i j
       let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
       let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
       let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
         ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun U => U)) →
           (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
             P j (fun U => ReadThrough gate (A U) (A U))) → P h J
       let twinReading := fun d R i (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ m J x y, IntrinsicSum Q d d m ∧ twinSteps i J ∧
           ∀ F, oneSource d R F → (J (bothChildren m R F) x y ↔ B F)
       let twinTests := fun d R B => ∃ i, twinReading d R i B
       let twinDown := fun d R h V =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
           (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → twinReading d R i B →
             P i Y → P i Z →
             (∀ F, oneSource d R F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
             P j W) → P h V
       let twinRoute := fun d R h L =>
         ∃ V, twinDown d R h V ∧ ∀ F, oneSource d R F → agreeable L F (V F)
       let twinCheck := fun d R m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) h =>
         ∀ T, level m S T → twinRoute d R h (markedBit (fun F => V F T))
       let twinMake := fun d R m S V h => twinRoute d R h (candidate m S V)
       let twinDecide := fun d R m S V h => twinRoute d R h (markedBit (fun F => finds m S (V F)))
       let partMark := fun d R b F S => finds d R (portion b S F)
       let localTo := fun d R b A (B : ((X → X → Prop) → Prop) → Prop) =>
         ∀ F, oneSource d R F → B F → finds b A F
       let residue := fun b (H : (X → X → Prop) → Prop) (F : (X → X → Prop) → Prop) =>
         ∀ A, H A → ¬ finds b A F
       let throughStage := fun d R h B => ∃ i, within h i ∧ twinReading d R i B
       let stageCost := fun d R h k L => delivers (oneSource d R) (throughStage d R h) k L
       let stagedCheck := fun h d R m S V k => verification (oneSource d R) (throughStage d R h) k m S V
       let stagedMake := fun h d R m S V k => construction (oneSource d R) (throughStage d R h) k m S V
       let stagedDecide := fun h d R m S V k => decision (oneSource d R) (throughStage d R h) k m S V
       let allowedStage := fun t (C : X → X → Prop) d h =>
         (SameRow Q h o ∨ C d h) ∧ ∀ n, rpow_at Q e o t n d → within n h
       let usingStage := fun t C (H : X → X → (X → X → Prop) → X → (X → X → Prop) →
           (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → X → Prop) d R m S V k =>
         ∃ h, allowedStage t C d h ∧ H h d R m S V k
       let stageRoom := fun t C L =>
         ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d →
           ∃ k u j q h b, rc_count Q e o k ∧ rc_count Q e o u ∧ B n k u ∧
             allowedStage t C d h ∧ rpow_at Q e o t j q ∧ rpow_at Q e o t h b ∧
             IntrinsicSum Q j h n ∧ ¬ ro_less Q e o k q
       let stageSame := fun t C L => ∀ P,
         atScale t L P (usingStage t C stagedCheck) ↔ atScale t L P (usingStage t C stagedMake)
       let unitStage := fun t C (_ d : X) (U : X → X → Prop) (_ m : X) (S : X → X → Prop) V => usingStage t C stagedCheck d U m S V e
       let firstHalf := fun t d h => ∀ n j, rpow_at Q e o t n d → rc_count Q e o j →
         IntrinsicSum Q j h n → ¬ ro_less Q e o j h
       let everyStage := fun (_ _ : X) => Q e e
       let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
       let gateMatch := fun (B : X → X → Prop) i j z => (∀ k, B i k ↔ gate z k) ∧ B z j
       let gateStep := fun i j z => ∃ A B, represents A B ∧ gateMatch B i j z
       let gateWalk := fun h (W : X → X → X → Prop) =>
         ∀ P : X → (X → X → X → Prop) → Prop,
           (∀ k, SameRow Q k o → P k (fun i _ z => SameRow gate i z)) →
           (∀ k l (D : X → X → X → Prop), rc_count Q e o k → IntrinsicSum Q k e l → P k D →
             P l (fun i j z => ∃ x, gateStep i j x ∧ D x j z)) → P h W
       let endRows := fun d R (W : X → X → X → Prop) i j =>
         (∀ z, W i j z → ∃ A, level d R A ∧ atGate A z j) ∧
         (∀ A, level d R A → ∃ z, W i j z ∧ atGate A z j) ∧
         ∀ A U x y, W i j x → W i j y → atGate A x j → atGate U y j →
           (equal A U ↔ SameRow gate x y)
       let indexedGate := fun d (F : X → Prop) =>
         ∃ I : X → X → Prop,
           (∀ u, rc_count Q e o u → ro_less Q e o u d → ∃ x, I u x) ∧
           (∀ x, F x ↔ ∃ u, I u x) ∧
           ∀ u x, I u x → rc_count Q e o u ∧ ro_less Q e o u d ∧
             ∀ v y, I v y → (SameRow Q u v ↔ SameRow gate x y)
       let gateNames := fun (W : X → X → X → Prop) i j (T : X → X → Prop) =>
         ∃ z, W i j z ∧ ∀ x y, T x y ↔ gate z x
       let rawSlots := fun k (H : X → X → X → Prop) =>
         (∀ u, rc_count Q e o u → ro_less Q e o u k → ∃ x y, H u x y) ∧
         ∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
           ∀ A, atGate A x y → atGate A z l
       let rawHit := fun k (H : X → X → X → Prop) (B : X → X → Prop) =>
         ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y
       let quietAt := fun k H (J : (X → X → Prop) → X → X → Prop) i j =>
         ∀ A B, represents A B → ¬ rawHit k H B → ¬ J B i j
       let rawAgreement := fun k (H : X → X → X → Prop) (B T : X → X → Prop) =>
         ∀ u x y, rc_count Q e o u → ro_less Q e o u k → H u x y → (B x y ↔ T x y)
       let fixesCell := fun k H (J : (X → X → Prop) → X → X → Prop) i j B =>
         ∀ S T, represents S T → rawAgreement k H B T → (J B i j ↔ J T i j)
       let repBlank := fun (_ _ : X) => ¬ Q e e
       (∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          (∀ U, level c Q U → level b Q (ReadThrough Q U U) ∧
            (lastBit lift U ∨ ¬ lastBit lift U)) ∧
          ∀ U V, level c Q U → level c Q V →
            (equal U V ↔ equal (ReadThrough Q U U) (ReadThrough Q V V) ∧
              (lastBit lift U ↔ lastBit lift V))) ∧
       (∀ d, rc_count Q e o d → ∀ S, indexed d S →
          (∀ A U, S A → S U → equal A U ∨ ¬ equal A U) →
          ∀ B : (X → X → Prop) → ((X → X → Prop) → X → X → Prop) → Prop,
            (∀ A, S A → ∃ H, B A H) →
            (∀ A U H, S A → S U → equal A U → B A H → B U H) →
            (∀ A H (J : (X → X → Prop) → X → X → Prop), S A → B A H →
              (∀ T, equal (H T) (J T)) → B A J) →
            ∃ get : (X → X → Prop) → (X → X → Prop) → X → X → Prop,
              (∀ A, S A → B A (get A)) ∧
              ∀ A U, S A → S U → equal A U → ∀ T, equal (get A T) (get U T)) ∧
       (∀ name, tags name → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          (∀ U, level c Q U → level b Q (ReadThrough Q U U) ∧
            (mark name U ∨ ¬ mark name U)) ∧
          ∀ A, level b Q A → ∀ p : Prop, (p ∨ ¬ p) →
            level c Q (name A p) ∧ ∀ U, level c Q U →
              (equal (name A p) U ↔ equal A (ReadThrough Q U U) ∧ (p ↔ mark name U))) ∧
       (∀ name, tags name → ∀ b c a v z, rc_count Q e o c → IntrinsicSum Q c c v →
          rc_count Q e o a → IntrinsicSum Q a a z →
          ∀ pack left right, rectangle b c a pack left right →
            rectangle b v z (fun U V => name (pack U (square V)) (mark name V))
              (fun W => left (square W)) (fun W => name (right (square W)) (mark name W))) ∧
       (∀ t i b j c h a, IntrinsicSum Q e e t → rpow_at Q e o t i b → rpow_at Q e o t j c →
          IntrinsicSum Q i j h → rpow_at Q e o t h a →
            am_mul Q e o b c a ∧ ∃ pack left right, rectangle b c a pack left right ∧
              ∀ W, level a Q W → level c (left W) W) ∧
       (∀ b c a pack left right, rectangle b c a pack left right →
          (∀ U V A B, level b Q U → level c Q V → level b Q A → level c Q B →
            (equal (pack U V) (pack A B) ↔ equal U A ∧ equal V B)) ∧
          ∀ W Z, level a Q W → level a Q Z →
            (equal W Z ↔ equal (left W) (left Z) ∧ equal (right W) (right Z))) ∧
       (∀ d R m S V, legal d R m S V →
          ∀ b Y, fits d R b Y → visible d R Y → ∀ A, level b Q A →
            legal d R m S (restricted V Y A) ∧
            ∀ F, binary d R F →
              (finds m S (restricted V Y A F) ↔ equal A (Y F) ∧ finds m S (V F))) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → (∃ U, level m S U) →
          ∀ pick, rule m pick → ∀ V, legal d R m S V →
            ∀ t i b, IntrinsicSum Q e e t → rpow_at Q e o t i b →
              (hitsWithin d R m S V b ↔ via d R m S V b)) ∧
       (∀ d R, resolves d R → ∀ m S, (∃ U, level m S U) →
          ∀ b c Y Z, fits d R b Y → visible d R Y → fits d R c Z → visible d R Z →
          ∀ V, together d R m S V Y Z → ∀ A, level b Q A →
            shared d R m S (restricted V Y A) Z) ∧
       (∀ t i b, IntrinsicSum Q e e t → rpow_at Q e o t i b →
          ∀ d R m S V, legal d R m S V →
          ∀ (Y : (((X → X → Prop) → Prop) → X → X → Prop)) c,
            (∀ A, level b Q A → coversAt d R m S (restricted V Y A) c) →
            ∃ H : (X → X → Prop) → (X → X → Prop) → X → X → Prop,
              (∀ A, level b Q A → listing d R m S (restricted V Y A) c (H A)) ∧
              ∀ A U, level b Q A → level b Q U → equal A U → ∀ T, equal (H A T) (H U T)) ∧
       (∀ t i b, IntrinsicSum Q e e t → rpow_at Q e o t i b →
          ∀ d R m S V, legal d R m S V →
            ∀ Y, fits d R b Y → visible d R Y →
            ∀ c pick, rule c pick →
              (∀ A, level b Q A → coversAt d R m S (restricted V Y A) c) →
                after d R m S V Y c) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → (∃ U, level m S U) →
          ∀ pick, rule m pick → ∀ V, legal d R m S V →
            ∀ t i b j c, IntrinsicSum Q e e t → rpow_at Q e o t i b → rpow_at Q e o t j c →
              ∀ Y, fits d R b Y → visible d R Y →
                (after d R m S V Y c ↔ perValue d R m S V b Y c)) ∧
       (∀ b c a pack left right, rectangle b c a pack left right →
          ∀ d R m S V, joint d R m S V b c ↔ via d R m S V a) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → (∃ U, level m S U) →
          ∀ pick, rule m pick → ∀ V, legal d R m S V →
          ∀ t i b j c h a, IntrinsicSum Q e e t → rpow_at Q e o t i b → rpow_at Q e o t j c →
          IntrinsicSum Q i j h → rpow_at Q e o t h a →
              (joint d R m S V b c ↔ hitsWithin d R m S V a) ∧
              (hitsWithin d R m S V a ↔
                ∃ Y, fits d R b Y ∧ visible d R Y ∧ perValue d R m S V b Y c)) ∧
       (∀ b c, rc_count Q e o b → rc_count Q e o c → ¬ ro_less Q e o c b →
          indexed b (level b Q) → indexed c (level c Q) →
          ∀ d R Y, fits d R b Y →
            ∃ Z, fits d R c Z ∧ derives d R Y Z ∧ derives d R Z Y) ∧
       (∀ B : X → Prop, (∀ k, rc_count Q e o k → B k ∨ ¬ B k) →
          (∀ k h, rc_count Q e o k → rc_count Q e o h → ¬ ro_less Q e o h k → B k → B h) →
          ∀ m, rc_count Q e o m → B m →
            ∃ l, rc_count Q e o l ∧ ¬ ro_less Q e o m l ∧
              (∀ k, rc_count Q e o k → (B k ↔ ¬ ro_less Q e o k l)) ∧
              ∀ r, rc_count Q e o r → (∀ k, rc_count Q e o k → (B k ↔ ¬ ro_less Q e o k r)) →
                SameRow Q l r) ∧
       (∀ m S, rc_count Q e o m → indexed m (level m S) → ∀ H, binary m S H →
          ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o m k ∧
            indexed k (fun A => level m S A ∧ H A)) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → clear m S (hits d R m S V)) ∧
       (∀ t i b j c, IntrinsicSum Q e e t → rpow_at Q e o t i b → rpow_at Q e o t j c →
          ∀ d R m S V, serial d R m S V b c ↔ via d R m S V b ∧ via d R m S V c) ∧
       (∀ m S k, rc_count Q e o k → ∀ T, indexed k T → (∀ A, T A → level m S A) →
          binary m S (represented T) ∧ indexed k (fun A => level m S A ∧ represented T A)) ∧
       (∀ m S, rc_count Q e o m → indexed m (level m S) → ∀ b, rc_count Q e o b →
          clear m S (fun H => boundedSet m S H b)) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → rc_count Q e o m →
          indexed m (level m S) → resolves m S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
            ∀ b, rc_count Q e o b →
              (hitsWithin d R m S V b ↔ ∃ H, binary m S H ∧ hits d R m S V H ∧ boundedSet m S H b) ∧
              (hitsWithin d R m S V b ∨ ¬ hitsWithin d R m S V b)) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → rc_count Q e o m →
          indexed m (level m S) → resolves m S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
            ∃ l, minimum d R m S V l ∧ ¬ ro_less Q e o m l ∧
              (∃ T, (∀ A, T A → level m S A) ∧ indexed l T ∧
                ∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
              ∀ r, minimum d R m S V r → SameRow Q l r) ∧
       (∀ t l d z, IntrinsicSum Q e e t → rc_count Q e o l → rpow_at Q e o t d z →
          ¬ ro_less Q e o z l →
          ∃ r, depth t l r ∧ ¬ ro_less Q e o d r ∧ ∀ q, depth t l q → SameRow Q r q) ∧
       (∀ d R m S V Y, after d R m S V Y e ↔ shared d R m S V Y) ∧
       (∀ t b c, IntrinsicSum Q e e t → rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R Y, fits d R c Y → visible d R Y →
            ∃ Z, fits d R t Z ∧ visible d R Z ∧
              (∀ F G, binary d R F → binary d R G →
                (equal (Y F) (Y G) ↔ equal (across Y F) (across Y G) ∧ equal (Z F) (Z G))) ∧
              ∀ m S V, shared d R m S V Y → together d R m S V (across Y) Z) ∧
       (∀ t b z, IntrinsicSum Q e e t → rc_count Q e o b → IntrinsicSum Q b b z →
          ∀ d R Y, archive d R z Y →
            ¬ after d R z Q (pinned Y) (across Y) e ∧
            after d R z Q (pinned Y) (across Y) t ∧
            after d R z Q (withUnit Y) (across Y) e) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → (∃ U, level m S U) →
          ∀ pick, rule m pick → ∀ V, legal d R m S V →
            ∀ t l r, IntrinsicSum Q e e t → minimum d R m S V l → depth t l r →
              interfaces t d R m S V r) ∧
       (∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∃ Y, archive d R b Y) ∧
       (∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
            (∃ A, level m S A) ∧ ∀ V, legal d R m S V →
              ∃ l r, measured t d R m S V l r ∧
                ¬ ro_less Q e o m l ∧ ¬ ro_less Q e o z l ∧
                ¬ ro_less Q e o a r ∧ ¬ ro_less Q e o d r ∧
                ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧ indexed l T ∧
                  ∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
       (∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
            ∀ V, legal d R m S V → ∀ h l, rpow_at Q e o t h l → minimum d R m S V l →
              interfaces t d R m S V h) ∧
       (∀ t n d m z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → rpow_at Q e o t d z → ∀ R, SameViews Q R →
            legal d R m R (exclusions d R) ∧ minimum d R m R (exclusions d R) d ∧
              interfaces t d R m R (exclusions d R) n) ∧
       (∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∀ d R m S V, legal d R m S V →
            (suppliedVia d R m S V b ↔ ¬ SameRow Q h o ∨ constantAnswer d R m S V)) ∧
       (∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ V, legal d R z Q V → interfaces t d R z Q V d →
            ∀ h b, rpow_at Q e o t h b →
              (transfers t d R b ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧ rc_count Q e o e ∧
          (∀ i j, rc_count Q e o i → rc_count Q e o j → ∃ b c h a,
            rpow_at Q e o t i b ∧ rpow_at Q e o t j c ∧
            IntrinsicSum Q i j h ∧ rpow_at Q e o t h a ∧ am_mul Q e o b c a ∧
            ∃ pack left right, rectangle b c a pack left right ∧
              ∀ W, level a Q W → level c (left W) W) ∧
          ∀ n, rc_count Q e o n → ∃ d m z, rpow_at Q e o t n d ∧
            IntrinsicSum Q d d m ∧ rpow_at Q e o t d z ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (legal d R m R (exclusions d R) ∧ suppliedVia d R m R (exclusions d R) t ∧
                minimum d R m R (exclusions d R) d ∧ interfaces t d R m R (exclusions d R) n) ∧
              (∃ Y, archive d R z Y ∧ legal d R z Q (pinned Y) ∧
                suppliedVia d R z Q (pinned Y) t ∧ minimum d R z Q (pinned Y) z ∧
                interfaces t d R z Q (pinned Y) d ∧
                ¬ after d R z Q (pinned Y) (across Y) e ∧
                after d R z Q (pinned Y) (across Y) t ∧
                after d R z Q (withUnit Y) (across Y) e) ∧
              (∀ h, rc_count Q e o h → ∃ b, rpow_at Q e o t h b ∧
                (transfers t d R b ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d)) ∧
              ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ ∀ S, SameViews Q S →
              (∃ A, level m S A) ∧ ∀ V, legal d R m S V →
                (∀ h b, rpow_at Q e o t h b →
                  (suppliedVia d R m S V b ↔ ¬ SameRow Q h o ∨ constantAnswer d R m S V)) ∧
                ∃ l r, measured t d R m S V l r ∧
                  ¬ ro_less Q e o m l ∧ ¬ ro_less Q e o z l ∧
                  ¬ ro_less Q e o a r ∧ ¬ ro_less Q e o d r ∧
                  ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧ indexed l T ∧
                    ∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
       (∀ i j k r s, rc_count Q e o i → rc_count Q e o j → rc_count Q e o k →
          IntrinsicSum Q i j r → IntrinsicSum Q i k s →
          (ro_less Q e o k j ↔ ro_less Q e o s r)) ∧
       (∀ b c a pack left right, rectangle b c a pack left right →
          ∀ d R m S V Y, fits d R a Y → visible d R Y → shared d R m S V Y →
            (fits d R b (fun F => left (Y F)) ∧ visible d R (fun F => left (Y F))) ∧
            (fits d R c (fun F => right (Y F)) ∧ visible d R (fun F => right (Y F))) ∧
            together d R m S V (fun F => left (Y F)) (fun F => right (Y F))) ∧
       (∀ t i b j c r, IntrinsicSum Q e e t → rpow_at Q e o t i b →
          rpow_at Q e o t j c → IntrinsicSum Q i j r →
          ∀ d R m S V, interfaces t d R m S V r → ∀ Y, fits d R b Y → visible d R Y →
            after d R m S V Y c → loss t d R m S V Y j) ∧
       (∀ t r a, IntrinsicSum Q e e t → rpow_at Q e o t r a →
          ∀ d R m S V, interfaces t d R m S V r → ∀ Y,
            fits d R a Y → visible d R Y → shared d R m S V Y →
              (after d R m S V (across Y) e ↔ SameRow Q r o) ∧
              after d R m S V (across Y) t) ∧
       (∀ t d R m S V r, IntrinsicSum Q e e t → rc_count Q e o r →
          interfaces t d R m S V r → optimalCuts t d R m S V r) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ n, rc_count Q e o n →
          ∃ d m z, rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧ rpow_at Q e o t d z ∧
            level d Q Q ∧ ∀ R, SameViews Q R →
              (legal d R m R (exclusions d R) ∧ optimalCuts t d R m R (exclusions d R) n) ∧
              (∃ Y, archive d R z Y ∧ legal d R z Q (pinned Y) ∧
                optimalCuts t d R z Q (pinned Y) d) ∧
              ∀ a, rc_count Q e o a → ∃ u, rpow_at Q e o t a u ∧ ∀ S, SameViews Q S →
                (∃ A, level u S A) ∧ ∀ V, legal d R u S V →
                  ∃ l r, measured t d R u S V l r ∧ optimalCuts t d R u S V r) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → rc_count Q e o m →
          indexed m (level m S) → resolves m S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → ∀ b,
          ∀ choose, rule b choose → ∀ Y, fits d R b Y → visible d R Y →
          ∀ c, rc_count Q e o c →
            (perValue d R m S V b Y c ∨ ¬ perValue d R m S V b Y c)) ∧
       (∀ b c a pack left right, rectangle b c a pack left right →
          ∀ d R m S V l Y Z, fits d R l Z → after d R l Q (pinned Z) Y b →
            after d R m S V Z c → after d R m S V Y a) ∧
       (∀ t b c, IntrinsicSum Q e e t → rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R Y, fits d R c Y → visible d R Y →
            fits d R b (squareOf Y) ∧ visible d R (squareOf Y) ∧
            after d R c Q (pinned Y) (squareOf Y) t ∧
            ∀ m S V a, (after d R m S V (across Y) a ↔ after d R m S V (squareOf Y) a) ∧
              (after d R m S V (squareOf Y) a → after d R m S V Y a)) ∧
       (∀ t d R m S V r, IntrinsicSum Q e e t → rc_count Q e o r →
          interfaces t d R m S V r → ∀ i b, rpow_at Q e o t i b →
          ∀ Y, fits d R b Y → visible d R Y →
          (∀ c, rc_count Q e o c → perValue d R m S V b Y c ∨ ¬ perValue d R m S V b Y c) →
            ∃ j, remaining t d R m S V Y j ∧ ¬ ro_less Q e o r j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ R, SameViews Q R →
          ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
            ∃ l r, measured t d R m S V l r ∧ ∀ Y, available t d R Y →
              ∃ j, remaining t d R m S V Y j ∧ ¬ ro_less Q e o r j) ∧
       (∀ t j m, IntrinsicSum Q e e t → rpow_at Q e o t j m →
          ∀ d R Z, fits d R m Z → visible d R Z →
            legal d R m Q (pinned Z) ∧ after d R m Q (pinned Z) Z e) ∧
       (∀ t i b, IntrinsicSum Q e e t → rpow_at Q e o t i b →
          ∀ d R Y j m, rpow_at Q e o t j m → ∀ Z, fits d R m Z → visible d R Z →
            (replaces t d R Y Z i ↔ after d R m Q (pinned Z) Y b)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R m S V Y Z W i j h,
          rc_count Q e o j → IntrinsicSum Q i j h →
          offsets t d R m S V Y Z i → offsets t d R m S V Z W j →
            offsets t d R m S V Y W h) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R Y Z i,
          (chain (replaces t d R) Y Z i ↔ rc_count Q e o i ∧ replaces t d R Y Z i) ∧
          ∀ m S V, (chain (offsets t d R m S V) Y Z i ↔
            rc_count Q e o i ∧ offsets t d R m S V Y Z i)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R m S V Y, available t d R Y →
          ∀ i b, rpow_at Q e o t i b → after d R m S V Y b →
            reaches t d R m S V Y (replaces t d R) i) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R m S V Y, available t d R Y →
          ∀ a, rpow_at Q e o t a m → SameViews Q S → legal d R m S V →
          ∀ i b, rpow_at Q e o t i b →
            (reaches t d R m S V Y (offsets t d R m S V) i ↔ after d R m S V Y b) ∧
            (reaches t d R m S V Y (replaces t d R) i ↔ after d R m S V Y b)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R m S V Y, available t d R Y →
          ∀ a, rpow_at Q e o t a m → SameViews Q S → legal d R m S V →
          ∀ j, remaining t d R m S V Y j → outcome t d R m S V Y j) ∧
       (∀ t b c, IntrinsicSum Q e e t → rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R Y, fits d R c Y → visible d R Y → ∀ m S V i j,
            remaining t d R m S V Y i → remaining t d R m S V (squareOf Y) j →
              remaining t d R m S V (across Y) j ∧
                (SameRow Q i j ∨ IntrinsicSum Q i e j)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R m S V r, rc_count Q e o r →
          interfaces t d R m S V r →
            available t d R (fun _ => Q) ∧ remaining t d R m S V (fun _ => Q) r) ∧
       (∀ t d z, IntrinsicSum Q e e t → rpow_at Q e o t d z →
          ∀ R M, archive d R z M → ∀ Y j, remaining t d R z Q (pinned M) Y j →
          ∀ i b, rpow_at Q e o t i b →
            (universalAt t d R Y b ↔ SameRow Q i o ∨ ¬ ro_less Q e o i j)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ n, rc_count Q e o n →
          ∃ d z, rpow_at Q e o t n d ∧ rpow_at Q e o t d z ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (∃ M, archive d R z M ∧ legal d R z Q (pinned M) ∧
                outcome t d R z Q (pinned M) (fun _ => Q) d ∧
                ∀ Y, available t d R Y → ∃ j, outcome t d R z Q (pinned M) Y j ∧
                  ∀ i b, rpow_at Q e o t i b →
                    (universalAt t d R Y b ↔ SameRow Q i o ∨ ¬ ro_less Q e o i j)) ∧
              ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ ∀ S, SameViews Q S →
                (∃ U, level m S U) ∧ ∀ V, legal d R m S V → ∃ l r,
                  measured t d R m S V l r ∧ outcome t d R m S V (fun _ => Q) r ∧
                  (∀ Y, available t d R Y → ∃ j,
                    outcome t d R m S V Y j ∧ ¬ ro_less Q e o r j) ∧
                  ∀ k, rc_count Q e o k → ∃ b c, rpow_at Q e o t k b ∧ IntrinsicSum Q b b c ∧
                    ∀ Y, fits d R c Y → visible d R Y → ∃ i j,
                      outcome t d R m S V Y i ∧ outcome t d R m S V (squareOf Y) j ∧
                      remaining t d R m S V (across Y) j ∧
                        (SameRow Q i j ∨ IntrinsicSum Q i e j)) ∧
       (∀ k h C L Y, flexible k h C L Y →
          ∀ (D : ((X → X → Prop) → Prop) → Prop)
              (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)),
            (∀ F, D F → C F) → (∀ A, L A → S A) → flexible k h D S Y) ∧
       (∀ k h C L Y, flexible k h C L Y →
          ∀ l j W, flexible l j C L W →
          ∀ get : (X → X → Prop) → (X → X → Prop) → X → X → Prop,
            (∀ A B U V, equal A B → equal U V → equal (get A U) (get B V)) →
            ∀ x y, IntrinsicSum Q k l x → IntrinsicSum Q h j y →
              flexible x y C L (fun F => get (Y F) (W F))) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ h b, rpow_at Q e o t h b →
          ∀ W, fits d R b W → visible d R W →
            ∃ k Y, IntrinsicSum Q h p k ∧ pathAt d R k h Y ∧ agrees d R Y W) ∧
       (∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∀ d R m S V Y k W, pathAt d R k h W → together d R m S V Y W →
            ∃ Z, pathAt d R k h Z ∧ fits d R b Z ∧ visible d R Z ∧ together d R m S V Y Z) ∧
       (∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ m S, (∃ A, level m S A) → ∀ V, legal d R m S V →
            ∀ b Y, fits d R b Y → visible d R Y →
              ∀ h c k, rpow_at Q e o t h c → IntrinsicSum Q h p k →
                (perValue d R m S V b Y c ↔
                  ∀ A, level b Q A → solvesAt d R m S k h (restricted V Y A))) ∧
       (∀ b c a pack left right, rectangle b c a pack left right →
          ∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → ∀ Y Z, fits d R b Y → visible d R Y →
            fits d R c Z → visible d R Z → together d R m S V Y Z →
            ∃ get, coherent get ∧ serves d R m S V (fun F => get (pack (Y F) (Z F)))) ∧
       (∀ b c a pack left right, rectangle b c a pack left right →
          ∀ get, coherent get → ∃ H, respects H ∧
            ∀ A B, level b Q A → level c Q B → equal (H A B) (get (pack A B))) ∧
       (∀ d R m S V, legal d R m S V → ∀ W U, serves d R m S V W →
          agrees d R W U → serves d R m S V U) ∧
       (∀ d R m S V, legal d R m S V → ∀ Y k h W, pathAt d R k h W →
          ∀ H, respects H → serves d R m S V (fun F => H (Y F) (W F)) →
          ∀ l q T, pathAt d R l q T → agrees d R T Y → ∀ x y,
            IntrinsicSum Q l k x → IntrinsicSum Q q h y → solvesAt d R m S x y V) ∧
       (∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
          ∀ V, legal d R m S V → ∀ i b Y, rpow_at Q e o t i b → fits d R b Y → visible d R Y →
          ∀ h c W, rpow_at Q e o t h c → fits d R c W → visible d R W →
            (together d R m S V Y W ↔ directAnswer d R m S V Y W)) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ m S V, legal d R m S V →
          ∀ b c s u, rpow_at Q e o t s u → ∀ pack left right,
            rectangle b c u pack left right → ∀ Y W, fits d R b Y → visible d R Y →
              fits d R c W → visible d R W → ∀ get, coherent get →
                serves d R m S V (fun F => get (pack (Y F) (W F))) →
                combined d R m S V Y W p s) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
          ∀ V, legal d R m S V → ∀ i b Y, rpow_at Q e o t i b → fits d R b Y → visible d R Y →
          ∀ k h c v s, rpow_at Q e o t h c → IntrinsicSum Q c c v → IntrinsicSum Q i h s →
            (follows d R m S V Y k h ↔ built d R m S V Y k h c v p s)) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ m S V Y h c k, rpow_at Q e o t h c → IntrinsicSum Q h p k →
            (after d R m S V Y c ↔ follows d R m S V Y k h) ∧
            ((∃ l, follows d R m S V Y l h) ↔ after d R m S V Y c)) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
          (∃ A, level m S A) → ∀ V, legal d R m S V → ∀ r, interfaces t d R m S V r →
          ∀ i b Y j, rpow_at Q e o t i b → fits d R b Y → visible d R Y →
            remaining t d R m S V Y j → ∀ k h c v s, rpow_at Q e o t h c →
              IntrinsicSum Q h p k → IntrinsicSum Q c c v → IntrinsicSum Q i h s →
              comparison d R m S V Y j b k h c v p s) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ n, rc_count Q e o n →
          ∃ d p z, rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            rpow_at Q e o t d z ∧ ∀ R, SameViews Q R →
              ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ ∀ S, SameViews Q S →
                (∃ U, level m S U) ∧ ∀ V, legal d R m S V → ∃ l r,
                  measured t d R m S V l r ∧ remaining t d R m S V (fun _ => Q) r ∧
                  ∀ i, rc_count Q e o i → ∃ b, rpow_at Q e o t i b ∧
                    ∀ Y, fits d R b Y → visible d R Y →
                      (∃ q T, IntrinsicSum Q i p q ∧ pathAt d R q i T ∧ agrees d R T Y) ∧
                      (∀ h c W, rpow_at Q e o t h c → fits d R c W → visible d R W →
                        (together d R m S V Y W ↔ directAnswer d R m S V Y W)) ∧
                      ∃ j, remaining t d R m S V Y j ∧ ¬ ro_less Q e o r j ∧
                        (∀ h, rc_count Q e o h → ∃ k c v s, rpow_at Q e o t h c ∧
                          IntrinsicSum Q h p k ∧ IntrinsicSum Q c c v ∧ IntrinsicSum Q i h s ∧
                          comparison d R m S V Y j b k h c v p s) ∧
                        ∃ k c v s x, rpow_at Q e o t j c ∧ IntrinsicSum Q j p k ∧
                          IntrinsicSum Q c c v ∧ IntrinsicSum Q i j s ∧ IntrinsicSum Q s p x ∧
                          built d R m S V Y k j c v p s ∧ ¬ ro_less Q e o s r ∧
                          solvesAt d R m S x s V) ∧
       (∀ t, IntrinsicSum Q e e t →
          ∃ choose : X → (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop,
            ∀ n d, rpow_at Q e o t n d → rule d (choose n)) ∧
       (∀ b m S, rc_count Q e o b → ∀ D, indexed b D →
          ∀ H : (X → X → Prop) → X → X → Prop,
            (∀ A B, D A → D B → equal A B → equal (H A) (H B)) →
            (∀ A, D A → level m S (H A)) →
            ∃ T, binary m S T ∧ (∀ B, T B → level m S B) ∧ (∀ A, D A → T (H A)) ∧
              ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T) ∧
       (∀ d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U B,
          legal d R m S V → level d R A → level m S U → level m S B →
          (∀ F, binary d R F → F A → V F U) →
          (∀ F, binary d R F → ¬ F A → V F B) →
          solvesAt d R m S e e V) ∧
       (∀ d R m S V, singleAt d R m S V → ∀ A, level d R A → ∀ U, level m S U →
          (upAt d R m S V A U ↔ V (fun _ => Q e e) U ∧ V (equal A) U) ∧
          (downAt d R m S V A U ↔ V (fun _ => ¬ Q e e) U ∧ V (fun B => ¬ equal A B) U)) ∧
       (∀ d R m S V, legal d R m S V → singleAt d R m S V → ∀ A, level d R A →
          binary m S (upAt d R m S V A) ∧ binary m S (downAt d R m S V A) ∧
            binary m S (side d R m S V A)) ∧
       (∀ d R m S V A B, equal A B →
            (∀ U, upAt d R m S V A U ↔ upAt d R m S V B U) ∧
            (∀ U, downAt d R m S V A U ↔ downAt d R m S V B U) ∧
            (∀ U, side d R m S V A U ↔ side d R m S V B U) ∧
            (doubleAt d R m S V A ↔ doubleAt d R m S V B)) ∧
       (∀ d R, SameViews Q R → ∀ take, rule d take → ∀ m S, SameViews Q S →
          ∀ pick, rule m pick → ∀ V, legal d R m S V → singleAt d R m S V →
            binary d R (doubleAt d R m S V) ∧
            (doubleAt d R m S V (take R (doubleAt d R m S V)) ∨ ¬ finds d R (doubleAt d R m S V))) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → singleAt d R m S V → ¬ finds d R (doubleAt d R m S V) →
          let H := chosen d R m S V pick
          (∀ A B, level d R A → level d R B → equal A B → equal (H A) (H B)) ∧
          (∀ A, level d R A → level m S (H A)) ∧
          ∀ F, binary d R F → finds m S (V F) → ∃ A, level d R A ∧ V F (H A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ take, rule d take → ∀ m S, SameViews Q S →
            ∀ pick, rule m pick → ∀ V, legal d R m S V → checksGiven d R m S e e V →
              (doubleAt d R m S V (take R (doubleAt d R m S V)) ∧ solvesAt d R m S e e V) ∨
              (¬ finds d R (doubleAt d R m S V) ∧ covered d R m S V (chosen d R m S V pick) ∧
                hitsWithin d R m S V d)) ∧
       (∀ d R m S V i j B,
            (room B i j → checksGiven d R m S i j V → checkIn d R m S V B) ∧
            (room B i j → solvesAt d R m S i j V → solveIn d R m S V B) ∧
            ((∀ k h, solvesAt d R m S k h V → ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j) →
              solveIn d R m S V B → room B i j)) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → ¬ SameRow Q n o →
          ∀ R, SameViews Q R → ∀ take, rule d take → ∀ m S, SameViews Q S →
            ∀ pick, rule m pick → ∀ V, legal d R m S V → checksGiven d R m S e e V →
              solvesAt d R m S p n V) ∧
       (∀ lift, orients lift → ∀ b d, rc_count Q e o b → IntrinsicSum Q b b d →
          ∃ g h, parentTests d Q b g ∧ parentTests b Q d h ∧
            ∀ F, binary b Q F → sameOn b Q (g (h F)) F) ∧
       (∀ b d g h, parentTests d Q b g → parentTests b Q d h →
          (∀ F, binary b Q F → sameOn b Q (g (h F)) F) →
          ∀ m S V, legal b Q m S V →
            let W := fun F => V (g F)
            legal d Q m S W ∧
            (∀ k q, checksGiven b Q m S k q V → checksGiven d Q m S k q W) ∧
            ∀ k q, solvesAt d Q m S k q W → solvesAt b Q m S k q V) ∧
       (∀ t n d p m z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → prices n d p m R → ∃ V, pattern d R z V) ∧
       (∀ lift, orients lift → ∀ b d, rc_count Q e o b → IntrinsicSum Q b b d →
          ∀ z V, pattern b Q z V →
            ∃ W, legal d Q z Q W ∧ checksGiven d Q z Q b e W ∧
              ∀ k h, solvesAt d Q z Q k h W → ¬ ro_less Q e o k b ∧ ¬ ro_less Q e o h b) ∧
       (∀ b d, SameRow Q b d → ∀ R k h,
          completeAt b R k h → completeAt d R k h) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R → ∀ B,
            (allAt t d R B ↔ room B d d)) ∧
       (∀ t n d p m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → prices n d p m R → ∀ choose, selects t choose →
          ∀ B, (fromOne t d R B → room B p n) ∧
            (¬ SameRow Q n o → room B p n → fromOne t d R B)) ∧
       (∀ (B : X → X → X → Prop) n b d, rc_count Q e o b → IntrinsicSum Q b b d →
          room (B n) b b → room (combinedBudget B B n) d d) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ B, accommodates t oneBudget B →
            (∀ n d, rpow_at Q e o t n d → fromOne t d Q (B n)) ∧
            (∀ n d p m, rpow_at Q e o t n d → rc_count Q e o p → IntrinsicSum Q p e d →
              IntrinsicSum Q d d m → prices n d p m Q → room (B n) p n) ∧
            ∀ n, rc_count Q e o n → room (B n) e e) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ B C, accommodates t oneBudget B → accommodates t B C →
            enough t (combinedBudget C C)) ∧
       (∀ t L, passesFamilies t L ↔ acrossLevels t L) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose → ∀ L,
          (passesFamilies t L ↔ completeScale t L) ∧
          (completeScale t L ↔ allFamilies t L) ∧
          (passesFamilies t L ↔ ∃ B C, generated L B ∧ generated L C ∧
            accommodates t oneBudget B ∧ accommodates t B C)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          (∀ B, generated small B → ∃ c, rc_count Q e o c ∧
            (∀ n k h, B n k h → SameRow Q h c) ∧
            ∃ n d p m, IntrinsicSum Q c e n ∧ rpow_at Q e o t n d ∧
              rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
              legal d Q m Q (exclusions d Q) ∧ checksGiven d Q m Q e e (exclusions d Q) ∧
              ¬ solveIn d Q m Q (exclusions d Q) (B n)) ∧ ¬ passesFamilies t small) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose → ∀ L,
          (completeScale t L → ∃ B, generated L B ∧
            ∀ P, works t P solveIn B ∧ works t P checkIn B) ∧
          (sameFamilies t L ↔ passesFamilies t L) ∧ (sameFamilies t L ↔ completeScale t L)) ∧
       (∃ t choose, IntrinsicSum Q e e t ∧ selects t choose ∧ rates t ∧
          (∀ n, rc_count Q e o n → ∃ d p m, rpow_at Q e o t n d ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
            ∀ R, SameViews Q R → prices n d p m R ∧
              (∀ B, ¬ SameRow Q n o → (fromOne t d R B ↔ room B p n)) ∧
              (∀ B, allAt t d R B ↔ room B d d) ∧
              ∀ a l, rpow_at Q e o t a l → ∀ S, SameViews Q S → ∀ V, legal d R l S V →
                checksGiven d R l S e e V →
                  (doubleAt d R l S V (choose n R (doubleAt d R l S V)) ∧ solvesAt d R l S e e V) ∨
                  (¬ finds d R (doubleAt d R l S V) ∧ covered d R l S V (chosen d R l S V (choose a)) ∧
                    hitsWithin d R l S V d)) ∧
          (∀ L, (passesFamilies t L ↔ completeScale t L) ∧
            (completeScale t L ↔ allFamilies t L) ∧
            (passesFamilies t L ↔ ∃ B C, generated L B ∧ generated L C ∧
              accommodates t oneBudget B ∧ accommodates t B C)) ∧
          (∀ L, (sameFamilies t L ↔ completeScale t L) ∧
            (sameFamilies t L → ∃ B, generated L B ∧ ∀ P, works t P solveIn B ∧ works t P checkIn B)) ∧
          ¬ sameFamilies t small ∧ sameFamilies t (whole t)) ∧
       (∀ t n d h b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t h b →
          ∀ T, indexed d T → (injects T b ↔ ¬ ro_less Q e o h n)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t →
          ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
            ∀ k h, rc_count Q e o k → rc_count Q e o h →
              (completeAt d R k h ↔ ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ro_less Q e o n d) ∧
       (∀ d m i j k, rc_count Q e o d → ¬ SameRow Q d o → am_mul Q e o d d m →
          within d i → within d j → am_mul Q e o i j k → rc_count Q e o k →
          ¬ ro_less Q e o m k) ∧
       (∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ h b, rpow_at Q e o t h b →
            (lossless d R b ↔ injects (level z Q) b) ∧
            (lossless d R b ↔ ¬ ro_less Q e o h d)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ test i, width t test i →
          ∀ j, width t test j ↔ SameRow Q j i) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ r,
            (parentSize t R n r ↔ SameRow Q r n) ∧ (inputSize t R n r ↔ SameRow Q r d)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n j, rc_count Q e o n → IntrinsicSum Q n e j →
          ∀ R, SameViews Q R → ∀ a b i l,
            parentSize t R n a → parentSize t R j b → inputSize t R n i → inputSize t R j l →
              IntrinsicSum Q a e b ∧ IntrinsicSum Q i i l) ∧
       (∀ t, IntrinsicSum Q e e t → rates t →
          (∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
            ∀ k h, rc_count Q e o k → rc_count Q e o h →
              (laterAt d R k h ↔ completeAt d R k h) ∧
              (laterAt d R k h ↔ ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d)) ∧
          ∀ L, laterEverywhere t L ↔ completeScale t L) ∧
       (∀ t, IntrinsicSum Q e e t →
          (∀ i, rc_count Q e o i → ∃ n, tower t i n) ∧
          ∀ i n j m, tower t i n → tower t j m →
            (ro_less Q e o i j ↔ ro_less Q e o n m)) ∧
       (∀ t i x j y, IntrinsicSum Q e e t → tower t i x → tower t j y → IntrinsicSum Q i e j →
          am_mul Q e o x x y ∧ ∃ u, IntrinsicSum Q x x u ∧ ¬ ro_less Q e o y u) ∧
       (∀ a b c, within b a → rc_count Q e o b → ¬ ro_less Q e o c b → within c a) ∧
       (∀ t i x j y, IntrinsicSum Q e e t → tower t i x → tower t j y → IntrinsicSum Q i e j →
          ∀ a b k, within x a → within x b → rc_count Q e o k →
            (IntrinsicSum Q a b k → within y k) ∧ (am_mul Q e o a b k → within y k)) ∧
       (∀ t B r s, IntrinsicSum Q e e t → bounded t B r → rc_count Q e o s →
          ¬ ro_less Q e o s r → bounded t B s) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          bounded t oneBudget o ∧ bounded t (baseBudget (parentSize t R)) o) ∧
       (∀ t B C r s, IntrinsicSum Q e e t → bounded t B r → bounded t C s →
          ∃ p, bounded t (combinedBudget B C) p ∧ bounded t (productBudget B C) p) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          ∀ B, generated (computed (parentSize t R)) B → ∃ r, bounded t B r) ∧
       (∀ t B r, IntrinsicSum Q e e t → bounded t B r →
          ∃ n, rc_count Q e o n ∧ ∀ d p, rpow_at Q e o t n d →
            rc_count Q e o p → IntrinsicSum Q p e d →
            ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h →
              ro_less Q e o k p ∧ ro_less Q e o h p) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → works t exclusionFamily checkIn oneBudget) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ R, SameViews Q R →
          works t exclusionFamily checkIn oneBudget ∧
          (¬ ∃ B, generated (computed (parentSize t R)) B ∧ works t exclusionFamily solveIn B) ∧
          ¬ sameFamilies t (computed (parentSize t R))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          completeScale t (computed (inputSize t R))) ∧
       (∃ t, IntrinsicSum Q e e t ∧
          (∀ L, sameFamilies t L ↔ laterEverywhere t L) ∧
          ∀ R, SameViews Q R →
            (∀ n d, rpow_at Q e o t n d → ∀ r,
              (parentSize t R n r ↔ SameRow Q r n) ∧ (inputSize t R n r ↔ SameRow Q r d)) ∧
            (∀ n j, rc_count Q e o n → IntrinsicSum Q n e j → ∀ a b i l,
              parentSize t R n a → parentSize t R j b → inputSize t R n i → inputSize t R j l →
                IntrinsicSum Q a e b ∧ IntrinsicSum Q i i l) ∧
            (∀ n d, rpow_at Q e o t n d → ∀ k h, rc_count Q e o k → rc_count Q e o h →
              (laterAt d R k h ↔ completeAt d R k h) ∧
              (laterAt d R k h ↔ ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d)) ∧
            works t exclusionFamily checkIn oneBudget ∧
            (¬ ∃ B, generated (computed (parentSize t R)) B ∧ works t exclusionFamily solveIn B) ∧
            ¬ sameFamilies t (computed (parentSize t R)) ∧
            sameFamilies t (computed (inputSize t R)) ∧
            ∃ B, generated (computed (inputSize t R)) B ∧ ∀ P, works t P solveIn B ∧ works t P checkIn B) ∧
       (∀ d R I, positions d R I → ∀ i,
          (∀ F G, binary d R F → binary d R G → (equal (prefixMark I i F) (prefixMark I i G) ↔
            ∀ a A, I a A → ro_less Q e o a i → (F A ↔ G A))) ∧
          (rc_count Q e o i → ∀ j, IntrinsicSum Q i e j → ∀ U, I i U →
            mix (binary d R) (prefixMark I i) (fun F _ _ => F U) (prefixMark I j))) ∧
       (∀ d R I, positions d R I → ∀ B, clear d R B →
          ∀ l, rc_count Q e o l → ∀ i j, rc_count Q e o i →
            IntrinsicSum Q i l d → IntrinsicSum Q l e j →
            ∀ S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop),
              (∀ W, offers d R W → S W) → S (prefixMark I i) →
              flexible j e (binary d R) S (bitTable B)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ R, SameViews Q R →
          ∀ B, clear d R B → pathAt d R d e (bitTable B)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ R, SameViews Q R →
          ∀ m S, SameViews Q S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
          ∀ k h, rc_count Q e o k → rc_count Q e o h → ¬ ro_less Q e o k d → ¬ ro_less Q e o h e →
            verdictAt d R m S k h V) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ B, works t exclusionFamily verdictIn B →
          ∀ n d, rpow_at Q e o t n d → room (B n) d e) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ L, (passesDecisions t L ↔ verdictScale t L) ∧
            ((∃ B, generated L B ∧ works t exclusionFamily verdictIn B) ↔ verdictScale t L) ∧
            (verdictScale t L → ∃ B, generated L B ∧ ∀ P, works t P verdictIn B)) ∧
       (∀ t, IntrinsicSum Q e e t →
          verdictScale t (singleQuestion t) ∧ ¬ completeScale t (singleQuestion t)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          ¬ verdictScale t (computed (parentSize t R)) ∧
          verdictScale t (computed (inputSize t R))) ∧
       (∃ t, IntrinsicSum Q e e t ∧
          (∀ L, (passesDecisions t L ↔ verdictScale t L) ∧
            ((∃ B, generated L B ∧ works t exclusionFamily verdictIn B) ↔ verdictScale t L) ∧
            (verdictScale t L → ∃ B, generated L B ∧ ∀ P, works t P verdictIn B) ∧
            (passesFamilies t L ↔ completeScale t L) ∧
            (sameFamilies t L ↔ laterEverywhere t L)) ∧
          passesDecisions t (singleQuestion t) ∧ ¬ passesFamilies t (singleQuestion t) ∧
          ¬ laterEverywhere t (singleQuestion t) ∧
          ∀ R, SameViews Q R →
            works t exclusionFamily checkIn oneBudget ∧
            (¬ ∃ B, generated (computed (parentSize t R)) B ∧ works t exclusionFamily verdictIn B) ∧
            ¬ passesDecisions t (computed (parentSize t R)) ∧
            ¬ passesFamilies t (computed (parentSize t R)) ∧
            passesDecisions t (computed (inputSize t R)) ∧
            passesFamilies t (computed (inputSize t R))) ∧
       (∀ d R A, level d R A → ∀ k W, direct d R k W →
          (SameRow Q k o → ∃ T, ∀ F, binary d R F → equal (W F) T) ∧
          ∀ i, rc_count Q e o i → IntrinsicSum Q i e k → top d R i W) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → ∀ C, clear d R C →
            unanimous d R m S V C ∨ ¬ unanimous d R m S V C) ∧
       (∀ t, IntrinsicSum Q e e t → ∃ U V, level t Q U ∧ level t Q V ∧ ¬ equal U V) ∧
       (∀ d R A, level d R A → resolves d R → ∀ m S, (∃ U, level m S U) →
          ∀ V, legal d R m S V → ∀ C, clear d R C → ∀ k, SameRow Q k o →
            (canGive d R m S V C k ↔ unanimous d R m S V C)) ∧
       (∀ d R U, level d R U → ∀ m S V, legal d R m S V →
          ∀ C i j, rc_count Q e o i → IntrinsicSum Q i e j →
            (canGive d R m S V C j ↔ finds d R (splitsAt d R m S V C i))) ∧
       (∀ d R C, clear d R C →
          (∀ A, level d R A → clear d R (yesSide C A) ∧ clear d R (noSide C A)) ∧
          ∀ m S V i, stable (splitsAt d R m S V C i)) ∧
       (∀ d R, SameViews Q R → resolves d R → ∀ take, rule d take →
          ∀ m S, SameViews Q S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
          ∀ k, rc_count Q e o k → ∀ C, clear d R C →
            canGive d R m S V C k ∨ ¬ canGive d R m S V C k) ∧
       (∀ d R A, level d R A → resolves d R → ∀ m S, (∃ U, level m S U) → ∀ V, legal d R m S V →
          branchLaw d R m S V (canGive d R m S V) ∧
          ∀ J, branchLaw d R m S V J → ∀ C, clear d R C → ∀ k, rc_count Q e o k →
            (J C k ↔ canGive d R m S V C k)) ∧
       (∀ d R A, level d R A → ∀ k W,
          (direct d R k W ↔ returnsViaPair d R k W) ∧
          (direct d R k W ↔ pathAt d R k k W) ∧
          (direct d R k W ↔ ∃ h, pathAt d R k h W)) ∧
       (∀ d R A, level d R A → ∀ m S V C k,
          (canGive d R m S V C k ↔ ∃ W, returnsViaPair d R k W ∧ accepted d R m S V C W) ∧
          (canGive d R m S V C k ↔ ∃ h W, pathAt d R k h W ∧ accepted d R m S V C W) ∧
          (∀ j, rc_count Q e o j → ¬ ro_less Q e o j k → canGive d R m S V C k → canGive d R m S V C j)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
          ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
          ∀ C, clear d R C → ∃ j, height d R m S V C j ∧ ¬ ro_less Q e o d j ∧
            (∀ i, height d R m S V C i → SameRow Q j i) ∧
            (∃ W, returnsViaPair d R j W ∧ accepted d R m S V C W) ∧
            ∀ k h W, pathAt d R k h W → accepted d R m S V C W → ¬ ro_less Q e o k j) ∧
       (∀ d R m S V C i j, height d R m S V C i → height d R m S V C j → SameRow Q i j) ∧
       (∀ d R U, level d R U → ∀ m S V, legal d R m S V → ∀ C i j, rc_count Q e o i →
          IntrinsicSum Q i e j → height d R m S V C j →
          ∀ k, rc_count Q e o k → (finds d R (splitsAt d R m S V C k) ↔ ¬ ro_less Q e o k i)) ∧
       (∀ d R U, level d R U → ∀ m S V, legal d R m S V → ∀ C i j, rc_count Q e o i →
          IntrinsicSum Q i e j → height d R m S V C j →
          (∀ A, level d R A → ∀ a b, height d R m S V (yesSide C A) a →
            height d R m S V (noSide C A) b → ¬ ro_less Q e o a i ∨ ¬ ro_less Q e o b i) ∧
          ∃ A, level d R A ∧ ∀ a b, height d R m S V (yesSide C A) a →
            height d R m S V (noSide C A) b →
              ¬ ro_less Q e o i a ∧ ¬ ro_less Q e o i b ∧ (SameRow Q a i ∨ SameRow Q b i)) ∧
       (∀ t U Z, level t Q U → level t Q Z → ¬ equal U Z →
          ∀ d R B, clear d R B →
            legal d R t Q (tagTask U Z B) ∧
            ∀ F, binary d R F → finds t Q (tagTask U Z B F) ∧
              ∀ A, tagTask U Z B F A → (B F ↔ equal U A)) ∧
       (∀ t U Z, level t Q U → level t Q Z → ¬ equal U Z →
          ∀ d R A, level d R A → ∀ B, clear d R B → ∀ k,
            (reports d R B k ↔ canGive d R t Q (tagTask U Z B) allInputs k) ∧
            (reports d R B k ↔ ∃ Y, pathAt d R k k Y ∧ reads d R Y B)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R → ∀ B, clear d R B →
            rangeTest (reports d R B) d) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
          clear d R (fun F => finds m S (V F)) ∧
          ∀ A, level m S A → clear d R (fun F => V F A)) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
          (∀ A, level m S A → rangeTest (reports d R (fun F => V F A)) d) →
            rangeTest (checkedAt d R m S V) d) ∧
       (∀ H d, rc_count Q e o d → rangeTest H d →
          ∃ i, threshold H i ∧ H i ∧ ¬ ro_less Q e o d i ∧ ∀ j, threshold H j → SameRow Q i j) ∧
       (∀ d R A, level d R A → ∀ m S V k,
          (checkedAt d R m S V k ↔ checksGiven d R m S k k V) ∧
          (existsAt d R m S V k ↔ verdictAt d R m S k k V) ∧
          (answerable d R m S V k ↔ solvesAt d R m S k k V) ∧
          ∀ h, (checksGiven d R m S k h V → checkedAt d R m S V k) ∧
            (verdictAt d R m S k h V → existsAt d R m S V k) ∧
            (solvesAt d R m S k h V → answerable d R m S V k)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
          ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
            ∃ i j k, triple d R m S V i j k) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R → ∀ L,
          (primitiveScale t L ↔ coversWidth t R L) ∧
          (primitiveScale t L ↔ verdictScale t L)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ B, coversDepth t B → ∀ P,
            works t P (byDepth checkedAt) B ∧ works t P (byDepth existsAt) B ∧
            works t P (byDepth answerable) B) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          works t exclusionFamily (byDepth checkedAt) oneBudget ∧
          ∀ B, (works t exclusionFamily (byDepth existsAt) B → coversDepth t B) ∧
            (works t exclusionFamily (byDepth answerable) B → coversDepth t (combinedBudget B oneBudget))) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ L, (primitiveSame t L ↔ primitiveScale t L) ∧
            (primitivePass t L answerable ↔ primitiveScale t L) ∧
            (primitivePass t L existsAt ↔ primitiveScale t L) ∧
            ((∃ B, generated L B ∧ works t exclusionFamily (byDepth answerable) B) ↔ primitiveScale t L) ∧
            ((∃ B, generated L B ∧ works t exclusionFamily (byDepth existsAt) B) ↔ primitiveScale t L) ∧
            (primitiveScale t L → ∃ B, generated L B ∧ ∀ P,
              works t P (byDepth checkedAt) B ∧ works t P (byDepth existsAt) B ∧
              works t P (byDepth answerable) B)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
          ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
            (∃ i j k, triple d R m S V i j k) ∧
            branchLaw d R m S V (canGive d R m S V) ∧
            (∀ J, branchLaw d R m S V J → ∀ C, clear d R C → ∀ k, rc_count Q e o k →
              (J C k ↔ canGive d R m S V C k)) ∧
            clear d R allInputs ∧
            ∀ C, clear d R C → ∃ j, height d R m S V C j ∧
              (∀ k, height d R m S V C k → SameRow Q j k) ∧
              (∃ W, returnsViaPair d R j W ∧ accepted d R m S V C W) ∧
              (∀ k h W, pathAt d R k h W → accepted d R m S V C W → ¬ ro_less Q e o k j) ∧
              (SameRow Q j o ↔ unanimous d R m S V C) ∧
              ∀ i, rc_count Q e o i → IntrinsicSum Q i e j →
                (∀ A, level d R A → ∃ b c, height d R m S V (yesSide C A) b ∧
                  height d R m S V (noSide C A) c ∧ (¬ ro_less Q e o b i ∨ ¬ ro_less Q e o c i)) ∧
                ∃ A b c, level d R A ∧ height d R m S V (yesSide C A) b ∧
                  height d R m S V (noSide C A) c ∧ ¬ ro_less Q e o i b ∧ ¬ ro_less Q e o i c ∧
                    (SameRow Q b i ∨ SameRow Q c i)) ∧
       (∃ t, IntrinsicSum Q e e t ∧
          (∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
            ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
              (∃ i j k, triple d R m S V i j k) ∧
              branchLaw d R m S V (canGive d R m S V) ∧
              (∀ J, branchLaw d R m S V J → ∀ C, clear d R C → ∀ k, rc_count Q e o k →
                (J C k ↔ canGive d R m S V C k)) ∧
              ∀ C, clear d R C → ∃ j, height d R m S V C j ∧
                (∃ W, returnsViaPair d R j W ∧ accepted d R m S V C W) ∧
                (∀ k h W, pathAt d R k h W → accepted d R m S V C W → ¬ ro_less Q e o k j) ∧
                (SameRow Q j o ↔ unanimous d R m S V C)) ∧
          (∀ R, SameViews Q R → ∀ L,
            (primitiveSame t L ↔ coversWidth t R L) ∧
            (primitivePass t L answerable ↔ coversWidth t R L) ∧
            (primitivePass t L existsAt ↔ coversWidth t R L) ∧
            (primitiveSame t L ↔ passesDecisions t L)) ∧
          primitiveSame t (singleQuestion t) ∧ ¬ sameFamilies t (singleQuestion t) ∧
          ∀ R, SameViews Q R →
            ¬ primitiveSame t (computed (parentSize t R)) ∧ primitiveSame t (computed (inputSize t R))) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R → ∀ h W, scans d R h W →
            (separatesPoints d R W → ¬ ro_less Q e o h p) ∧
            (seesPoints d R W → ¬ ro_less Q e o h d)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R lift, orients lift → ∀ i j F, stable F →
            (stream d R lift F i j ↔ level m R (target Q i j) ∧
              lift (square (target Q i j)) i j ∧ F (square (target Q i j)))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ lift, orients lift →
            (∀ i j, ∃ A, level d R A ∧ ∀ F G, binary d R F → binary d R G →
              (F A ↔ G A) → (stream d R lift F i j ↔ stream d R lift G i j)) ∧
            cells d R (stream d R lift)) ∧
       (∀ d R C W, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → named (W F)) → localCells d R C W → seesPoints d R W →
          ∀ F, C F → sparse d R F) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W, basic d R C → (∀ F, C F → binary d R F) →
            (∀ F, C F → named (W F)) → localCells d R C W → separatesPoints d R W →
            ∃ A, level d R A ∧ ∀ F, C F → sparse d R (skip A F)) ∧
       (∀ d R lift, orients lift → ∀ F i j, paired (stream d R lift F) i j →
          sparse d R F ∧ finds d R F) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R →
            (∃ W, scans d R p W ∧ choosesParent d R W ∧ separatesPoints d R W) ∧
            (∃ W, scans d R d W ∧ choosesParent d R W ∧ detects d R W ∧
              seesPoints d R W ∧ separatesPoints d R W) ∧
            ∀ h W, direct d R h W →
              (separatesPoints d R W → ¬ ro_less Q e o h p) ∧
              (seesPoints d R W → ¬ ro_less Q e o h d)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F, binary d R F →
            (sparse d R F ↔ ∃ T, appears d R F T) ∧
            (sparse d R F ↔ appears d R F (raw d R F)) ∧
            (blank (raw d R F) ↔ ¬ finds d R F) ∧
            ∀ A, level d R A → F A → sparse d R F → equal (raw d R F) A) ∧
       (∀ d R lift, orients lift → ∀ F,
          (∀ A, level d R A → F A → sparse d R F →
            equal (stream d R lift F) (lift A) ∧ equal (unpack (stream d R lift F)) A) ∧
          ∀ i j, unpack (stream d R lift F) i j ↔ sparse d R F ∧ raw d R F i j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ lift, orients lift → ∀ F, binary d R F →
            (named (stream d R lift F) ↔ sparse d R F) ∧
            (sparse d R F → equal (unpack (stream d R lift F)) (raw d R F) ∧
              appears d R F (unpack (stream d R lift F))) ∧
            (¬ sparse d R F → blank (paired (stream d R lift F))) ∧
            (∀ i j, unpack (stream d R lift F) i j ↔ sparse d R F ∧
              level d R (target Q i j) ∧ F (target Q i j))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            ((∃ W, takes d R C W ∧ saysYes d R C W) ↔ ∀ F, C F → sparse d R F) ∧
            ((∃ W, takes d R C W ∧ answersAny d R C W) ↔ ∀ F, C F → sparse d R F) ∧
            ((∀ F, C F → sparse d R F) →
              ∀ lift, orients lift → takes d R C (stream d R lift) ∧
                answersAny d R C (stream d R lift) ∧ saysYes d R C (stream d R lift))) ∧
       (∀ d R A, level d R A →
          (∀ F, binary d R F → binary d R (skip A F)) ∧
          ∀ W, cells d R W → cells d R (fun F => W (skip A F))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ A, level d R A → ∀ F, binary d R F →
            sparse d R (skip A F) → ∀ T, equal (raw d R (skip A F)) T →
              level d R (reserve A T) ∧ (finds d R F → F (reserve A T))) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ C, (∀ F, C F → binary d R F) →
            ∀ A, level d R A → (∀ F, C F → sparse d R (skip A F)) →
            ∀ lift, orients lift → takes d R C (trimmed d R lift A) ∧
              sendsChild d m R C (trimmed d R lift A) (fun T => lift (reserve A T))) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            ((∃ W get, takes d R C W ∧ sendsChild d m R C W get) ↔
              ∃ A, level d R A ∧ ∀ F, C F → sparse d R (skip A F)) ∧
            ∀ W get, takes d R C W → sendsChild d m R C W get → separatesPoints d R W) ∧
       (∀ k H, rc_count Q e o k → indexed k H →
          ((∀ A B, H A → H B → equal A B) ↔ ¬ ro_less Q e o e k)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            basic d R (binary d R) ∧ basic d R (oneSource d R) ∧
            (∀ F, oneSource d R F → sparse d R F) ∧
            (∀ A, level d R A → basic d R (withReserve d R A) ∧
              (∀ F, oneSource d R F → withReserve d R A F) ∧
              ∀ B, level d R B → withReserve d R A (fun U => point A U ∨ point B U)) ∧
            ∃ A, level d R A) ∧
       (∀ t n d m p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R →
            (canDecide d R (binary d R) ↔ ¬ ro_less Q e o e d) ∧
            (canPick d m R (binary d R) ↔ ¬ ro_less Q e o e p) ∧
            ∀ A, level d R A → canPick d m R (withReserve d R A) ∧
              (canDecide d R (withReserve d R A) ↔ ¬ ro_less Q e o e d)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → ∀ R, SameViews Q R → ∀ lift, orients lift →
            takes d R (oneSource d R) (stream d R lift) ∧
            answersAny d R (oneSource d R) (stream d R lift) ∧
            saysYes d R (oneSource d R) (stream d R lift) ∧
            ∀ A, level d R A →
              sendsChild d m R (oneSource d R) (stream d R lift) (fun T => lift (reserve A T))) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → ∀ R, SameViews Q R →
          ∀ lift, orients lift → ∀ h W, direct d R h W →
            (agreesThere (oneSource d R) W (fun F => unpack (stream d R lift F)) →
               ¬ ro_less Q e o h d) ∧
            (∀ A, level d R A →
              agreesThere (oneSource d R) W (fun F => reserve A (unpack (stream d R lift F))) →
                ¬ ro_less Q e o h p)) ∧
       (∃ t lift, IntrinsicSum Q e e t ∧ orients lift ∧
          ∀ n d, rpow_at Q e o t n d → ∃ p m, rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            IntrinsicSum Q d d m ∧ ∀ R, SameViews Q R →
              (∃ A, level d R A ∧ takes d R (oneSource d R) (stream d R lift) ∧
                answersAny d R (oneSource d R) (stream d R lift) ∧
                saysYes d R (oneSource d R) (stream d R lift) ∧
                sendsChild d m R (oneSource d R) (stream d R lift) (fun T => lift (reserve A T))) ∧
              (∀ C, basic d R C → (∀ F, C F → binary d R F) →
                (canDecide d R C ↔ ∀ F, C F → oneSource d R F) ∧
                (canPick d m R C ↔ ∃ A, level d R A ∧ ∀ F, C F → withReserve d R A F)) ∧
              (∀ A, level d R A → canPick d m R (withReserve d R A) ∧
                (canDecide d R (withReserve d R A) ↔ ¬ ro_less Q e o e d)) ∧
              (canDecide d R (binary d R) ↔ ¬ ro_less Q e o e d) ∧
              (canPick d m R (binary d R) ↔ ¬ ro_less Q e o e p) ∧
              ∀ h W, direct d R h W →
                (agreesThere (oneSource d R) W (fun F => unpack (stream d R lift F)) →
                  ¬ ro_less Q e o h d) ∧
                (∀ A, level d R A →
                  agreesThere (oneSource d R) W (fun F => reserve A (unpack (stream d R lift F))) →
                    ¬ ro_less Q e o h p)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ lift, orients lift → ∀ F, binary d R F →
            ∀ S, SameViews Q S → ∀ i j, literalAt m R F S i j →
              oneSource d R F ∧
              (∀ A, level d R A → (F A ↔ equal (target S i j) A)) ∧
              (finds d R F ↔ level d R (target S i j)) ∧
              (level d R (target S i j) →
                equal (stream d R lift F) (lift (target S i j)) ∧
                equal (unpack (stream d R lift F)) (target S i j)) ∧
              (¬ level d R (target S i j) → blank (unpack (stream d R lift F)))) ∧
       (∀ d R F, oneSource d R F → columnInput d R F) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ F, binary d R F →
            (oneSource d R F ↔ columnInput d R F) ∧
            (oneSource d R F ↔ unitInput m R F) ∧
            (oneSource d R F ↔ oneProbe m R F) ∧
            ∀ j, (∀ A, level d R A → (F A ↔ A e j)) ↔
              ∀ U, level m R U → (F (square U) ↔ query Q e j U)) ∧
       (∀ d, rc_count Q e o d → ∀ R, SameViews Q R → ∀ lift, orients lift →
          ∀ j F, (∀ A, level d R A → (F A ↔ A e j)) →
            (level d R (target Q e j) ∨ ¬ level d R (target Q e j)) ∧
            (finds d R F ↔ level d R (target Q e j)) ∧
            (level d R (target Q e j) →
              equal (stream d R lift F) (lift (target Q e j)) ∧
              equal (unpack (stream d R lift F)) (target Q e j)) ∧
            (¬ level d R (target Q e j) →
              blank (stream d R lift F) ∧ blank (unpack (stream d R lift F)))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ S, SameViews Q S → ∀ i j,
            binary d R (point (target S i j)) ∧ literalAt m R (point (target S i j)) S i j) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            (canDecide d R C ↔ ∀ F, C F → unitInput m R F) ∧
            (canDecide d R C ↔ ∀ F, C F → oneProbe m R F) ∧
            (canPick d m R C ↔ ∃ A, level d R A ∧ ∀ F, C F → unitInput m R (skip A F))) ∧
       (∃ t lift, IntrinsicSum Q e e t ∧ orients lift ∧
          ∀ n d, rpow_at Q e o t n d → ∃ m, IntrinsicSum Q d d m ∧
            ∀ R, SameViews Q R →
              (∀ S, SameViews Q S → ∀ i j,
                oneSource d R (point (target S i j)) ∧ unitInput m R (point (target S i j)) ∧
                literalAt m R (point (target S i j)) S i j ∧
                (finds d R (point (target S i j)) ↔ level d R (target S i j)) ∧
                (level d R (target S i j) →
                  equal (unpack (stream d R lift (point (target S i j)))) (target S i j)) ∧
                (¬ level d R (target S i j) →
                  blank (unpack (stream d R lift (point (target S i j)))))) ∧
              (∀ j, Contact.A Q e j → oneSource d R (fun A => A e j) ∧
                unitInput m R (fun A => A e j) ∧
                (finds d R (fun A => A e j) ↔ level d R (target Q e j))) ∧
              (∀ C, basic d R C → (∀ F, C F → binary d R F) →
                (canDecide d R C ↔ ∀ F, C F → unitInput m R F) ∧
                (canDecide d R C ↔ ∀ F, C F → oneProbe m R F) ∧
                (canPick d m R C ↔ ∃ A, level d R A ∧ ∀ F, C F → unitInput m R (skip A F))) ∧
              takes d R (oneSource d R) (stream d R lift) ∧
              answersAny d R (oneSource d R) (stream d R lift) ∧
              saysYes d R (oneSource d R) (stream d R lift) ∧
              ∀ A, level d R A →
                sendsChild d m R (oneSource d R) (stream d R lift) (fun T => lift (reserve A T))) ∧
       (∀ d R C W, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → seesPoints d R W → separatesPoints d R W) ∧
       (∀ t n d h m, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t h m →
          ∀ R, SameViews Q R → ∀ W, separatesPoints d R W → ∀ S, SameViews Q S →
            (∀ A, level d R A → level m S (W (point A))) → ¬ ro_less Q e o h n) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          (∀ R U, level d R U → level m (square R) U) ∧
          ∀ S T U V, SameViews Q S → SameViews Q T → SameViews Q U → SameViews Q V →
            equal (ReadThrough Q (ReadThrough Q S T) (ReadThrough Q U V))
              (ReadThrough Q (ReadThrough Q S U) (ReadThrough Q T V))) ∧
       (∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧ R e j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → seesPoints d R W → SameViews Q (W off) → ¬ ro_less Q e o e d) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C : ((X → X → Prop) → Prop) → Prop,
            (∀ F, C F → binary d R F) → (∀ F, C F → sparse d R F) →
              takes d R C (raw d R) ∧ ∀ lift, orients lift → ∀ F, C F →
                equal (unpack (stream d R lift F)) (raw d R F)) ∧
       (∀ m b, rc_count Q e o m → IntrinsicSum Q m m b →
          ∀ S, SameViews Q S → ∀ K J, normalized m K J →
            normalized b (ReadThrough Q S (square K)) (fun U => tie S (J U))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ h J, cycles h J →
          rc_count Q e o h ∧ ∀ m, rpow_at Q e o t h m → ∃ K, normalized m K J) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∃ J, cycles n J ∧ normalized d Q J) ∧
       (∀ m K J, normalized m K J →
          (∀ U, named U → named (J U)) ∧
          (∀ U, named U → ∀ i j, J U i j → SameViews Q U ∧ SameViews Q (J U)) ∧
          (∀ U V, named U → equal U V → equal (J U) (J V)) ∧
          ∀ S U, level m S U → equal (J U) (ReadThrough Q K S)) ∧
       (∀ m K J, normalized m K J → ∀ W, named W → ∀ i j, J W i j →
          ∃ S, level m S W ∧ ∀ U, named U →
            (J U i j ↔ level m S U) ∧ (J U i j ↔ equal (J W) (J U))) ∧
       (∀ S, SameViews Q S → ∀ U, named U →
          equal (tie S U) (ReadThrough Q S (unpack U))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ J, cycles n J → ∀ U, SameViews Q U → indexed d (merged J U)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n h J G, cycles n J → cycles h G →
          ∀ U, SameViews Q U → (∀ V, merged J U V ↔ merged G U V) → SameRow Q n h) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, cycles n J →
          ∀ F, survives J F ↔ ∀ S U V, level d S U → level d S V → (F U ↔ F V)) ∧
       (∀ m K J, normalized m K J → ∀ d R C W, basic d R C → takes d R C W →
          ∀ i j, passAt d R C W J i j →
            seesPoints d R W ∧
            ∀ F G, C F → C G → finds d R F → finds d R G → equal (J (W F)) (J (W G))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → ∀ h J, cycles h J → ∀ i j, emptyAt d R C W J i j →
              ¬ ro_less Q e o e d) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → ∀ h J, cycles h J → ∀ i j, passAt d R C W J i j →
              (∀ F, C F → sparse d R F) ∧ ¬ ro_less Q e o h n ∧
              (separatesPoints d R (fun F => J (W F)) → ¬ ro_less Q e o e d)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F, oneSource d R F →
            (rowHit (raw d R F) ↔ finds d R F) ∧
            ∀ h J, cycles h J → (rowHit (J (raw d R F)) ↔ finds d R F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ J, normalized d Q J → ∀ R, SameViews Q R → ∀ F, oneSource d R F →
            ∀ i j, J (raw d R F) i j ↔ finds d R F ∧ R i j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ J, cycles n J → normalized d Q J → ∀ R, SameViews Q R →
            ∃ j, Contact.A Q e j ∧ R e j ∧
              ∀ C, basic d R C → (∀ F, C F → binary d R F) →
                (atSomeDepth d R C ↔ ∀ F, C F → oneSource d R F) ∧
                ((∀ F, C F → oneSource d R F) →
                  takes d R C (raw d R) ∧ passAt d R C (raw d R) J e j) ∧
                ∀ h G W i k, cycles h G → takes d R C W → passAt d R C W G i k →
                  ¬ ro_less Q e o h n) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            getMarked d R (oneSource d R) (raw d R) ∧
            ∀ C W, basic d R C → (∀ F, C F → binary d R F) → takes d R C W →
              ∀ h J, cycles h J → ∀ i j, passAt d R C W J i j →
                (getMarked d R C (fun F => J (W F)) ↔ ¬ ro_less Q e o e d)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ n d, rpow_at Q e o t n d →
          ∃ J, cycles n J ∧ normalized d Q J ∧
            (∀ U, SameViews Q U → indexed d (merged J U)) ∧
            (∀ F, survives J F ↔ ∀ S U V, level d S U → level d S V → (F U ↔ F V)) ∧
            ∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧ R e j ∧
              takes d R (oneSource d R) (raw d R) ∧
              getMarked d R (oneSource d R) (raw d R) ∧
              (∀ F, oneSource d R F → (rowHit (raw d R F) ↔ finds d R F) ∧
                ∀ i k, J (raw d R F) i k ↔ finds d R F ∧ R i k) ∧
              passAt d R (oneSource d R) (raw d R) J e j ∧
              (getMarked d R (oneSource d R) (fun F => J (raw d R F)) ↔ ¬ ro_less Q e o e d) ∧
              (∀ lift, orients lift → ∀ F, oneSource d R F →
                equal (unpack (stream d R lift F)) (raw d R F)) ∧
              ∀ h G W i k, cycles h G → takes d R (oneSource d R) W →
                (passAt d R (oneSource d R) W G i k → ¬ ro_less Q e o h n) ∧
                (emptyAt d R (oneSource d R) W G i k → ¬ ro_less Q e o e d)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ H j, pos H ∧ Contact.A Q e j ∧ H e j ∧
            (∀ A, level d R A → equal (diag A) H ∧ equal (diag (flip A)) H) ∧
            (equal H Q ↔ equal (diag R) Q)) ∧
       (∀ d R C W, basic d R C → (∀ F, C F → binary d R F) → takes d R C W →
          ∀ A, level d R A → SameViews Q (W (point A)) →
            equal (W (point A)) (W off) ∨
            ∀ F, C F → F A → equal (W (point A)) (W F)) ∧
       (∀ d R C W Y, takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
          ∀ F G, C F → C G → finds d R F → finds d R G →
            SameViews Q (W F) ∧ SameViews Q (Y F) ∧
            equal (ReadThrough Q (W F) (Y F)) (ReadThrough Q (W G) (Y G)) ∧
            (equal (W F) (W G) ↔ equal (Y F) (Y G))) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            ∀ F A, C F → level d R A → F A →
              equal (W (point A)) (W F) ∧ equal (Y (point A)) (Y F)) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            separatesPoints d R W ∧ separatesPoints d R Y) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            ∀ F, C F → sparse d R F) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            ∀ F G A B x y, C F → C G → level d R A → level d R B → F A → G B →
              matchAt W Y i j F x → matchAt W Y i j G y → (SameRow Q x y ↔ equal A B)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W Y, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
              indexedRows d (matched C W Y i j)) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            recoverAt d R C W Y i j) ∧
       (∀ d R C W, takes d R C W →
          takes d R C (fun F => flip (W F))) ∧
       (∀ A B, SameViews Q A → SameViews Q B →
          equal (flip (ReadThrough Q A B)) (ReadThrough Q (flip B) (flip A))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ H, (∀ A, level d R A →
            equal (diag A) H ∧ equal (diag (flip A)) H) →
            ∀ F, oneSource d R F → ∀ i j,
              (diag (raw d R F) i j ↔ finds d R F ∧ H i j) ∧
              (diag (flip (raw d R F)) i j ↔ finds d R F ∧ H i j)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ H j, pos H ∧ Contact.A Q e j ∧ H e j ∧
            (equal H Q ↔ equal (diag R) Q) ∧
            (∀ F, oneSource d R F → ∀ i k,
              (diag (raw d R F) i k ↔ finds d R F ∧ H i k) ∧
              (diag (flip (raw d R F)) i k ↔ finds d R F ∧ H i k)) ∧
            ∀ C, basic d R C → (∀ F, C F → binary d R F) →
              (oneProduct d R C ↔ ∀ F, C F → oneSource d R F) ∧
              ((∀ F, C F → oneSource d R F) → bothOrders d R C j)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W Y, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
              indexedRows d (matched C W Y i j) ∧ recoverAt d R C W Y i j ∧
              (getMarked d R C (fun F => ReadThrough Q (W F) (Y F)) ↔ ¬ ro_less Q e o e d)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            (directCell d R C ↔ ¬ ro_less Q e o e d)) ∧
       (∀ d R C W, basic d R C → (∀ F, C F → binary d R F) → takes d R C W →
          ∀ A B, level d R A → level d R B → ¬ equal A B →
            SameViews Q (W (point A)) → equal (W (point A)) (W (point B)) →
              equal (W (point A)) (W off)) ∧
       (∀ d R C W, basic d R C → (∀ F, C F → binary d R F) → takes d R C W →
          ∀ A B, level d R A → level d R B → ¬ equal A B → C (duo A B) →
            SameViews Q (W (point A)) → SameViews Q (W (point B)) →
            SameViews Q (W (duo A B)) → acrossPair A B W) ∧
       (∀ U V, named U → named V →
          named (ReadThrough Q U V) ∧
          (SameViews Q (ReadThrough Q U V) ↔ SameViews Q U ∧ SameViews Q V) ∧
          named (flip U) ∧ (SameViews Q (flip U) ↔ SameViews Q U)) ∧
       (∀ A B W, threeLive A B W → acrossPair A B W →
          acrossPair A B (fun F => flip (W F)) ∧
          ∀ Y, threeLive A B Y → acrossPair A B Y →
            acrossPair A B (fun F => ReadThrough Q (W F) (Y F))) ∧
       (∀ d R C, basic d R C → (∀ F, C F → binary d R F) →
          ∀ A B, level d R A → level d R B → ¬ equal A B → C (duo A B) →
            ∀ Z, products d R C Z →
              (∀ F, C F → named (Z F)) ∧ (threeLive A B Z → acrossPair A B Z)) ∧
       (∀ d R C, basic d R C → (∀ F, C F → binary d R F) → throughTree d R C →
          ∀ A B, level d R A → level d R B → C (duo A B) → equal A B) ∧
       (∀ t n d R M Y H, walk t n d R M Y H →
          ∀ C, (∀ F, C F → binary d R F) → productLayers d R C n M) ∧
       (∀ d R C W, products d R C W ↔ ∃ h, rc_count Q e o h ∧ productLayers d R C h W) ∧
       (∀ d R C, basic d R C →
          ∀ h W, productLayers d R C h W → named (W off) ∧
            (SameViews Q (W off) → ∃ V, layers d R h V ∧ shadow d R W V)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, basic d R C →
            ∀ h W, productLayers d R C h W → SameViews Q (W off) → seesPoints d R W →
              ¬ ro_less Q e o h n) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ M Y H, walk t n d R M Y H ∧ chooses d R Y ∧
            ∀ C, (∀ F, C F → binary d R F) →
              productLayers d R C n M ∧ signalsEmpty d R C M e e ∧
              (∀ F, C F → (¬ M F e e ↔ finds d R F)) ∧ readsExistence d R C M e e) ∧
       (∀ d R C Z, products d R C Z → ∀ F, C F →
          named (Z F) ∧ ∀ i j, Z F i j ∨ ¬ Z F i j) ∧
       (∀ d R C, basic d R C → (∃ A, level d R A) →
          ∀ W, products d R C W → ∀ i j, readsExistence d R C W i j →
            reportsAt d R C W i j ∨ signalsEmpty d R C W i j) ∧
       (∀ d R C, basic d R C → (∀ F, C F → binary d R F) →
          ∀ W, products d R C W → (∀ A, level d R A → SameViews Q (W (point A))) →
            SameViews Q (W off) ∨ ∀ F, C F → sparse d R F) ∧
       (∀ d R C h W, productLayers d R C h W →
          rc_count Q e o h ∧ (SameRow Q h o → takes d R C W)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            ∀ h W, productLayers d R C h W → ∀ i j, readsExistence d R C W i j →
              ro_less Q e o h n →
                reportsAt d R C W i j ∧ (∀ F, C F → oneSource d R F) ∧ ¬ ro_less Q e o h e) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            ∀ h, rc_count Q e o h →
              (decidesBy d R C h ↔ ¬ ro_less Q e o h n ∨
                (¬ ro_less Q e o h e ∧ ∀ F, C F → oneSource d R F))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (throughTree d R (binary d R) ↔ ¬ ro_less Q e o e d) ∧
            ∀ h, rc_count Q e o h →
              (decidesBy d R (binary d R) h ↔ ¬ ro_less Q e o h n)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (productAt d R (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e e ↔
              equal (diag R) Q) ∧
            (equal (diag R) Q → bothOrders d R (oneSource d R) e)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ n d, rpow_at Q e o t n d →
          bothOrders d Q (oneSource d Q) e ∧
          ∀ R, SameViews Q R →
            (throughTree d R (binary d R) ↔ ¬ ro_less Q e o e d) ∧
            (∀ h, rc_count Q e o h → (decidesBy d R (binary d R) h ↔ ¬ ro_less Q e o h n)) ∧
            (∃ M Y H, walk t n d R M Y H ∧ chooses d R Y ∧
              ∀ C, (∀ F, C F → binary d R F) →
                productLayers d R C n M ∧ signalsEmpty d R C M e e ∧
                (∀ F, C F → (¬ M F e e ↔ finds d R F)) ∧ readsExistence d R C M e e) ∧
            ∃ j, Contact.A Q e j ∧ bothOrders d R (oneSource d R) j ∧
              indexedRows d (matched (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e j) ∧
              recoverAt d R (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e j ∧
              (getMarked d R (oneSource d R) (fun F => diag (raw d R F)) ↔ ¬ ro_less Q e o e d) ∧
              ∀ C, basic d R C → (∀ F, C F → binary d R F) →
                (directCell d R C ↔ ¬ ro_less Q e o e d) ∧
                (oneProduct d R C ↔ ∀ F, C F → oneSource d R F) ∧
                (∀ h, rc_count Q e o h → (decidesBy d R C h ↔ ¬ ro_less Q e o h n ∨
                  (¬ ro_less Q e o h e ∧ ∀ F, C F → oneSource d R F))) ∧
                ∀ W Y i k, takes d R C W → takes d R C Y → productAt d R C W Y i k →
                  indexedRows d (matched C W Y i k) ∧ recoverAt d R C W Y i k) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            ∀ x, ∃ A, level d R A ∧ ∀ F, C F → matchAt W Y i j F x → F A) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            ∀ x, ∃ A, level d R A ∧ ((∀ F, C F → ¬ matchAt W Y i j F x) ∨
              ∀ F, C F → (matchAt W Y i j F x ↔ F A))) ∧
       (∀ d R C, (∀ F, C F → binary d R F) → readsParents d R C (markTests d R)) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            readsParents d R C (rowTests W Y i j)) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            readsParents d R C (cellTests W Y)) ∧
       (∀ d R C J, (∀ F, C F → binary d R F) → readsParents d R C J →
          ∀ h, rc_count Q e o h → ∀ L, plan d R C h L → delivers C J h L) ∧
       (∀ d R C J, readsParents d R C J → ∀ h V, inquiries C J h V →
          ∀ F G, C F → C G → sameOn d R F G → equal (V F) (V G)) ∧
       (∀ d R C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J →
          ∀ h V, inquiries C J h V → silentSupport d R C h V) ∧
       (∀ d R C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J →
          ∀ h, rc_count Q e o h → ∀ L, delivers C J h L ↔ plan d R C h L) ∧
       (∀ d R, binary d R (level d R) ∧ ∀ A, level d R A →
          binary d R (fun B => level d R B ∧ ¬ equal A B)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C h L, answersAt d R C L → misses d R C L →
            ¬ ro_less Q e o h d → plan d R C h L) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q p e d → ∀ R C, (∀ F, C F → binary d R F) →
          ∀ h L, answersAt d R C L → ¬ ro_less Q e o h p →
            ∀ A T, level d R A → (∀ F, C F → F A → agreeable L F T) →
            (∀ F, C F → ¬ finds d R F → agreeable L F T) → plan d R C h L) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → ∀ R, SameViews Q R →
          ∀ C, basic d R C → ∀ h L, rc_count Q e o h → plan d R C h L →
            (apartOff d R L → ¬ ro_less Q e o h d) ∧
            (apartPoints d R L → ¬ ro_less Q e o h p)) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            answersAt d R C (exactRow d R W Y i j) ∧ misses d R C (exactRow d R W Y i j) ∧
            apartOff d R (exactRow d R W Y i j) ∧ apartPoints d R (returnRow W Y i j)) ∧
       (∀ d R C, answersAt d R C (returnBit d R) ∧ misses d R C (returnBit d R) ∧
          apartOff d R (returnBit d R)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W Y, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
              ∀ p, rc_count Q e o p → IntrinsicSum Q p e d →
              ∀ J, readsParents d R C J → rowLaw d R C W Y i j J p) ∧
       (∀ d R C, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → ∀ L, soluble d R L →
            answersAt d R C L ∧ misses d R C L) ∧
       (∀ t a m, IntrinsicSum Q e e t → rpow_at Q e o t a m →
          ∀ S, SameViews Q S → ∀ d R V, legal d R m S V →
            soluble d R (candidate m S V) ∧
            soluble d R (markedBit (fun F => finds m S (V F))) ∧
            ∀ T, level m S T → soluble d R (markedBit (fun F => V F T))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J →
            ∀ h, rc_count Q e o h → ¬ ro_less Q e o h d →
              tasks t d R (fun m S V => verification C J h m S V ∧
                construction C J h m S V ∧ decision C J h m S V)) ∧
       (∀ d R C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J → ∀ h, rc_count Q e o h →
          ∀ m S V, legal d R m S V → verification C J h m S V →
            answersAt d R C (candidate m S V) → finds m S (V off) → construction C J h m S V) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J →
            ∀ p, IntrinsicSum Q p e d → ∀ h, rc_count Q e o h → ¬ ro_less Q e o h p →
              tasks t d R (fun m S V => verification C J h m S V → construction C J h m S V)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R C J, basic d R C → (∀ F, C F → binary d R F) →
          ∀ h, SameRow Q h o → tasks t d R (fun m S V => verification C J h m S V →
            construction C J h m S V ∧ decision C J h m S V)) ∧
       (∀ d R C J, (∀ F, C F → binary d R F) → readsParents d R C J →
          legal d R d R identityTask ∧
          (∀ h, rc_count Q e o h → ¬ SameRow Q h o → verification C J h d R identityTask) ∧
          apartPoints d R (candidate d R identityTask) ∧
          apartOff d R (markedBit (fun F => finds d R (identityTask F)))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ A B, level t Q A ∧ level t Q B ∧ ¬ equal A B ∧
            legal d R t Q (extraTask d R A) ∧
            (∀ C J h, rc_count Q e o h → construction C J h t Q (extraTask d R A)) ∧
            apartOff d R (markedBit (fun F => extraTask d R A F B))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J →
            ∀ p, rc_count Q e o p → IntrinsicSum Q p e d → verificationLaw t d R C J p) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J →
            ∀ p, rc_count Q e o p → IntrinsicSum Q p e d → comparisonLaw t d R C J) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W Y, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
              ∀ p, rc_count Q e o p → IntrinsicSum Q p e d →
                inquiryLaw t d R C W Y i j (cellTests W Y) p ∧
                inquiryLaw t d R C W Y i j (rowTests W Y i j) p ∧
                inquiryLaw t d R C W Y i j (markTests d R) p) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → contactBase d R) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e d) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ B, coversDepth t B → ∀ P,
          works t P (byDepth contactCheck) B ∧ works t P (byDepth contactMake) B ∧
            works t P (byDepth contactDecide) B) ∧
       (∀ t L H K, passesTo t L H K →
          ∃ B, generated L B ∧ works t (fun _ d R _ m S V => H d R m S V e) (byDepth K) B) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ L,
          (passesTo t L contactCheck contactMake → primitiveScale t L) ∧
          (passesTo t L contactCheck contactDecide → primitiveScale t L) ∧
          (passesTo t L contactMake contactCheck → primitiveScale t L)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ L,
          (passesTo t L contactCheck contactMake ↔ primitiveScale t L) ∧
          (passesTo t L contactCheck contactDecide ↔ primitiveScale t L) ∧
          (passesTo t L contactMake contactCheck ↔ primitiveScale t L) ∧
          (contactSame t L ↔ primitiveScale t L)) ∧
       (∃ t, IntrinsicSum Q e e t ∧
          (∀ n d, rpow_at Q e o t n d → ∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            ∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧ bothOrders d R (oneSource d R) j ∧
              inquiryLaw t d R (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e j (allTests d R) p ∧
              inquiryLaw t d R (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e j
                (rowTests (raw d R) (fun F => flip (raw d R F)) e j) p) ∧
          (∀ R, SameViews Q R → ∀ L,
            (contactSame t L ↔ coversWidth t R L) ∧
            (passesTo t L contactCheck contactMake ↔ coversWidth t R L) ∧
            (passesTo t L contactMake contactCheck ↔ coversWidth t R L) ∧
            (passesTo t L contactCheck contactDecide ↔ coversWidth t R L) ∧
            (contactSame t L ↔ primitiveSame t L)) ∧
          ∀ R, SameViews Q R → ¬ contactSame t (computed (parentSize t R)) ∧
            contactSame t (computed (inputSize t R))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (∀ F G, oneSource d R F → oneSource d R G →
              (equal (raw d R F) (raw d R G) ↔ sameOn d R F G)) ∧
            (∀ T, contactRecords d R T ↔ ∃ F, oneSource d R F ∧ equal (raw d R F) T) ∧
            ∀ m, IntrinsicSum Q d e m → indexed m (contactRecords d R)) ∧
       (∀ a b c, rc_count Q e o a → IntrinsicSum Q a e b → rc_count Q e o c →
          (¬ ro_less Q e o c b ↔ ro_less Q e o a c)) ∧
       (∀ t n d j, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q n e j →
          ∀ R, SameViews Q R → ∀ r, contactSize t R n r ↔ SameRow Q r j) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R → ∀ B,
          generated (computed (contactSize t R)) B → generated (computed (parentSize t R)) B) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R → ∀ B,
          generated (computed (contactSize t R)) B → exceeds t R B) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          ∃ P, atScale t (computed (contactSize t R)) P contactCheck ∧
            ¬ atScale t (computed (contactSize t R)) P contactMake ∧
            ¬ atScale t (computed (contactSize t R)) P contactDecide) ∧
       (∃ t, IntrinsicSum Q e e t ∧
          ∀ R, SameViews Q R →
            (∀ n d, rpow_at Q e o t n d → ∃ j m, IntrinsicSum Q n e j ∧ IntrinsicSum Q d e m ∧
              indexed m (contactRecords d R) ∧
              (∀ F G, oneSource d R F → oneSource d R G →
                (equal (raw d R F) (raw d R G) ↔ sameOn d R F G)) ∧
              (∀ T, contactRecords d R T ↔ ∃ F, oneSource d R F ∧ equal (raw d R F) T) ∧
              ∀ k, (parentSize t R n k ↔ SameRow Q k n) ∧ (contactSize t R n k ↔ SameRow Q k j)) ∧
            (∀ B, generated (computed (contactSize t R)) B → exceeds t R B) ∧
            (∃ P, atScale t (computed (contactSize t R)) P contactCheck ∧
              ¬ atScale t (computed (contactSize t R)) P contactMake ∧
              ¬ atScale t (computed (contactSize t R)) P contactDecide) ∧
            ¬ contactSame t (computed (contactSize t R))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ H, binary d R H → productTests d R (fun F => ∃ A, level d R A ∧ H A ∧ F A)) ∧
       (∀ d R l A k S T, binary d R (level l A) →
          (∀ U, (level l A U ↔ level k S U ∨ level k T U) ∧
            (level k S U → ¬ level k T U)) →
          binary d R (level k S) ∧ binary d R (level k T)) ∧
       (∀ d R i j B (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop), rc_count Q e o i → IntrinsicSum Q i e j → productTests d R B →
          delivers (oneSource d R) (productTests d R) i (fun F T => B F → L F T) →
          delivers (oneSource d R) (productTests d R) i (fun F T => ¬ B F → L F T) →
          delivers (oneSource d R) (productTests d R) j L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ L, answersAt d R (oneSource d R) L →
            ∀ i b, rpow_at Q e o t i b → ∀ S, SameViews Q S →
              (∀ U, level b S U → level d R U) → binary d R (level b S) →
              delivers (oneSource d R) (productTests d R) i (fun F T => finds b S F → L F T)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j → ∀ L, soluble d R L →
              delivers (oneSource d R) (productTests d R) j L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j →
              tasks t d R (fun m S V => productCheck d R m S V j ∧
                productMake d R m S V j ∧ productDecide d R m S V j)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ R, SameViews Q R →
          (∃ P, atScale t (computed (contactSize t R)) P contactCheck ∧
            ¬ atScale t (computed (contactSize t R)) P contactMake ∧
            ¬ atScale t (computed (contactSize t R)) P contactDecide) ∧
          (∀ P, works t P (byDepth productCheck) (baseBudget (contactSize t R)) ∧
            works t P (byDepth productMake) (baseBudget (contactSize t R)) ∧
            works t P (byDepth productDecide) (baseBudget (contactSize t R))) ∧
          ∀ P, atScale t (computed (contactSize t R)) P productCheck ∧
            atScale t (computed (contactSize t R)) P productMake ∧
            atScale t (computed (contactSize t R)) P productDecide) ∧
       (∀ x, IntrinsicSum Q e e x → ∃ y z, triangle x y z) ∧
       (∃ x, IntrinsicSum Q e e x ∧ (∃ y z, triangle x y z) ∧
          ∀ a b c, triangle a b c →
            (¬ ∃ u, Q a u ∧ Q b u ∧ Q c u) ∧
            ∀ B : X → Prop, ¬ ((B a ↔ ¬ B b) ∧ (B b ↔ ¬ B c) ∧ (B c ↔ ¬ B a))) ∧
       (∀ d R T, named T → oneSource d R (fun A => contact A T) ∧
          ∀ A, level d R A → (contact A T ↔ equal A T)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ J, normalized d Q J → ∀ U, named U → equal (J U) (atStage t n U)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          normalized d Q (atStage t n) ∧
          ∃ J, cycles n J ∧ ∀ U, named U → equal (J U) (atStage t n U)) ∧
       (∀ t, IntrinsicSum Q e e t →
          (∀ U, named U → equal (atStage t o U) U) ∧
          ∀ h, rc_count Q e o h → (∀ U, named U → named (atStage t h U)) ∧
            ∀ j, IntrinsicSum Q h e j → ∀ U, named U →
              equal (atStage t j U) (tie Q (atStage t h U))) ∧
       (∀ S, SameViews Q S → ∃ j, Contact.A Q e j ∧ S e j ∧
          ∀ t h b, rpow_at Q e o t h b →
            ∀ U, atStage t h U e j ↔ level b S U) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ J, cycles n J → ∀ i j, (∀ U, named U → ¬ J U i j) ∨
            ∃ S, SameViews Q S ∧ ∀ U, named U → (J U i j ↔ level d S U)) ∧
       (∀ d R b S, (∀ A, level b S A → level d R A) →
          ∀ F T, appears d R F T → (level b S T ↔ ∃ A, level d R A ∧ level b S A ∧ F A)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R J, (∀ B, J B → respectsMarks d R B) →
          ∀ h V, inquiries (oneSource d R) J h V →
          ∀ b, rpow_at Q e o t h b → ∀ S, SameViews Q S →
            ∃ code : ((X → X → Prop) → Prop) → X → X → Prop,
              (∀ F, oneSource d R F → level b S (code F)) ∧
              ∀ F G, oneSource d R F → oneSource d R G →
                (sameOn d R F G → equal (code F) (code G)) ∧
                (equal (code F) (code G) → equal (V F) (V G))) ∧
       (∀ d R J i j B, (∀ U, named U → named (J U)) → observes d R J i j B → respectsMarks d R B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (∀ T, named T → level d R T ∨ ¬ level d R T) ∧
            ∀ B, sourceTests t d R B → respectsMarks d R B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ J i j B, (∀ U, blank U → blank (J U)) → observes d R J i j B →
             ∀ T, named T → J T i j → level d R T) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ h b, rpow_at Q e o t h b → ∀ J, cycles h J → ∀ i j B,
            observes d R J i j B →
              (∀ F, oneSource d R F → ¬ B F) ∨
              ∃ S, SameViews Q S ∧ (∀ A, level b S A → level d R A) ∧
                ¬ ro_less Q e o n h ∧
                (∀ F, oneSource d R F → (B F ↔ ∃ A, level d R A ∧ level b S A ∧ F A)) ∧
                ∃ z, Contact.A Q e z ∧ observes d R (atStage t h) e z B) ∧
       (∀ d R S, SameViews Q S → ∃ j, Contact.A Q e j ∧
          ∀ t h b, rpow_at Q e o t h b → (∀ A, level b S A → level d R A) →
            observes d R (atStage t h) e j (fun F => ∃ A, level d R A ∧ level b S A ∧ F A)) ∧
       (∀ t d R h L, returnsFrom t d R h L → delivers (oneSource d R) (sourceTests t d R) h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ i j B (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop), rc_count Q e o i → IntrinsicSum Q i e j → reading t d R i B →
              returnsFrom t d R i (fun F T => B F → L F T) →
              returnsFrom t d R i (fun F T => ¬ B F → L F T) → returnsFrom t d R j L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ L, answersAt d R (oneSource d R) L →
            ∀ i b, rpow_at Q e o t i b → ∀ S, SameViews Q S →
              (∀ U, level b S U → level d R U) →
              returnsFrom t d R i (fun F T => finds b S F → L F T)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ L, labelsHere d R L → answersAt d R (oneSource d R) L ∧ misses d R (oneSource d R) L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j → ∀ L, labelsHere d R L → returnsFrom t d R j L) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R J, (∀ B, J B → respectsMarks d R B) →
          ∀ h L, rc_count Q e o h → delivers (oneSource d R) J h L → labelsHere d R L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j → ∀ L,
              (labelsHere d R L ↔ returnsFrom t d R j L) ∧
              (returnsFrom t d R j L ↔
                ∃ J h, (∀ B, J B → respectsMarks d R B) ∧ rc_count Q e o h ∧ delivers (oneSource d R) J h L)) ∧
       (∀ d R, (∀ U, contactRecords d R U → named U) ∧
          ∀ U V, contactRecords d R U → contactRecords d R V →
            (sameOn d R (fun A => contact A U) (fun A => contact A V) ↔ equal U V)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j → ∀ J, (∀ B, J B → respectsMarks d R B) →
              ∀ h, rc_count Q e o h → delivers (oneSource d R) J h (appears d R) →
                ¬ ro_less Q e o h j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j →
              returnsFrom t d R j (appears d R) ∧
              ∀ J, (∀ B, J B → respectsMarks d R B) →
                ∀ h, rc_count Q e o h → delivers (oneSource d R) J h (appears d R) →
                  ¬ ro_less Q e o h j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ h J, cycles h J → ∀ i j, settles d R J i j ↔
              ∀ U, named U → (J U i j ↔ level d R U)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (∃ j, Contact.A Q e j ∧ observes d R (atStage t n) e j (finds d R)) ∧
            ∀ h, (∃ J i j, cycles h J ∧ settles d R J i j) ↔ SameRow Q h n) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ u R B, (∃ J i j, cycles n J ∧ observes u R J i j B) ↔ reading t u R n B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j → tasks t d R (fun m S V =>
              sourceCheck t d R m S V j ∧ sourceMake t d R m S V j ∧ sourceDecide t d R m S V j)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          (∀ P, works t P (byDepth (sourceCheck t)) (baseBudget (contactSize t R)) ∧
            works t P (byDepth (sourceMake t)) (baseBudget (contactSize t R)) ∧
            works t P (byDepth (sourceDecide t)) (baseBudget (contactSize t R))) ∧
          ∀ P, atScale t (computed (contactSize t R)) P (sourceCheck t) ∧
            atScale t (computed (contactSize t R)) P (sourceMake t) ∧
            atScale t (computed (contactSize t R)) P (sourceDecide t)) ∧
       (∃ t, IntrinsicSum Q e e t ∧
          (∀ U, named U → equal (atStage t o U) U) ∧
          (∀ h, rc_count Q e o h → (∀ U, named U → named (atStage t h U)) ∧
            ∀ j, IntrinsicSum Q h e j → ∀ U, named U →
              equal (atStage t j U) (tie Q (atStage t h U))) ∧
          ∀ R, SameViews Q R →
            (∀ n d, rpow_at Q e o t n d →
              (∃ x, Contact.A Q e x ∧ observes d R (atStage t n) e x (finds d R)) ∧
              (∀ h, (∃ J i j, cycles h J ∧ settles d R J i j) ↔ SameRow Q h n) ∧
              ∃ j, IntrinsicSum Q n e j ∧ contactSize t R n j ∧
                returnsFrom t d R j (appears d R) ∧
                (∀ J, (∀ B, J B → respectsMarks d R B) →
                  ∀ h, rc_count Q e o h → delivers (oneSource d R) J h (appears d R) →
                    ¬ ro_less Q e o h j) ∧
                ∀ L, returnsFrom t d R j L ↔
                  ∃ J h, (∀ B, J B → respectsMarks d R B) ∧ rc_count Q e o h ∧
                    delivers (oneSource d R) J h L) ∧
            (∃ P, atScale t (computed (contactSize t R)) P contactCheck ∧
              ¬ atScale t (computed (contactSize t R)) P contactMake ∧
              ¬ atScale t (computed (contactSize t R)) P contactDecide) ∧
            ∀ P, atScale t (computed (contactSize t R)) P (sourceCheck t) ∧
              atScale t (computed (contactSize t R)) P (sourceMake t) ∧
              atScale t (computed (contactSize t R)) P (sourceDecide t)) ∧
       (∀ d, rc_count Q e o d → ∀ R, SameViews Q R → ∀ i j,
            (∀ F, ¬ raw d R F i j) ∨ ∃ A, level d R A ∧ ∀ F, stable F → (raw d R F i j ↔ F A)) ∧
       (∀ d R U V, fixedLive U → poolImage d R V →
          poolImage d R (fun F => ReadThrough Q (U F) (V F))) ∧
       (∀ d R W, poolForm d R W → poolForm d R (fun F => flip (W F))) ∧
       (∀ d R W, fixedLive W ∨ poolImage d R W → rightRow W) ∧
       (∀ d R U V, poolImage d R U → rightRow V →
          onlySingle d R (fun F => ReadThrough Q (U F) (V F))) ∧
       (∀ d R U V, poolForm d R U → poolForm d R V →
          poolForm d R (fun F => ReadThrough Q (U F) (V F))) ∧
       (∀ d R W, poolTerm d R W → poolForm d R W) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F, binary d R F →
            (finds d R F ∨ ¬ finds d R F) ∧ (sparse d R F ∨ ¬ sparse d R F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧
            ∀ F, binary d R F → (diag (raw d R F) e j ↔ sparse d R F ∧ finds d R F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (∀ B, markTests d R B → poolTests d R B) ∧
            poolTests d R (fun F => sparse d R F ∧ finds d R F) ∧
            ∀ F, binary d R F →
              (sparse d R F ∧ finds d R F) ∨ ¬ (sparse d R F ∧ finds d R F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ B, poolTests d R B → splits d R B) ∧
       (∀ d R C J, C off → (∀ F, C F → binary d R F) → (∀ B, J B → splits d R B) →
          ∀ h V, inquiries C J h V → guards d R C h V) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h →
            (poolBound d R (binary d R) h ↔ ¬ ro_less Q e o h d)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            ∀ h, rc_count Q e o h → delivers C (poolTests d R) h (returnBit d R) → poolBound d R C h) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C h L,
            delivers C (markTests d R) h L → delivers C (poolTests d R) h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, (∀ F, C F → binary d R F) →
            ∀ h, rc_count Q e o h → poolBound d R C h → delivers C (poolTests d R) h (returnBit d R)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h →
            (∀ C, basic d R C → (∀ F, C F → binary d R F) →
              (delivers C (poolTests d R) h (returnBit d R) ↔ poolBound d R C h)) ∧
            (delivers (binary d R) (poolTests d R) h (returnBit d R) ↔ ¬ ro_less Q e o h d) ∧
            inputSize t R n d) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R,
          (∀ A, level d R A → ∃ U V, level m R U ∧ level m R V ∧ root A U ∧ root A V ∧
            ¬ equal U V ∧ ∀ W, root A W → equal U W ∨ equal V W) ∧
          ∀ F, binary d R F → binary m R (siblings F) ∧
            (finds m R (siblings F) ↔ finds d R F) ∧
            (sparse m R (siblings F) ↔ ¬ finds d R F)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R A, level d R A →
          (∃ j, Contact.A Q e j ∧ ∀ F, binary d R F → (raw d R F e j ↔ F A)) ∧
          ∀ U, root A U → ∃ j, Contact.A Q e j ∧
            ∀ F, binary d R F → (bothChildren m R F e j ↔ F A)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R F G, binary d R F → binary d R G →
          (equal (bothChildren m R F) (bothChildren m R G) ↔ sameOn d R F G) ∧
          (equal (raw d R F) (raw d R G) ↔ sameOn d R F G)) ∧
       (∀ d, rc_count Q e o d → ∀ R, SameViews Q R → ∀ B, childTests d R B →
          (∀ F, binary d R F → B F) ∨ (∀ F, binary d R F → ¬ B F) ∨
          ∃ A, level d R A ∧ ∀ F, binary d R F → (B F ↔ F A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, (∀ F, C F → binary d R F) →
            readsParents d R C (childTests d R)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R, SameViews Q R →
          (∀ i j, (∀ F, binary d R F → ¬ raw d R F i j) ∨
            ∃ k, Contact.A Q e k ∧ ∀ F, binary d R F → (raw d R F i j ↔ bothChildren m R F e k)) ∧
          (∀ i j, (∀ F, binary d R F → ¬ bothChildren m R F i j) ∨
            ∃ k, Contact.A Q e k ∧ ∀ F, binary d R F → (bothChildren m R F i j ↔ raw d R F e k))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R W, poolTerm m R W →
          (fixedLive W ∨ ∀ F, binary d R F → ¬ SameViews Q (W (siblings F))) ∧
          ∀ F G, binary d R F → binary d R G → named (W (siblings F)) → named (W (siblings G)) →
            equal (W (siblings F)) (W (siblings G))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ m, IntrinsicSum Q d d m →
            ¬ ∃ W, poolTerm m R W ∧ ∀ F, oneSource d R F →
              equal (W (siblings F)) (raw d R F)) ∧
       (∀ h J, cycles h J → ∀ d R, poolTerm d R (fun F => J (raw d R F))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h → ∀ B, reading t d R h B →
            ∃ E, poolTests d R E ∧ ∀ F, oneSource d R F → (E F ↔ B F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h L,
            returnsFrom t d R h L → delivers (oneSource d R) (poolTests d R) h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h → ∀ L,
            delivers (oneSource d R) (childTests d R) h L ↔
            delivers (oneSource d R) (allTests d R) h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j, IntrinsicSum Q n e j →
            tasks t d R (fun m S V =>
              (parentCheck d R m S V j ∧ parentMake d R m S V j ∧ parentDecide d R m S V j) ∧
              ∀ h, rc_count Q e o h →
                (childCheck d R m S V h ↔ contactCheck d R m S V h) ∧
                (childMake d R m S V h ↔ contactMake d R m S V h) ∧
                (childDecide d R m S V h ↔ contactDecide d R m S V h))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          (∀ P, atScale t (computed (contactSize t R)) P parentCheck ∧
            atScale t (computed (contactSize t R)) P parentMake ∧
            atScale t (computed (contactSize t R)) P parentDecide) ∧
          ∃ P, atScale t (computed (contactSize t R)) P childCheck ∧
            ¬ atScale t (computed (contactSize t R)) P childMake ∧
            ¬ atScale t (computed (contactSize t R)) P childDecide) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ R, SameViews Q R →
          (∀ n d, rpow_at Q e o t n d →
            (∀ h, rc_count Q e o h →
              (∀ C, basic d R C → (∀ F, C F → binary d R F) →
                (delivers C (poolTests d R) h (returnBit d R) ↔ poolBound d R C h)) ∧
              (delivers (binary d R) (poolTests d R) h (returnBit d R) ↔ ¬ ro_less Q e o h d) ∧
              inputSize t R n d) ∧
            ∃ m j, IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧ contactSize t R n j ∧
              (∀ F G, binary d R F → binary d R G →
                (equal (bothChildren m R F) (bothChildren m R G) ↔ equal (raw d R F) (raw d R G))) ∧
              (∀ i k, (∀ F, binary d R F → ¬ raw d R F i k) ∨
                ∃ x, Contact.A Q e x ∧ ∀ F, binary d R F → (raw d R F i k ↔ bothChildren m R F e x)) ∧
              (∀ i k, (∀ F, binary d R F → ¬ bothChildren m R F i k) ∨
                ∃ x, Contact.A Q e x ∧ ∀ F, binary d R F → (bothChildren m R F i k ↔ raw d R F e x)) ∧
              (¬ ∃ W, poolTerm m R W ∧ ∀ F, oneSource d R F → equal (W (siblings F)) (raw d R F)) ∧
              (∀ B, childTests d R B →
                (∀ F, binary d R F → B F) ∨ (∀ F, binary d R F → ¬ B F) ∨
                ∃ A, level d R A ∧ ∀ F, binary d R F → (B F ↔ F A)) ∧
              tasks t d R (fun b S V =>
                parentCheck d R b S V j ∧ parentMake d R b S V j ∧ parentDecide d R b S V j)) ∧
          (∀ P, atScale t (computed (contactSize t R)) P parentCheck ∧
            atScale t (computed (contactSize t R)) P parentMake ∧
            atScale t (computed (contactSize t R)) P parentDecide) ∧
          ∃ P, atScale t (computed (contactSize t R)) P childCheck ∧
            ¬ atScale t (computed (contactSize t R)) P childMake ∧
            ¬ atScale t (computed (contactSize t R)) P childDecide) ∧
       ((∀ U, SameViews Q U → equal (memberSquare U) (square U)) ∧
        (∀ F T, equal T (mergedTables F) → ∀ i j,
          memberSquare T i j ↔ ∃ U, F U ∧ memberSquare U i j) ∧
        respectsPools memberSquare ∧
        ∀ H, respectsPools H → ∀ F, (∀ U, F U → SameViews Q U) →
          ∀ T, equal T (mergedTables F) → equal (H T) (memberSquare T)) ∧
       (∀ H, respectsPools H → ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R F T, equal T (raw m R F) → equal (H T) (raw d R (lowerMarks F))) ∧
       (∀ H, respectsPools H → ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R F, stable F → equal (H (bothChildren m R F)) (raw d R F)) ∧
       (∀ H, respectsPools H → ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R F, binary m R F →
            equal (H (raw m R F)) (raw d R (lowerMarks F)) ∧
            (equal (bothChildren m R (lowerMarks F)) (raw m R F) ↔ invariantMarks m R F (Links K))) ∧
       (∀ H, respectsPools H → ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R A, level d R A → ∃ i j k, Contact.A Q e i ∧ Contact.A Q e j ∧ Contact.A Q e k ∧
            ∀ F, stable F →
              (H (raw m R F) e i ↔ lowerMarks F A) ∧
              (lowerMarks F A ↔ raw m R F e j ∨ raw m R F e k)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R A, level d R A →
          ¬ poolTests m R (fun F => lowerMarks F A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ H, respectsPools H → ∃ J, memberSteps H n J ∧
            ∀ R, SameViews Q R → ∀ F T, equal T (raw d R F) →
              ∀ i j, J T i j ↔ finds d R F ∧ R i j) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ H, respectsPools H → ∀ h J, memberSteps H h J →
          ∃ b, rpow_at Q e o t h b ∧ ∀ U, SameViews Q U → level b (J U) U) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ H, respectsPools H → ∀ h J, memberSteps H h J →
            ∀ i j, (∀ A, level d R A → J (raw d R (point A)) i j) → ¬ ro_less Q e o h n) ∧
       (∃ H, respectsPools H ∧
          (∀ G, respectsPools G → ∀ F, (∀ U, F U → SameViews Q U) →
            ∀ T, equal T (mergedTables F) → equal (G T) (H T)) ∧
          (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
            ∃ J, memberSteps H n J ∧ ∀ R, SameViews Q R →
              (∀ F T, equal T (raw d R F) → ∀ i j, J T i j ↔ finds d R F ∧ R i j) ∧
              (∃ j, Contact.A Q e j ∧ ∀ F, J (raw d R F) e j ↔ finds d R F) ∧
              ∀ G, respectsPools G → ∀ h V, memberSteps G h V →
                ∀ i j, (∀ A, level d R A → V (raw d R (point A)) i j) → ¬ ro_less Q e o h n) ∧
          ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R,
            (∀ F, stable F → equal (H (bothChildren m R F)) (raw d R F)) ∧
            (∀ F, binary m R F →
              (equal (bothChildren m R (lowerMarks F)) (raw m R F) ↔ invariantMarks m R F (Links K))) ∧
            ∀ A, level d R A →
              (∃ i j k, Contact.A Q e i ∧ Contact.A Q e j ∧ Contact.A Q e k ∧
                ∀ F, stable F →
                  (H (raw m R F) e i ↔ lowerMarks F A) ∧
                  (lowerMarks F A ↔ raw m R F e j ∨ raw m R F e k)) ∧
              ¬ poolTests m R (fun F => lowerMarks F A)) ∧
       (∀ A, SameViews Q A → ∀ i j, move A i j → sameKind i j) ∧
       (∀ S, flat S → (∀ i j, move S i j → Origin Q j) ∧
          ∀ i, (∀ j, ¬ S i j) ∨ (∃ j, S i j)) ∧
       ((blocked (SameRow Q) ∧ blocked (Contact.A Q))) ∧
       (∀ A B, SameViews Q A → blocked B → blocked (ReadThrough Q A B)) ∧
       (∀ A B, SameViews Q A → flat B → equal (ReadThrough Q A B) B) ∧
       (∀ d R W, matchForm d R W → matchForm d R (fun F => flip (W F))) ∧
       (∀ d R W, poolImage d R W → ∀ F,
          (¬ finds d R F → ∀ i z, move (W F) i z ↔ Origin Q z) ∧
          (finds d R F → ¬ sparse d R F →
            ∀ i z, move (W F) i z ↔ Origin Q i ∧ Origin Q z)) ∧
       (∀ d R W, poolImage d R W ∨ steady d R W →
          ∀ C, batch d R C → ∃ I, kindBit I ∧
          ∀ F, C F → ∀ i z, move (W F) i z ↔ I i ∧ Origin Q z) ∧
       (∀ d R W, matchForm d R W →
          ∀ C, batch d R C → ∃ I, kindBit I ∧
          ∀ F, C F → ∀ z, Origin Q z → ∀ j, W F z j ↔ I j) ∧
       (∀ d R U V, matchForm d R U → matchForm d R V →
          matchForm d R (fun F => ReadThrough Q (U F) (V F))) ∧
       (∀ d R W, matchTerm d R W → matchForm d R W) ∧
       (∀ T i,
          (∀ z, ReadThrough Q T (SameRow Q) i z ↔ move T i z) ∧
          (∀ S j, ReadThrough Q T S i j ↔ ∃ z, ReadThrough Q T (SameRow Q) i z ∧ S z j) ∧
          (ReadThrough Q T (SameRow Q) i o ↔ ∀ k, ¬ T i k) ∧
          (ReadThrough Q (ReadThrough Q T (SameRow Q)) (SameRow Q) i o ↔ ¬ ∃ z, move T i z)) ∧
       (∀ d R F,
          (ReadThrough Q (raw d R F) (SameRow Q) e o ↔ ¬ finds d R F) ∧
          (ReadThrough Q (ReadThrough Q (raw d R F) (SameRow Q)) (SameRow Q) e o ↔ ¬ sparse d R F)) ∧
       (∀ d, rc_count Q e o d → ∀ R, SameViews Q R →
          ∀ C, (∀ F, C F → binary d R F) → splitTests d R C (matchTests d R)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            matchTests d R (fun F => ¬ finds d R F) ∧ matchTests d R (finds d R)) ∧
       (∀ d R C h L, delivers C (childTests d R) h L → delivers C (matchTests d R) h L) ∧
       (∀ d R C J, basic d R C → (∀ F, C F → binary d R F) →
          splitTests d R C J → ∀ h V, inquiries C J h V →
            ∃ H k T, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧
              ¬ ro_less Q e o h k ∧ indexed k H ∧
              ∀ F, C F → finds d R F → (∀ A, H A → ¬ F A) → equal T (V F)) ∧
       (∀ d R b S, rc_count Q e o b → SameViews Q S →
          (∀ A, level b S A → level d R A) → legal d R d R (portion b S) ∧
          ∀ A, level d R A → level b S A ∨ ¬ level b S A) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ¬ SameRow Q n o → ∀ R, SameViews Q R → ∃ b j S T,
            rpow_at Q e o t j b ∧ IntrinsicSum Q b b d ∧ SameViews Q S ∧ SameViews Q T ∧
            ∀ A, (level d R A ↔ level b S A ∨ level b T A) ∧ ¬ (level b S A ∧ level b T A)) ∧
       (∀ d, rc_count Q e o d → ∀ R b S, (∀ A, level b S A → level d R A) →
          ∀ B, markTests b S B → matchTests d R B) ∧
       (∀ C J B, J B → delivers C J e (markedBit B)) ∧
       (∀ d, rc_count Q e o d → ∀ R b S, rc_count Q e o b → SameViews Q S →
          (∀ A, level b S A → level d R A) → legal d R d R (portion b S) ∧
          matchCheck d R d R (portion b S) e) ∧
       (∀ d, rc_count Q e o d → ∀ R b S, (∀ A, level b S A → level d R A) →
          ∀ h, rc_count Q e o h → ∀ L, plan b S (oneSource d R) h L →
            delivers (oneSource d R) (matchTests d R) h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j b, rpow_at Q e o t j b → ∀ S, SameViews Q S →
              (∀ A, level b S A → level d R A) → ∀ h, rc_count Q e o h →
              (¬ ro_less Q e o h b → matchDecide d R d R (portion b S) h) ∧
              ∀ p, IntrinsicSum Q p e b → ¬ ro_less Q e o h p →
                matchMake d R d R (portion b S) h) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ h, rc_count Q e o h → ∀ L, delivers (oneSource d R) (matchTests d R) h L →
              unseen d R h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j b, rpow_at Q e o t j b → ∀ S, SameViews Q S →
              (∀ A, level b S A → level d R A) →
              ∀ p, rc_count Q e o p → IntrinsicSum Q p e b →
              ∀ h, rc_count Q e o h →
                (matchMake d R d R (portion b S) h ↔ ¬ ro_less Q e o h p)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j b, rpow_at Q e o t j b → ∀ S T, SameViews Q S → SameViews Q T →
            halves d R b S T → ∀ h, rc_count Q e o h →
              (matchDecide d R d R (portion b S) h ↔ ¬ ro_less Q e o h b)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            matchDecide d R d R identityTask e ∧
            (¬ SameRow Q n o → ∃ b j p S T, rpow_at Q e o t j b ∧ IntrinsicSum Q b b d ∧
              rc_count Q e o p ∧ IntrinsicSum Q p e b ∧ SameViews Q S ∧ SameViews Q T ∧
              halves d R b S T ∧ legal d R d R (portion b S) ∧ matchCheck d R d R (portion b S) e ∧
              ∀ h, rc_count Q e o h →
                (matchDecide d R d R (portion b S) h ↔ ¬ ro_less Q e o h b) ∧
                (matchMake d R d R (portion b S) h ↔ ¬ ro_less Q e o h p))) ∧
       (∀ k a m p b d, rc_count Q e o k → IntrinsicSum Q k e a → IntrinsicSum Q a a m →
          rc_count Q e o p → IntrinsicSum Q p e b → IntrinsicSum Q b b d →
          ro_less Q e o m d → ro_less Q e o k p) ∧
       (∀ L B, generated L B →
          generated L (twiceNext B) ∧
          ∀ n k h, rc_count Q e o k → rc_count Q e o h → B n k h →
            ∃ a m z, IntrinsicSum Q k e a ∧ IntrinsicSum Q a a m ∧
              rc_count Q e o m ∧ rc_count Q e o z ∧ twiceNext B n m z) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R → ∀ B,
          generated (computed (contactSize t R)) B →
          ∃ n d V, rpow_at Q e o t n d ∧ legal d R d R V ∧ matchCheck d R d R V e ∧
            ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h →
              ¬ matchMake d R d R V k ∧ ¬ matchDecide d R d R V k) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          ∃ P, atScale t (computed (contactSize t R)) P matchCheck ∧
            ¬ atScale t (computed (contactSize t R)) P matchMake ∧
            ¬ atScale t (computed (contactSize t R)) P matchDecide) ∧
       (∀ B, ((∀ T i z, ReadThrough Q T B i z ↔ move T i z) ↔
          equal (ReadThrough Q Q B) (SameRow Q)) ∧
          ((∀ i j, SameRow Q i j → ∀ z, B i z ↔ B j z) →
            ((∀ T i z, ReadThrough Q T B i z ↔ move T i z) ↔ equal B (SameRow Q)))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R F, binary d R F →
          (∀ z, move (bothChildren m R F) e z ↔ ¬ finds d R F ∧ Origin Q z) ∧
          ∀ B j, ReadThrough Q (bothChildren m R F) B e j ↔
            ¬ finds d R F ∧ ∃ z, Origin Q z ∧ B z j) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          (∀ n d, rpow_at Q e o t n d →
            matchTests d R (fun F => ¬ finds d R F) ∧ matchTests d R (finds d R) ∧
            splitTests d R (binary d R) (matchTests d R) ∧
            matchDecide d R d R identityTask e ∧
            (¬ SameRow Q n o → ∃ b j p S T, rpow_at Q e o t j b ∧ IntrinsicSum Q b b d ∧
              rc_count Q e o p ∧ IntrinsicSum Q p e b ∧ SameViews Q S ∧ SameViews Q T ∧
              halves d R b S T ∧ legal d R d R (portion b S) ∧ matchCheck d R d R (portion b S) e ∧
              ∀ h, rc_count Q e o h →
                (matchDecide d R d R (portion b S) h ↔ ¬ ro_less Q e o h b) ∧
                (matchMake d R d R (portion b S) h ↔ ¬ ro_less Q e o h p))) ∧
          ∃ P, atScale t (computed (contactSize t R)) P parentCheck ∧
            atScale t (computed (contactSize t R)) P parentMake ∧
            atScale t (computed (contactSize t R)) P parentDecide ∧
            atScale t (computed (contactSize t R)) P matchCheck ∧
            ¬ atScale t (computed (contactSize t R)) P matchMake ∧
            ¬ atScale t (computed (contactSize t R)) P matchDecide) ∧
       (∀ x t, Q x t → ∃ u v, Q x u ∧ Q x v ∧
          ¬ SameRow Q t u ∧ ¬ SameRow Q t v ∧ ¬ SameRow Q u v) ∧
       (∀ x y t u v, Q x t → Q x u → Q x v → gate y t → gate y u → gate y v →
          ¬ SameRow Q t u → ¬ SameRow Q t v → ¬ SameRow Q u v →
          SameRow Q x y ∨ IntrinsicSum Q x y o) ∧
       (∀ x y, (∃ t, Q x t) → (∀ i, Q x i → gate y i) →
          SameRow Q x y ∨ IntrinsicSum Q x y o) ∧
       (∀ x y, SameRow gate x y ↔ SameRow Q x y ∨ IntrinsicSum Q x y o) ∧
       (∀ x y, Contact.A gate x y ↔ Contact.A Q x y) ∧
       (∀ i j, (gate i j → gate j i) ∧ (twin Q i j ↔ gate i j)) ∧
       (∀ i j, Q i j → ¬ Links K i j) ∧
       (∀ i j, gate i j → ∃ z, SameRow gate j z ∧ Q i z) ∧
       (∀ x y t u v, gate x t → gate x u → gate x v → gate y t → gate y u → gate y v →
          ¬ SameRow gate t u → ¬ SameRow gate t v → ¬ SameRow gate u v → SameRow gate x y) ∧
       (∀ x t u, gate x t → gate x u → ¬ SameRow gate t u →
          ∃ y, gate y t ∧ gate y u ∧ ¬ SameRow gate x y) ∧
       (∀ x, (∃ j, gate x j) →
          ∃ t u v, gate x t ∧ gate x u ∧ gate x v ∧ ¬ SameRow gate t u ∧
            ¬ SameRow gate t v ∧ ¬ SameRow gate u v ∧
            ∃ y, gate y t ∧ gate y u ∧ ¬ SameRow gate x y) ∧
       (∀ A B, (SameViews gate A ∨ blank A) → (SameViews gate B ∨ blank B) →
          ∀ i j, ReadThrough gate A B i j ↔
            ∃ z t u v, A i t ∧ A i u ∧ A i v ∧ gate z t ∧ gate z u ∧ gate z v ∧
              ¬ SameRow gate t u ∧ ¬ SameRow gate t v ∧ ¬ SameRow gate u v ∧ B z j) ∧
       (∀ U i x, move U i x → ∀ j, twin U i j ↔ gate x j) ∧
       (∀ U, SameViews Q U → SameViews gate (twin U)) ∧
       (∀ U, SameViews Q U → ∀ B,
          ((∀ i j, Q i j → B i j) ∧ SameViews B (twin U) ↔ equal B gate)) ∧
       (∀ U V, SameViews Q U → SameViews Q V →
          equal (ReadThrough gate (twin U) (twin V)) (twin (ReadThrough Q U V))) ∧
       (∀ A B C E, represents A B → represents C E →
          represents (ReadThrough Q A C) (ReadThrough gate B E)) ∧
       (∀ A B, represents A B → represents (flip A) (flip B)) ∧
       (∀ A B, represents A B ↔
          named A ∧ ∀ i j, B i j ↔ ∃ U, root A U ∧ U i j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ m, IntrinsicSum Q d d m →
            ∀ F, oneSource d R F → represents (raw d R F) (bothChildren m R F)) ∧
       (∀ U, SameViews Q U → ∀ i j, U i j → ∀ A B, represents A B →
          (B i j ↔ equal (ReadThrough Q U U) A)) ∧
       (∀ i j,
          (∃ x y, ∀ A B, represents A B → (A i j ↔ B x y)) ∧
          (∃ x y, ∀ A B, represents A B → (B i j ↔ A x y))) ∧
       (∀ h, rc_count Q e o h ↔ ∃ J, twinSteps h J) ∧
       (∀ A B C, represents A B → equal A C → represents C B) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ h J, twinSteps h J →
          ∀ A B, represents A B → represents (atStage t h A) (J B)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h → ∀ B, reading t d R h B →
            twinReading d R h B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h L, returnsFrom t d R h L → twinRoute d R h L) ∧
       (∀ A, named A ↔ ∃ B, represents A B ∧
          ∀ C E, represents C E → (equal A C ↔ equal B E)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h,
            (∃ J i j, twinSteps h J ∧ ∀ A B, represents A B → (J B i j ↔ level d R A)) ↔
              SameRow Q h n) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ B, twinTests d R B → respectsMarks d R B) ∧
       (∀ d R h L, twinRoute d R h L → delivers (oneSource d R) (twinTests d R) h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j, IntrinsicSum Q n e j →
            (∀ L, labelsHere d R L ↔ twinRoute d R j L) ∧
            twinRoute d R j (appears d R) ∧
            ∀ h, rc_count Q e o h → delivers (oneSource d R) (twinTests d R) h (appears d R) →
              ¬ ro_less Q e o h j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j b, rpow_at Q e o t j b → ∀ S, SameViews Q S →
            (∀ A, level b S A → level d R A) →
            twinReading d R j (fun F => finds d R (portion b S F))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ¬ SameRow Q n o → ∃ b j p S T, rpow_at Q e o t j b ∧
            IntrinsicSum Q b b d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e b ∧
            SameViews Q S ∧ SameViews Q T ∧ halves d R b S T ∧ legal d R d R (portion b S) ∧
            matchCheck d R d R (portion b S) e ∧
            (∀ h, rc_count Q e o h →
              (matchDecide d R d R (portion b S) h ↔ ¬ ro_less Q e o h b) ∧
              (matchMake d R d R (portion b S) h ↔ ¬ ro_less Q e o h p)) ∧
            twinReading d R j (fun F => finds d R (portion b S F)) ∧
            decision (oneSource d R) (twinTests d R) e d R (portion b S)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j, IntrinsicSum Q n e j → tasks t d R (fun m S V =>
            twinCheck d R m S V j ∧ twinMake d R m S V j ∧ twinDecide d R m S V j)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          (∀ P, works t P (byDepth twinCheck) (baseBudget (contactSize t R)) ∧
            works t P (byDepth twinMake) (baseBudget (contactSize t R)) ∧
            works t P (byDepth twinDecide) (baseBudget (contactSize t R))) ∧
          ∀ P, atScale t (computed (contactSize t R)) P twinCheck ∧
            atScale t (computed (contactSize t R)) P twinMake ∧
            atScale t (computed (contactSize t R)) P twinDecide) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          (∀ n d, rpow_at Q e o t n d → ∀ m, IntrinsicSum Q d d m →
            (∀ F, oneSource d R F →
              (blank (bothChildren m R F) ↔ ¬ finds d R F) ∧
              (finds d R F → ∀ H, ((∀ i j, Q i j → H i j) ∧
                SameViews H (bothChildren m R F) ↔ equal H gate))) ∧
            ∀ j, IntrinsicSum Q n e j → contactSize t R n j ∧
              twinRoute d R j (appears d R) ∧
              (∀ h, rc_count Q e o h → delivers (oneSource d R) (twinTests d R) h (appears d R) →
                ¬ ro_less Q e o h j) ∧
              tasks t d R (fun b S V =>
                twinCheck d R b S V j ∧ twinMake d R b S V j ∧ twinDecide d R b S V j)) ∧
          ∃ P, atScale t (computed (contactSize t R)) P matchCheck ∧
            ¬ atScale t (computed (contactSize t R)) P matchMake ∧
            ¬ atScale t (computed (contactSize t R)) P matchDecide ∧
            works t P (byDepth twinCheck) (baseBudget (contactSize t R)) ∧
            works t P (byDepth twinMake) (baseBudget (contactSize t R)) ∧
            works t P (byDepth twinDecide) (baseBudget (contactSize t R))) ∧
       (∀ C J i j, rc_count Q e o i → rc_count Q e o j → ¬ ro_less Q e o j i →
          ∀ V, inquiries C J i V → inquiries C J j V) ∧
       (∀ h i, rc_count Q e o h → within h i → ∃ a, rc_count Q e o a ∧ IntrinsicSum Q a i h) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ F, oneSource d R F →
              equal (atStage t h (raw d R F)) (raw q R (partMark d R b F))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ S, level q R S →
              twinReading d R h (fun F => finds b S F) ∧
              (∀ F, partMark d R b F S ↔ finds b S F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ B, twinReading d R h B →
              (∀ F, oneSource d R F → ¬ B F) ∨
              ∃ S, level q R S ∧ ∀ F, oneSource d R F → (B F ↔ finds b S F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ A, level d R A) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ B, throughStage d R h B →
              ∃ A, level q R A ∧ localTo d R b A B) ∧
       (∀ d R q b J, (∀ B, J B → ∃ A, level q R A ∧ localTo d R b A B) →
          ∀ i V, inquiries (oneSource d R) J i V →
            ∀ p h, rc_count Q e o p → rc_count Q e o h → IntrinsicSum Q h p i →
              ∃ H k W, binary q R H ∧ (∀ A, H A → level q R A) ∧ rc_count Q e o k ∧
                ¬ ro_less Q e o p k ∧ indexed k H ∧ inquiries (oneSource d R) J h W ∧
                ∀ F, oneSource d R F → residue b H F → equal (V F) (W F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h B, throughStage d R h B → respectsMarks d R B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ H, binary d R H → ∀ k p, rc_count Q e o k → rc_count Q e o p →
            ¬ ro_less Q e o p k → indexed k H → ro_less Q e o p d →
              ∃ A, level d R A ∧ ¬ H A) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i V, inquiries (oneSource d R) (throughStage d R h) i V →
              ∀ p l, rc_count Q e o p → rc_count Q e o l → IntrinsicSum Q l p i → ro_less Q e o p q →
                ∃ A W, level q R A ∧ inquiries (oneSource d R) (throughStage d R h) l W ∧
                  ∀ U, contactRecords b A U →
                    equal (V (fun T => contact T U)) (W (fun T => contact T U))) ∧
       (∀ C J V, inquiries C J o V → ∀ F G, equal (V F) (V G)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i, rc_count Q e o i → stageCost d R h i (markedBit (finds d R)) →
              ¬ ro_less Q e o i q) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i, rc_count Q e o i → stageCost d R h i (appears d R) →
              ∀ z, IntrinsicSum Q h q z → ¬ ro_less Q e o i z) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h i j B (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop),
            rc_count Q e o i → IntrinsicSum Q i e j → throughStage d R h B →
            stageCost d R h i (fun F T => B F → L F T) →
            stageCost d R h i (fun F T => ¬ B F → L F T) →
            stageCost d R h j L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ k l, rc_count Q e o k → rc_count Q e o l →
              ∀ H, indexed k H → (∀ A, H A → level q R A) → ∀ i, IntrinsicSum Q l k i →
                ∀ L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop,
                  (∀ A, H A → stageCost d R h l (fun F T => finds b A F → L F T)) →
                  stageCost d R h l (fun F T => residue b H F → L F T) →
                  stageCost d R h i L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i, IntrinsicSum Q h q i →
              ∀ L, labelsHere d R L → stageCost d R h i L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → stageCost d R h q (markedBit (finds d R)) ∧
              ∀ i, rc_count Q e o i → stageCost d R h i (markedBit (finds d R)) → ¬ ro_less Q e o i q) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i, IntrinsicSum Q h q i →
              (∀ L, labelsHere d R L ↔ stageCost d R h i L) ∧
              stageCost d R h i (appears d R) ∧
              ∀ k, rc_count Q e o k → stageCost d R h k (appears d R) → ¬ ro_less Q e o k i) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h → ∀ A, level d R A →
            throughStage d R h (fun F => F A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h →
            legal d R d R identityTask ∧ stagedCheck h d R d R identityTask e) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i, IntrinsicSum Q h q i → tasks t d R (fun m S V =>
              stagedCheck h d R m S V i ∧ stagedMake h d R m S V i ∧ stagedDecide h d R m S V i)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h i z, rc_count Q e o h → rc_count Q e o i →
            IntrinsicSum Q i e z → stagedMake h d R d R identityTask i →
              stageCost d R h z (appears d R)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h b, rpow_at Q e o t h b →
            ∀ A, SameViews Q A → (∀ U, level b A U → level d R U) →
              stageCost d R h h (fun F T => level d R T ∧ (finds b A F → F T))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ p i, rc_count Q e o p → IntrinsicSum Q p e q → IntrinsicSum Q h p i →
              stagedMake h d R d R identityTask i) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ p i z, rc_count Q e o p → IntrinsicSum Q p e q → IntrinsicSum Q h p i →
              IntrinsicSum Q h q z → ∀ k, rc_count Q e o k →
                (stagedMake h d R d R identityTask k ↔ ¬ ro_less Q e o k i) ∧
                (stagedDecide h d R d R identityTask k ↔ ¬ ro_less Q e o k q) ∧
                (stageCost d R h k (appears d R) ↔ ¬ ro_less Q e o k z)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ A B, ¬ equal A B → level t Q B → ∀ i, rc_count Q e o i →
              stagedCheck h d R t Q (extraTask d R A) i → ¬ ro_less Q e o i q) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ C,
          allowedStage t C d o ∧
          (∀ h, within n h → C d h → allowedStage t C d h) ∧
          ∀ h, allowedStage t C d h → ∃ j q b,
            rpow_at Q e o t j q ∧ rpow_at Q e o t h b ∧ IntrinsicSum Q j h n) ∧
       (∀ t C L, atScale t L (unitStage t C) (usingStage t C stagedCheck)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ C L,
          (atScale t L (unitStage t C) (usingStage t C stagedMake) → stageRoom t C L) ∧
          (atScale t L (unitStage t C) (usingStage t C stagedDecide) → stageRoom t C L) ∧
          (passesTo t L (usingStage t C stagedMake) (usingStage t C stagedCheck) → stageRoom t C L)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ C R, SameViews Q R →
          stageRoom t C (computed (contactSize t R)) →
          ∀ P, atScale t (computed (contactSize t R)) P (usingStage t C stagedCheck) ∧
            atScale t (computed (contactSize t R)) P (usingStage t C stagedMake) ∧
            atScale t (computed (contactSize t R)) P (usingStage t C stagedDecide)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ C R, SameViews Q R →
          (passesTo t (computed (contactSize t R)) (usingStage t C stagedCheck) (usingStage t C stagedMake) ↔
            stageRoom t C (computed (contactSize t R))) ∧
          (passesTo t (computed (contactSize t R)) (usingStage t C stagedCheck) (usingStage t C stagedDecide) ↔
            stageRoom t C (computed (contactSize t R))) ∧
          (passesTo t (computed (contactSize t R)) (usingStage t C stagedMake) (usingStage t C stagedCheck) ↔
            stageRoom t C (computed (contactSize t R))) ∧
          (stageSame t C (computed (contactSize t R)) ↔ stageRoom t C (computed (contactSize t R)))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          ¬ stageRoom t (firstHalf t) (computed (contactSize t R))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ L, stageRoom t everyStage L) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          (∃ P, atScale t (computed (contactSize t R)) P (usingStage t (firstHalf t) stagedCheck) ∧
            ¬ atScale t (computed (contactSize t R)) P (usingStage t (firstHalf t) stagedMake) ∧
            ¬ atScale t (computed (contactSize t R)) P (usingStage t (firstHalf t) stagedDecide)) ∧
          (¬ stageSame t (firstHalf t) (computed (contactSize t R))) ∧
          stageSame t everyStage (computed (contactSize t R)) ∧
          ∀ P, atScale t (computed (contactSize t R)) P (usingStage t everyStage stagedCheck) ∧
            atScale t (computed (contactSize t R)) P (usingStage t everyStage stagedMake) ∧
            atScale t (computed (contactSize t R)) P (usingStage t everyStage stagedDecide)) ∧
       (∀ R i j, atGate R i j → SameViews Q R ∧ ∀ A, atGate A i j ↔ equal R A) ∧
       (∀ A B U V, represents A B → represents U V → (equal A U ↔ equal B V)) ∧
       (∀ x y, SameRow gate x y → ∀ i j,
          (∀ A B, represents A B → (B x j ↔ B y j)) ∧ (gateStep i j x ↔ gateStep i j y)) ∧
       (∀ x y, SameRow gate x y → ∀ j,
          (∀ A, atGate A x j ↔ atGate A y j) ∧ ∀ z, gateStep x j z ↔ gateStep y j z) ∧
       (∀ i j z, gateStep i j z → ∀ A B, represents A B → (gateMatch B i j z ↔ B z j)) ∧
       (∀ R i j, atGate R i j →
          (∀ z, gateStep i j z → ∃ A, root R A ∧ atGate A z j) ∧
          (∀ A, root R A → ∃ z, gateStep i j z ∧ atGate A z j) ∧
          ∀ A U x y, gateStep i j x → gateStep i j y → atGate A x j → atGate U y j →
            (equal A U ↔ SameRow gate x y)) ∧
       (∀ R i j, atGate R i j → ∃ x y, gateStep i j x ∧ gateStep i j y ∧
          ¬ SameRow gate x y ∧ (∀ z, gateStep i j z ↔ SameRow gate x z ∨ SameRow gate y z) ∧
          ∀ A B, represents A B → (ReadThrough gate B B i j ↔ B x j ∨ B y j) ∧
            (B x j → ¬ B y j)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ W, gateWalk n W →
          ∀ R i j, atGate R i j → endRows d R W i j) ∧
       (∀ h, rc_count Q e o h ↔ ∃ W, gateWalk h W) ∧
       (∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧ atGate R e j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, twinSteps n J →
          ∀ R i j, atGate R i j → ∀ A B, represents A B → (J B i j ↔ level d R A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ W, gateWalk n W →
          ∀ R i j, atGate R i j → indexedGate d (W i j)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, twinSteps n J → ∀ R i j, atGate R i j →
          ∀ k (H : X → X → X → Prop), rc_count Q e o k →
            (∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
              ∀ A, atGate A x y → atGate A z l) →
            (∀ A B, represents A B → J B i j →
              ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y) →
            ¬ ro_less Q e o k d) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J W, twinSteps n J → gateWalk n W →
          ∀ R i j, atGate R i j → ∀ A B, represents A B →
            (J B i j ↔ ∃ z, W i j z ∧ B z j) ∧
            ∀ x y, W i j x → W i j y → B x j → B y j → SameRow gate x y) ∧
       (∀ i j z, gateStep i j z →
          ∃ a b c, gate z a ∧ gate z b ∧ gate z c ∧ ¬ SameRow gate a b ∧
            ¬ SameRow gate a c ∧ ¬ SameRow gate b c ∧
            ∀ A B, represents A B → B z j → B i a ∧ B i b ∧ B i c) ∧
       (∀ R i j, atGate R i j → ∀ A T, root R A → root A T →
          ∀ x, move T i x → gateStep i j x ∧ atGate A x j) ∧
       (∀ i j x y, gateStep i j x → gateStep i j y → ¬ SameRow gate x y →
          (∀ z, gateStep i j z ↔ SameRow gate x z ∨ SameRow gate y z) ∧
          ∀ A B, represents A B → (ReadThrough gate B B i j ↔ B x j ∨ B y j) ∧ (B x j → ¬ B y j)) ∧
       (∃ lift, orients lift ∧ ∀ f, orients f → ∀ i j,
          ((∀ A B, represents A B → ¬ B i j) ∧ ∀ z, ¬ gateStep i j z) ∨
          ∃ U, SameViews Q U ∧ U i j ∧ (∀ V, SameViews Q V → (V i j ↔ equal U V)) ∧
            ∃ x y, move (f U) i x ∧ move (f (ReadThrough Q U (Links K))) i y ∧
              ¬ SameRow gate x y ∧ (∀ z, gateStep i j z ↔ SameRow gate x z ∨ SameRow gate y z) ∧
              ∀ A B, represents A B → (ReadThrough gate B B i j ↔ B x j ∨ B y j) ∧ (B x j → ¬ B y j)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ W, gateWalk n W → ∀ R i j, atGate R i j →
          indexed d (gateNames W i j) ∧ width t (injects (gateNames W i j)) n) ∧
       (∀ A B, represents A B → ∀ i j, (B i j ∨ ¬ B i j) ∧ (B i j ↔ atGate A i j)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J W, twinSteps n J → gateWalk n W → ∀ R i j, atGate R i j →
          ∃ H, rawSlots d H ∧ (∀ u x y, H u x y → W i j x ∧
            ∀ A B, represents A B → (B x y ↔ B x j)) ∧
            ∀ A B, represents A B → (J B i j ↔ rawHit d H B)) ∧
       (∀ k H, rc_count Q e o k → rawSlots k H → ∀ A B, represents A B →
          rawHit k H B ∨ ¬ rawHit k H B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, twinSteps n J → ∀ R i j, atGate R i j →
          ∀ k H, rc_count Q e o k → rawSlots k H → quietAt k H J i j → ¬ ro_less Q e o k d) ∧
       (∀ A B, represents A B → SameViews Q A →
          ∃ y, B e y ∧ ∀ S T, represents S T → T e y →
            equal B T ∧ ∀ n J, twinSteps n J → equal (J B) (J T)) ∧
       (∀ n J, twinSteps n J → ∀ k H i j,
          (quietAt k H J i j ↔ fixesCell k H J i j repBlank)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, twinSteps n J → ∀ R i j, atGate R i j →
          (∃ H, rawSlots d H ∧ ∀ A B, represents A B → fixesCell d H J i j B) ∧
          ∀ k H, rc_count Q e o k → rawSlots k H → fixesCell k H J i j repBlank →
            ¬ ro_less Q e o k d)) ∧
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
    ⟨(fun _ two => branch_binary w two),branch_leaf w ee,
      (fun _ _ hd dd => branch_front w ee hd dd),branch_compare w ee,
      branch_switch w ee faces.1 faces.2.2.1 (hs_face_order sol).1,
      branch_leaf_test w ee,branch_subtree w ee (fun x => given.2.2 e x ee),
      branch_relative w ee faces.1 faces.2.2.1 (hs_face_order sol).1,
      branch_relative_join w ee,branch_cell w ee,branch_occurs w ee,branch_weight w ee,
      branch_bottom w ee,branch_additive w ee,branch_fold_sound w ee,
      branch_fold w ee (fun x => given.2.2 e x ee),
      branch_two_questions w ee (fun x => given.2.2 e x ee),
      branch_witness w ee (fun x => given.2.2 e x ee)⟩,
    ⟨branch_unit_return w,
      branch_project w,
      branch_displacement w ee,
      branch_transitive w ee,
      branch_involution w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_context w ee,
      branch_period w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_decision w ee (fun x => given.2.2 e x ee),
      branch_exchange w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_erasure w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_test_pair w ee (fun x => given.2.2 e x ee),
      branch_distinguish w ee (fun x => given.2.2 e x ee),
      branch_exchange_test w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 (fun x => given.2.2 e x ee),
      branch_descent w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 (fun x => given.2.2 e x ee),
      branch_faithful w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_cutoff w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 (fun x => given.2.2 e x ee),
      branch_context_count w ee (fun x => given.2.2 e x ee),
      branch_two_coordinates w faces.1 faces.2.2.1,
      branch_reciprocal w ee k l faces.1 faces.2.2.1,
      branch_crossing w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_paired_reading w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_factor_test w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_cross_product w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_direct_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 (fun x => given.2.2 e x ee),
      branch_binary_entry w ee,
      branch_visible_entry w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 (fun x => given.2.2 e x ee),
      branch_exact_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 (fun x => given.2.2 e x ee)⟩,
    ⟨branch_nested w ee,
      branch_section w ee faces.2.2.1 first,
      branch_solve w ee,
      branch_solve_depth w ee,
      branch_fill w ee,
      branch_fill_test w ee,
      branch_common_witness w ee faces.2.2.1 first,
      branch_check_support w ee faces.2.2.1 first,
      branch_context_choice w ee,
      branch_choice_decision w ee faces.2.2.1 first (fun x => given.2.2 e x ee),
      branch_first_choice w ee faces.2.2.1 first (fun x => given.2.2 e x ee),
      branch_single_block w ee faces.2.2.1 first,
      branch_return_choice w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_query w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_query_test w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_query_choice w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
    ⟨branch_target_cover w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_orientation w ee faces.2.2.1 first,
      branch_exclusions w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_root_choice w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_single_answer w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_negative_form w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_uniform_choice w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_earlier_answers w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_table_test w ee,
      branch_one_survivor w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_answer_support w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_restricted_choice w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_choice_support w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sharp_support w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_spare_parents w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_support_gap w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
    ⟨branch_included_rows w ee,
      branch_joined_views w ee,
      branch_joined_read w ee,
      branch_overlay_cells w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_overlay_agreement w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_overlay_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_shared_probe w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_named_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_overlay_support w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_restored w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_product_contact w ee,
      branch_kept_contact w ee,
      branch_return_support w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_repeatable w ee,
      branch_combine w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_combine_sound w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_combine_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
    ⟨branch_marks_move Q e o,
      branch_marks w ee,
      branch_four w ee,
      branch_shuffle w ee,
      branch_nested_inputs w ee,
      branch_bounds w,
      branch_input_chain w ee,
      branch_new_factor w ee,
      branch_factorization w ee,
      branch_bound_add w,
      branch_live_join w ee,
      branch_live_product w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_chain_outputs w ee,
      branch_chain_marks w ee,
      branch_test_difference Q e o,
      branch_disjoint_inputs w ee,
      branch_output_witness w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_set_answer w ee,
      branch_index_output w ee,
      branch_append_bit w ee,
      branch_double_range w ee,
      branch_all_answers w ee,
      branch_detector_size w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_selector_size w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_across_product w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_lift_output w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_across_size w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_reversible w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_one_bit w ee,
      branch_partial_witness w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_local_interval w ee,
      branch_fixed_bit w ee,
      branch_sign_output w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_witness_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
    ⟨branch_size_mono w,
      branch_two_halves w ee,
      branch_depth_order w,
      branch_insert w,
      branch_distinct_images w,
      branch_report w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_index_level w ee,
      branch_history w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_history_size w ee,
      branch_question_depth w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_walk w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_walk_product w ee,
      branch_required_reads w ee,
      branch_report_size w ee,
      branch_read_empty w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_walk_reads w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_empty_agreement Q e o,
      branch_follow w ee,
      branch_questions_restrict Q e o,
      branch_follow_depth w ee,
      branch_visited w ee,
      branch_report_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_report_exchange w ee,
      branch_last_read w ee,
      branch_adaptive_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
    ⟨branch_fixed_coordinate w ee,
      branch_extend_support w ee,
      branch_certificate_depth w ee,
      branch_overlay_local_cells w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_empty_fixed w ee,
      branch_unit_bit w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_supplied_cells w ee,
      branch_table_read w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scan_support w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scan_prefix w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scan_witness w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scan_report w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_compare_inputs w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_paired_unit w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_table_switch w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scan_failure w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scan_cross w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scan_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
    ⟨branch_bundle_support w ee,
      branch_walk_layers w ee,
      branch_reuse_bundle Q e o,
      branch_join_bundle Q e o,
      branch_join_append w,
      branch_join_row w,
      branch_join_two w,
      branch_expand_layers w,
      branch_join_read Q e o,
      branch_append_mark w ee,
      branch_index_bundle w ee,
      branch_full_layers w ee,
      branch_record_next w ee,
      branch_record_bundle w ee,
      branch_mark_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_support_count w ee,
      branch_factor_count w,
      branch_join_support w ee,
      branch_join_exact w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_cover_lower w ee,
      branch_short_layer w,
      branch_join_lower w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_full_capacity w ee,
      branch_omitted_support w ee,
      branch_after_pair w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_shared_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
    ⟨branch_image_relation w,
      branch_common_check w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_support_prefix w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_full_subset w,
      branch_answer_image w ee,
      branch_uniform_check w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_known_check w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_answer_capacity w ee,
      branch_full_opposite w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_protect_record w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_paired_capacity w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_check_opposite w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_check_path w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_check_difference w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_paired_section w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_check_depth w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_check_record w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_verification_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
    ⟨branch_run_bundle Q e o ee,
      branch_run_row w,
      branch_run_append w,
      branch_run_leaf w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_run_split w,
      branch_walk_joins w ee,
      branch_run_support w ee,
      branch_run_lower w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_run_gate w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_report_fork Q e o,
      branch_run_walk w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_run_nonconstant w,
      branch_run_one w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_run_check w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_run_decision w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_run_equal w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_run_scan w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_run_all w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_interleaved_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_run_route w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_run_bound Q e o⟩,
    ⟨branch_direct_step Q e o ee,
      branch_local_agreement Q e o,
      branch_local_relax Q e o,
      branch_fix_parent w ee,
      branch_direct_pair w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_local_history Q e o ee,
      branch_local_fix w ee,
      branch_local_combine w ee,
      branch_local_question w ee,
      branch_local_reduce w ee,
      branch_local_scan w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_local_archive w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_local_resolve w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_local_store Q e o,
      branch_local_start w ee,
      branch_local_join Q e o,
      branch_local_probe w ee,
      branch_local_lift w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_local_forget (f := f) Q e o,
      branch_local_sides Q e o,
      branch_local_route (f := f) Q e o,
      branch_local_extend w ee,
      branch_local_exact w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_local_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_fresh_agreement Q e o,
      branch_fresh_stock w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_fresh_pull w ee,
      branch_fresh_history Q e o ee,
      branch_fresh_depth w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_fresh_reduce w ee,
      branch_fresh_include Q e o,
      branch_fresh_total w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_fresh_stop w,
      branch_fresh_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
    ⟨branch_wire_select w,
      branch_wire_bit w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_wire_history w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_pair w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_stable w ee,
      branch_wire_agreement Q e o ee,
      branch_wire_run Q e o ee,
      branch_wire_digits w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_wire_read w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_wire_capacity w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_secure w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_wire_execute w ee,
      branch_wire_mask Q e o,
      branch_wire_joined w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_wire_necessary w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_wire_joint w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_allow w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_wire_full w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_exact w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_close Q e o,
      branch_wire_recode w,
      branch_wire_lower w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_two w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_recover Q e o,
      branch_wire_transfer w,
      branch_wire_size w ee,
      branch_wire_price w,
      branch_wire_inherit Q e o ee,
      branch_wire_upper w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_binary w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_cost w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_relay w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_gap w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_wire_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
    ⟨branch_carrier_test w,
      branch_fiber_pair w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_overlap_example w ee,
      branch_fiber_boolean Q e o ee,
      branch_fiber_member Q e o,
      branch_fiber_decode Q e o,
      branch_fiber_criterion Q e o,
      branch_fiber_common Q e o ee,
      branch_fiber_post Q e o,
      branch_fiber_verify Q e o,
      branch_fiber_restrict Q e o,
      branch_fiber_compare w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_fiber_opposite (f := f) Q e o,
      branch_fiber_cross w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_fiber_extend Q,
      branch_fiber_split w ee,
      branch_fiber_trace w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_fiber_protect w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_fiber_exact w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_fiber_uniform Q e o,
      branch_fiber_indexed w ee,
      branch_fiber_transfer w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_fiber_path w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_fiber_check w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_fiber_rates w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_fiber_universal w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_fiber_separation w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_fiber_book Q e o,
      branch_fiber_examples w ee,
      branch_fiber_collision w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_fiber_sharp Q e o,
      branch_fiber_all w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_fiber_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
    ⟨branch_slot_pull Q e o,
      branch_slot_fill w ee,
      branch_slot_parent w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_slot_read Q e o,
      branch_slot_necessary w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_slot_choose Q e o,
      branch_slot_depth w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_slot_single w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_slot_compose w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_slot_place Q e o,
      branch_slot_apply w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_slot_pad w,
      branch_slot_constant w,
      branch_slot_image w ee,
      branch_slot_list w,
      branch_slot_set w ee,
      branch_slot_zero w ee,
      branch_slot_direct w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_slot_exact w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_slot_minimum w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_slot_check w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_slot_supplied w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_slot_threshold w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_slot_pinned w ee,
      branch_slot_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
    ⟨branch_span_bit w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_span_select w,
      branch_span_tag w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_span_step w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_span_product w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_span_compare Q e o,
      branch_span_mask w ee,
      branch_span_capacity w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_span_slice w ee,
      branch_span_rows w ee,
      branch_span_patch w ee,
      branch_span_conditional w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_span_joint Q e o,
      branch_span_parallel w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_span_recode w,
      branch_span_least w,
      branch_span_subset w ee,
      branch_span_hit Q e o ee,
      branch_span_serial w ee,
      branch_span_members w ee,
      branch_span_count w ee,
      branch_span_decision w ee,
      branch_span_minimum w ee,
      branch_span_depth w,
      branch_span_zero w ee,
      branch_span_repair w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_span_loss w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_span_interfaces w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_span_archive w ee,
      branch_span_value w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_span_exact w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_span_choice w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_span_supplied w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_span_transfer w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_span_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_prefix_order w,
      branch_prefix_complete Q e o,
      branch_prefix_loss w ee,
      branch_prefix_pair w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_prefix_cuts w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_prefix_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_residual_test w ee,
      branch_residual_compose Q e o,
      branch_residual_pair w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_residual_minimum w,
      branch_residual_value w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_residual_pin w ee,
      branch_residual_replace w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_residual_trans w,
      branch_residual_chain w,
      branch_residual_pack w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_residual_routes w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_residual_outcome w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_residual_step w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_residual_start w,
      branch_residual_all w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_residual_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_execute_mono Q e o,
      branch_execute_graft w,
      branch_execute_level w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_execute_trace w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_execute_restricted w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_execute_decode w ee,
      branch_execute_extend Q e o,
      branch_execute_change Q e o,
      branch_execute_combine w,
      branch_execute_direct w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_execute_joint w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_execute_normal w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_execute_suffices w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_execute_exact w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_execute_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_rate_selector w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_rate_image w ee,
      branch_rate_two w ee,
      branch_rate_corners w ee,
      branch_rate_sides w ee,
      branch_rate_compare Q e o,
      branch_rate_split w ee,
      branch_rate_cover w ee,
      branch_rate_reduce w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_rate_pad w,
      branch_rate_upper w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_rate_half w,
      branch_rate_pull w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_rate_pattern w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_rate_section w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_rate_move w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_rate_full w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_rate_sharp w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_rate_sum w,
      branch_rate_first w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_rate_next w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_rate_families Q e o,
      branch_rate_criterion w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_rate_fixed w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_rate_equality w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_rate_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_scale_encode w ee,
      branch_scale_record w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scale_rise w,
      branch_scale_product w,
      branch_scale_marks w ee,
      branch_scale_unique w,
      branch_scale_measure w ee,
      branch_scale_step w ee,
      branch_scale_later w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scale_tower w,
      branch_scale_square w,
      branch_scale_widen w,
      branch_scale_pair w,
      branch_scale_promote w,
      branch_scale_start w ee,
      branch_scale_combine w,
      branch_scale_bound w ee,
      branch_scale_gap w,
      branch_scale_check w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scale_separate w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_scale_whole w ee,
      branch_scale_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_scale_prefix w,
      branch_scale_fold w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scale_reading w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scale_verdict w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_scale_need w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_scale_decisions w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_scale_contrast w,
      branch_scale_widths w ee,
      branch_scale_decision w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_height_top w,
      branch_height_common Q e o ee,
      branch_height_tags w ee,
      branch_height_zero w,
      branch_height_step w,
      branch_height_sides Q e o,
      branch_height_test w ee,
      branch_height_law w,
      branch_height_normalize w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_height_paths w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_height_minimum w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_height_unique w,
      branch_height_cut w,
      branch_height_balance w,
      branch_height_bit w ee,
      branch_height_report w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_height_question w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_height_definite Q e o ee,
      branch_height_all Q e o,
      branch_height_least w,
      branch_height_equal w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_height_three w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_height_cover w ee,
      branch_height_supply w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_height_require w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_height_families w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_height_task w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_height_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_bound w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_target w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_sparse_cells w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_sparse_block w ee,
      branch_sparse_omit w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_collision w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_sparse_sharp w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_native w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_read w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_sparse_form w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_decision w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_skip w ee,
      branch_sparse_default w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_child w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_witness w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_index w,
      branch_sparse_domain w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_limits w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_together w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_price w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_probe w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_sparse_axis w ee,
      branch_sparse_literal w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_pin w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_sparse_input w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_sparse_criteria w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_sparse_crossing w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_repeat_points w ee,
      branch_repeat_bound w ee,
      branch_repeat_product w ee,
      branch_repeat_axis w ee,
      branch_repeat_reverse w ee,
      branch_repeat_raw w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_repeat_step w ee,
      branch_repeat_normal w ee,
      branch_repeat_canonical w ee,
      branch_repeat_read w ee,
      branch_repeat_fiber w ee,
      branch_repeat_cross w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1,
      branch_repeat_index w ee,
      branch_repeat_intrinsic w ee,
      branch_repeat_forget w ee,
      branch_repeat_positive w ee,
      branch_repeat_negative w ee,
      branch_repeat_necessary w ee,
      branch_repeat_row w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_repeat_output w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_repeat_sharp w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_repeat_witness w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_repeat_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_trace_common w ee,
      branch_trace_local w ee,
      branch_trace_factors w ee,
      branch_trace_control w ee,
      branch_trace_points w ee,
      branch_trace_sparse w ee,
      branch_trace_match w ee,
      branch_trace_count w ee,
      branch_trace_recover w ee,
      branch_trace_flip w ee,
      branch_trace_reverse w ee,
      branch_trace_diagonal w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_trace_sharp w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_trace_loss w ee,
      branch_trace_zero w ee,
      branch_trace_corner w ee,
      branch_trace_pair w ee,
      branch_trace_named w ee,
      branch_trace_join w ee,
      branch_trace_tree w ee,
      branch_trace_obstruction w ee,
      branch_trace_walk w ee,
      branch_trace_height w,
      branch_trace_shadow w ee,
      branch_trace_empty w ee,
      branch_trace_dual w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_trace_definite w ee,
      branch_trace_sign w ee,
      branch_trace_presence w ee,
      branch_trace_start w ee,
      branch_trace_short w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_trace_decision w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_trace_full w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_trace_unit w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_trace_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_control w ee,
      branch_inquiry_literal w ee,
      branch_inquiry_parents Q e o,
      branch_inquiry_rows w ee,
      branch_inquiry_cells w ee,
      branch_inquiry_supply w ee,
      branch_inquiry_agreement Q e o,
      branch_inquiry_support w ee,
      branch_inquiry_exact w ee,
      branch_inquiry_level w ee,
      branch_inquiry_full w ee,
      branch_inquiry_omit w ee,
      branch_inquiry_lower w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_middle w ee,
      branch_inquiry_bit Q e o ee,
      branch_inquiry_prices w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_labels Q e o ee,
      branch_inquiry_answers w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_universal w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_default w ee,
      branch_inquiry_transfer w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_zero w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_identity Q e o ee,
      branch_inquiry_extra w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_forward w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_reverse w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_joint w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_range w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_predecessor w,
      branch_inquiry_width w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_unit w,
      branch_inquiry_necessary w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_families w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_records w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_next w,
      branch_inquiry_size w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_polynomial w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_gap w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_separation w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_measured w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_filter w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_halves w ee,
      branch_inquiry_join Q e o,
      branch_inquiry_descend w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_complete w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_products w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_choice w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_inquiry_encounter w ee,
      branch_inquiry_triangle w ee,
      branch_source_record w ee,
      branch_source_read w ee,
      branch_source_normal w ee,
      branch_source_chain w ee,
      branch_source_axis w ee,
      branch_source_probe w ee,
      branch_source_part w ee,
      branch_source_capacity w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_source_entry w ee,
      branch_source_certain w ee,
      branch_source_outside w ee,
      branch_source_classify w ee,
      branch_source_lift w ee,
      branch_source_path Q e o,
      branch_source_join w ee,
      branch_source_descend w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_source_labels w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_source_supply w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_source_need w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_source_exact w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_source_reflect w ee,
      branch_source_lower w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_source_width w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_source_sign w ee,
      branch_source_height w ee,
      branch_source_equivalence w ee,
      branch_source_tasks w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_source_families w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_source_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_cell w ee,
      branch_pool_shift w ee,
      branch_pool_flip w ee,
      branch_pool_row Q e o,
      branch_pool_collision w ee,
      branch_pool_product w ee,
      branch_pool_normal w ee,
      branch_pool_count w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_signal w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_tests w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_split w ee,
      branch_pool_support w ee,
      branch_pool_full w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_need w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_include w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_supply w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_exact w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_children w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_index w ee,
      branch_pool_preserve w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_literal w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_parents w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_reindex w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_live w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_obstruction w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_cycle Q e o,
      branch_pool_stage w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_path w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_compare w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_tasks w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_families w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_union w ee,
      branch_pool_lower w,
      branch_pool_undo w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_symmetry w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_entry w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_two w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_pool_iterate w ee,
      branch_pool_follow w ee,
      branch_pool_minimum w ee,
      branch_pool_extension w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_kind w,
      branch_match_thin w ee,
      branch_match_base w ee,
      branch_match_shift w,
      branch_match_transport w,
      branch_match_flip w ee,
      branch_match_image w ee,
      branch_match_left w ee,
      branch_match_right w ee,
      branch_match_product w ee,
      branch_match_form w ee,
      branch_match_graph w,
      branch_match_signal w ee,
      branch_match_literal w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_presence w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_include Q e o,
      branch_match_support w ee,
      branch_match_half w ee,
      branch_match_divide w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_mark w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_unit w ee,
      branch_match_check w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_plan w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_upper w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_hidden w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_make w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_decide w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_law w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_double w,
      branch_match_offer w,
      branch_match_gap w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_families w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_probe Q,
      branch_match_window w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_match_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_triple w ee,
      branch_twin_force w ee faces.2.2.1,
      branch_twin_include w ee faces.2.2.1,
      branch_twin_rows w ee faces.2.2.1,
      branch_twin_axis w ee faces.2.2.1,
      branch_twin_symmetry w faces.2.2.1,
      branch_twin_apart w ee faces.2.2.1,
      branch_twin_align w ee faces.2.2.1,
      branch_twin_three w ee faces.2.2.1,
      branch_twin_pair w ee faces.2.2.1,
      branch_twin_extend w ee faces.2.2.1,
      branch_twin_witness w ee faces.2.2.1,
      branch_twin_transport w faces.2.2.1,
      branch_twin_views w ee faces.2.2.1,
      branch_twin_reference w ee faces.2.2.1,
      branch_twin_product w ee faces.2.2.1,
      branch_twin_multiply w ee faces.2.2.1,
      branch_twin_flip w ee faces.2.2.1,
      branch_twin_members w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_input w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_pin w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_cells w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_steps Q e o _,
      branch_twin_change Q _,
      branch_twin_chain w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_stage w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_path w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_total w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_height w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_certain w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_forget Q e o _,
      branch_twin_exact w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_part w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_half w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_tasks w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_families w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_twin_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_pad w,
      branch_reach_distance w,
      branch_reach_projection w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_mark w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_cell w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_inhabited w ee,
      branch_reach_local w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_residual w ee,
      branch_reach_certain w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_avoid w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_late w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_constant w,
      branch_reach_need w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_lower w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_join w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_scan w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_upper w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_presence w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_exact w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_single w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_check w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_tasks w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_extra w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_pick w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_make w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_sharp w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_dual w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_cut w,
      branch_reach_unit w _,
      branch_reach_necessary w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_allowance w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_families w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_half w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_reach_full w ee,
      branch_reach_return w ee faces.1 faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_cell w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_same w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_shift w ee faces.2.2.1,
      branch_relay_rows w ee faces.2.2.1,
      branch_relay_test w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_step w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_two w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_walk w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_steps Q e o _,
      branch_relay_active w ee faces.2.2.1 first,
      branch_relay_read w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_count w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_cover w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_unfold w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_triple w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_root w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_pair w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_prepare w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_width w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_literal w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_supply w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_definite w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_silent w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_stable w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first,
      branch_relay_blank Q e o _ ee,
      branch_relay_exact w ee faces.2.2.1 faces.2.2.2 (hs_face_order sol).1 first⟩,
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
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
       let compare := fun d R U V B =>
         SameViews Q B ∧ level d (ReadThrough Q R B) (ReadThrough Q U V)
       let bit := fun (B : X → X → Prop) b =>
         (B e e ∧ SameRow Q b e) ∨ (¬ B e e ∧ SameRow Q b o)
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let occurs := fun d R i j => ∃ U, level d R U ∧ U i j
       let weight := fun d R i j b =>
         (occurs d R i j ∧ SameRow Q b e) ∨ (¬ occurs d R i j ∧ SameRow Q b o)
       let fold := fun d R i j c =>
         ∀ H : X → (X → X → Prop) → X → Prop,
           (∀ k A b, SameRow Q k e → SameViews Q A →
             ((A i j ∧ SameRow Q b e) ∨ (¬ A i j ∧ SameRow Q b o)) → H k A b) →
           (∀ k l A S T a b z, IntrinsicSum Q k k l → SameViews Q A →
             root A S → root A T → ¬ equal S T →
             H k S a → H k T b → IntrinsicSum Q a b z → H l A z) →
           H d R c
       let table := fun p i j => ap_value Q e o i j p
       (∀ t, IntrinsicSum Q e e t → ¬ SameRow Q e o ∧ ∀ b,
          (rc_count Q e o b ∧ ro_less Q e o b t) ↔ SameRow Q b o ∨ SameRow Q b e) ∧
       ((∀ R, SameViews Q R → ∀ T, level e R T ↔ equal R T) ∧
        ∀ d R S T U, level d R T → level d S U → equal T U → equal R S) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R, SameViews Q R → ∀ T,
          level m R T ↔ ∃ S, root R S ∧ level d S T) ∧
       (∀ d R S T U V, SameViews Q R → root R S → root R T →
          level d S U → level d T V → ∀ B, compare d R U V B ↔ edge S T B) ∧
       (∀ R S T, SameViews Q R → root R S → root R T →
          (equal S T ∨ ¬ equal S T) ∧
          ∀ B, edge S T B →
            (B e e ↔ equal S T) ∧ (equal B (Links L) ↔ equal S T) ∧
            (equal B (Links K) ↔ ¬ equal S T)) ∧
       (∀ R, SameViews Q R → ∀ P : (X → X → Prop) → Prop,
          (∀ A B, equal A B → (P A ↔ P B)) → (finds e R P ↔ P R)) ∧
       (∀ R, SameViews Q R →
          ∃ S T, root R S ∧ root R T ∧ ¬ equal S T ∧
            (∀ A, root R A → equal S A ∨ equal T A) ∧
            ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
              (∃ U, level d S U) ∧ (∃ V, level d T V) ∧
              (∀ U, level m R U ↔ level d S U ∨ level d T U) ∧
              (∀ U V, level d S U → level d T V → ¬ equal U V) ∧
              ∀ P, finds m R P ↔ finds d S P ∨ finds d T P) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R S T U V, SameViews Q R → root R S → root R T →
          level d S U → level d T V →
          ∃ B b, compare d R U V B ∧ bit B b ∧ rc_count Q e o b ∧ ro_less Q e o b t ∧
            (∀ C, compare d R U V C ↔ equal B C) ∧
            (∀ c, bit B c ↔ SameRow Q b c) ∧
            (B e e ↔ equal S T) ∧
            (SameRow Q b e ↔ equal S T) ∧ (SameRow Q b o ↔ ¬ equal S T) ∧
            (equal B (Links L) ↔ equal S T) ∧ (equal B (Links K) ↔ ¬ equal S T)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R U V W A B, level m R U → level m R V → level m R W →
            compare d R U V A → compare d R V W B →
            compare d R U W (ReadThrough Q A B)) ∧
       (∀ i j, ∃ p, ap_value Q e o i j p ∧
          ((SameRow Q p o ∧ ∀ T, SameViews Q T → ¬ T i j) ∨
           (¬ SameRow Q p o ∧ ∃ a T, am_mul Q e o a p e ∧ SameViews Q T ∧ T i j ∧ move T e a ∧
             (∀ U, SameViews Q U → (U i j ↔ equal T U)) ∧
             ∀ d R, SameViews Q R → ∀ x, move R e x →
               ((∃ U, level d R U ∧ U i j) ↔ rpow_at Q e o a d x)))) ∧
       (∀ d, rc_count Q e o d → ∀ R, SameViews Q R → ∀ i j,
          occurs d R i j ∨ ¬ occurs d R i j) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d, rc_count Q e o d →
          ∀ R, SameViews Q R → ∀ i j,
            ∃ b, weight d R i j b ∧ rc_count Q e o b ∧ ro_less Q e o b t ∧
              ∀ c, weight d R i j c ↔ SameRow Q b c) ∧
       (∀ d, SameRow Q d e → ∀ R, SameViews Q R → ∀ i j, occurs d R i j ↔ R i j) ∧
       (∀ R S T, SameViews Q R → root R S → root R T → ¬ equal S T →
          ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
            ∀ i j, (occurs m R i j ↔ occurs d S i j ∨ occurs d T i j) ∧
              ¬ (occurs d S i j ∧ occurs d T i j) ∧
              ∀ a b, weight d S i j a → weight d T i j b →
                ∀ c, weight m R i j c ↔ IntrinsicSum Q a b c) ∧
       (∀ d R i j c, fold d R i j c → rc_count Q e o d ∧ weight d R i j c) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ i j,
            (∀ c, fold d R i j c ↔ weight d R i j c) ∧
            ∃ b, fold d R i j b ∧ rc_count Q e o b ∧ ro_less Q e o b t ∧
              ∀ c, fold d R i j c ↔ SameRow Q b c) ∧
       (∀ R, SameViews Q R →
          ∃ S T, root R S ∧ root R T ∧ ¬ equal S T ∧
            ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
              ∃ j k, fold m R e j e ∧ fold d S e j e ∧ fold d T e j o ∧
                fold m R e k e ∧ fold d S e k o ∧ fold d T e k e ∧ ¬ SameRow Q j k) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (∀ i j p, ap_value Q e o i j p → (fold d R i j e ↔ level d R (table p))) ∧
            (∀ U, level d R U ↔
              ∃ j p, ap_value Q e o e j p ∧ fold d R e j e ∧ equal U (table p)) ∧
            ∀ P : (X → X → Prop) → Prop,
              (∀ U V, equal U V → (P U ↔ P V)) →
              (finds d R P ↔ ∃ j p, ap_value Q e o e j p ∧ fold d R e j e ∧ P (table p)))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let same := fun d (F : (X → X → Prop) → Prop) U V =>
         ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
       let holds := fun d R (F : (X → X → Prop) → Prop) A =>
         ∀ U, level d R U → (F U ↔ F (ReadThrough Q U A))
       let lower := fun (F : (X → X → Prop) → Prop) R => ∃ U, root R U ∧ F U
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let cut := fun t n d R (F : (X → X → Prop) → Prop) j k q h (G : (X → X → Prop) → Prop) =>
         IntrinsicSum Q j k n ∧ rpow_at Q e o t j q ∧ rpow_at Q e o t k h ∧ binary q R G ∧
         (∀ U, level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
         (∀ A, level q R A → ∀ U, level h A U → (F U ↔ G A)) ∧
         (∀ A B, level q R A → level q R B → (same q G A B ↔ equal A B)) ∧
         ∀ A B U V, level q R A → level q R B → level h A U → level h B V →
           (same d F U V ↔ equal A B)
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let factors := fun d R (F : (X → X → Prop) → Prop) =>
         ∃ G, stable G ∧ ∀ U, level d R U → (F U ↔ G (paired U))
       let ask := fun S j U => ReadThrough Q U (ReadThrough Q S U) e j
       (∀ d, rc_count Q e o d → level d Q Q) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R U, level m R U ↔ SameViews Q U ∧ level d R (ReadThrough Q U U)) ∧
       (∀ d R U V A, level d R U → edge U V A → (level d R V ↔ level d Q A)) ∧
       (∀ d R U V, level d R U → level d R V →
          ∃ A, level d Q A ∧ edge U V A ∧ ∀ B, edge U V B ↔ equal A B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ A, level d Q A → ¬ equal A Q →
            ∀ H, stable H → H A →
              (∀ B, SameViews Q B → H B → H (ReadThrough Q B B)) → H (Links K)) ∧
       (∀ d R U V A, level d R U → level d R V → edge U V A →
          ∀ F, stable F → (same d F U V ↔ holds d R F A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R F, stable F → ∀ U V, level d R U → level d R V →
            same d F U V → ¬ equal U V → holds d R F (Links K)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F, binary d R F →
            finds d R F ∨ ∀ U, level d R U → ¬ F U) ∧
       (∀ U, SameViews Q U →
          root (ReadThrough Q U U) (ReadThrough Q U (Links K)) ∧ ¬ equal U (ReadThrough Q U (Links K))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R F, stable F → (holds m R F (Links K) ↔
            ∀ U, level m R U → (F U ↔ lower F (ReadThrough Q U U)))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F G, binary d R F → binary d R G →
            (∀ U, level d R U → (F U ↔ G U)) ∨ ∃ U, level d R U ∧ ¬ (F U ↔ G U)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R F, binary d R F → ∀ U V, level d R U → level d R V →
            same d F U V ∨ ∃ A, level d Q A ∧ ¬ (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ F, binary m R F →
            holds m R F (Links K) ∨
              ∃ U, level m R U ∧ ¬ (F U ↔ F (ReadThrough Q U (Links K)))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R F, binary m R F →
          holds m R F (Links K) →
            binary d R (lower F) ∧
            (∀ V, level d R V → ∀ U, root V U → (F U ↔ lower F V)) ∧
            ∀ U V, level m R U → level m R V →
              (same m F U V ↔ same d (lower F) (ReadThrough Q U U) (ReadThrough Q V V))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R F, stable F → ¬ holds d R F (Links K) →
            ∀ U V, level d R U → level d R V → (same d F U V ↔ equal U V)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F, binary d R F → ∃ j k q h G, cut t n d R F j k q h G) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F j k q h G, cut t n d R F j k q h G →
            (finds d R F ↔ finds q R G) ∧
            (∀ A, level q R A → (∃ U, level h A U) ∧
              (G A ↔ ∀ U, level h A U → level d R U ∧ F U)) ∧
            ∃ I : X → (X → X → Prop) → Prop,
              (∀ i, rc_count Q e o i → ro_less Q e o i q → ∃ U, I i U) ∧
              (∀ U, level d R U ↔ ∃ i, I i U) ∧
              ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i q ∧
                ∀ l V, I l V → (SameRow Q i l ↔ same d F U V)) ∧
       ((∀ x, ∃ y, opposite x y ∧ ∀ z, opposite x z ↔ SameRow Q y z) ∧
        ∀ x y, (opposite x y ↔ IntrinsicSum Q x y o) ∧
          (opposite x y ↔ ∀ i, Links K x i ↔ Links L y i)) ∧
       (∀ x n, opposite x n → ∀ y, ∃ c b, K x y c ∧ L n y b ∧
          (∀ a, K x y a → SameRow Q a c) ∧ (∀ a, L n y a → SameRow Q a b) ∧
          ac_recip Q e o c b ∧ ac_recip Q e o b c ∧
          (SameRow Q c o ↔ Links K x y) ∧ (SameRow Q b o ↔ Links L n y) ∧
          ((∀ p z, am_mul Q e o c p z ↔ am_mul Q e o b z p) ↔ ¬ Links K x y)) ∧
       (∀ U, SameViews Q U →
          SameViews Q (cross U) ∧
          equal (cross U) (ReadThrough Q U (Links K)) ∧
          equal (cross (cross U)) U ∧
          ¬ equal U (cross U) ∧ root (ReadThrough Q U U) (cross U)) ∧
       (∀ U, SameViews Q U →
          SameViews Q (paired U) ∧ equal (paired U) (cross (ReadThrough Q U U)) ∧
          equal (cross (paired U)) (ReadThrough Q U U) ∧
          ∀ V, SameViews Q V →
            (equal (cross U) (cross V) ↔ equal U V) ∧
            (equal (paired U) (paired V) ↔ equal (ReadThrough Q U U) (ReadThrough Q V V)) ∧
            (equal (paired U) (paired V) ↔ equal U V ∨ equal (cross U) V)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R F, stable F →
            (factors m R F ↔ ∀ U, level m R U → (F U ↔ F (cross U))) ∧
            (factors m R F ↔ holds m R F (Links K)) ∧
            (factors m R F ↔ ∀ A, level d R A → ∀ U, root A U →
              (F U ↔ lower F A))) ∧
       (∀ A S, SameViews Q A → SameViews Q S →
          equal (ReadThrough Q (cross S) (cross A)) (ReadThrough Q S A) ∧
          ∀ U, root A U → equal (paired U) (cross A) ∧
            equal (ReadThrough Q U (ReadThrough Q S U)) (ReadThrough Q (cross S) (cross A))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R S, SameViews Q S → ∀ i j,
            factors m R (fun U => ReadThrough Q U (ReadThrough Q S U) i j) ∧
            (finds m R (fun U => ReadThrough Q U (ReadThrough Q S U) i j) ↔
             finds d R (fun A => ReadThrough Q (cross S) (cross A) i j)) ∧
            ∀ A, level d R A → (∃ U, root A U) ∧ ∀ U, root A U →
              level m R U ∧ (ReadThrough Q U (ReadThrough Q S U) i j ↔
                ReadThrough Q (cross S) (cross A) i j)) ∧
       (∀ d R i j, binary d R (fun U => U i j)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R U, level m R U → ∃ j,
            U e j ∧ level m R (cross U) ∧ ¬ cross U e j ∧
            ¬ factors m R (fun V => V e j) ∧
            (∀ V W, level m R V → level m R W →
              (same m (fun A => A e j) V W ↔ equal V W)) ∧
            ∀ V W, level m R V → level m R W → ¬ equal V W →
              ∃ A, level m Q A ∧ ¬ (ReadThrough Q A V e j ↔ ReadThrough Q A W e j)) ∧
       (∀ t n l d m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q n e l → IntrinsicSum Q d d m →
          ∀ R S, SameViews Q S → ∀ U, level m R U → ∃ j,
            ask S j U ∧ binary m R (ask S j) ∧
            ∃ k h, cut t l m R (ask S j) n k d h (lower (ask S j)))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
       let solve := fun A Z i j => ∃ Y, edge A Z Y ∧ Y i j
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let ask := fun S j U => ReadThrough Q U (ReadThrough Q S U) e j
       let whole := fun q h R (F : (X → X → Prop) → Prop) =>
         ∃ Z, level q R Z ∧ ∀ V, level h Z V → F V
       let serves := fun d h R (F : (X → X → Prop) → Prop) A U =>
         level d R U ∧ ∀ B, level h A B → F (ReadThrough Q B U)
       let picks := fun d q h R F (W : (X → X → Prop) → X → X → Prop) =>
         (∀ A, level q Q A → serves d h R F A (W A)) ∧
         ∀ A B, level q Q A → level q Q B → equal A B → equal (W A) (W B)
       let checks := fun d q h R (F : (X → X → Prop) → Prop) =>
         ∀ A, level q Q A → ∀ B C, level h A B → level h A C →
           ∀ U, level d R U → (F (ReadThrough Q B U) ↔ F (ReadThrough Q C U))
       let uniform := fun q h R (F : (X → X → Prop) → Prop) =>
         ∀ Z, level q R Z → ∀ U V, level h Z U → level h Z V → (F U ↔ F V)
       let passes := fun d R (F : (X → X → Prop) → Prop) B =>
         ∃ U, level d R U ∧ F (ReadThrough Q B U)
       let blocked := fun d q h R (F : (X → X → Prop) → Prop) =>
         ∀ A, level q Q A → ∀ U, level d R U →
           ∃ B, level h A B ∧ ¬ F (ReadThrough Q B U)
       let shared := fun d R (F : (X → X → Prop) → Prop) B C =>
         ∃ U, level d R U ∧ F (ReadThrough Q B U) ∧ F (ReadThrough Q C U)
       let agree := fun d R (F : (X → X → Prop) → Prop) B C =>
         ∀ U, level d R U → (F (ReadThrough Q B U) ↔ F (ReadThrough Q C U))
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       (∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
          IntrinsicSum Q j k n → rpow_at Q e o t n d →
          ∀ R U, level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
       (∀ t k h, IntrinsicSum Q e e t → rpow_at Q e o t k h →
          ∃ lift : (X → X → Prop) → X → X → Prop,
            (∀ A, SameViews Q A → level h A (lift A)) ∧
            ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)) ∧
       (∀ A Z, SameViews Q A → SameViews Q Z →
          edge A Z (solve A Z) ∧ (∀ Y, edge A Z Y ↔ equal (solve A Z) Y) ∧
          ∀ B W, equal A B → equal Z W → equal (solve A Z) (solve B W)) ∧
       (∀ q, rc_count Q e o q → ∀ R A Z, level q Q A → level q R Z →
          level q R (solve A Z) ∧ equal (ReadThrough Q A (solve A Z)) Z) ∧
       (∀ h A Y U, (∃ B, level h A B) → level h Y U →
          ∀ V, level h (ReadThrough Q A Y) V ↔
            ∃ B, level h A B ∧ equal (ReadThrough Q B U) V) ∧
       (∀ h A Y U, (∃ B, level h A B) → level h Y U →
          ∀ F, stable F →
            ((∀ B, level h A B → F (ReadThrough Q B U)) ↔
             ∀ V, level h (ReadThrough Q A Y) V → F V) ∧
            ((∃ B, level h A B ∧ F (ReadThrough Q B U)) ↔
             ∃ V, level h (ReadThrough Q A Y) V ∧ F V)) ∧
       (∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
          IntrinsicSum Q j k n → rpow_at Q e o t n d →
          ∀ R F, stable F →
            ((∃ W, picks d q h R F W) ↔ whole q h R F) ∧
            ∀ A, level q Q A → ((∃ U, serves d h R F A U) ↔ whole q h R F)) ∧
       (∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
          IntrinsicSum Q j k n → rpow_at Q e o t n d →
          ∀ R F, stable F →
            (checks d q h R F ↔ uniform q h R F) ∧
            (checks d q h R F → (finds d R F ↔ ∃ W, picks d q h R F W))) ∧
       (∀ d, rc_count Q e o d → ∀ R F, stable F →
          (∀ B, level d Q B → (passes d R F B ↔ finds d R F)) ∧
          (finds d R F ↔ ∃ W : (X → X → Prop) → X → X → Prop,
            (∀ B, level d Q B → level d R (W B) ∧ F (ReadThrough Q B (W B))) ∧
            ∀ B C, level d Q B → level d Q C → equal B C → equal (W B) (W C))) ∧
       (∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
          IntrinsicSum Q j k n → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F, binary d R F →
            ((∃ W, picks d q h R F W) ∨ blocked d q h R F) ∧
            (blocked d q h R F ↔ ¬ ∃ W, picks d q h R F W)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R Z, level m R Z → ∃ j, Z e j ∧
            binary m R (fun V => V e j) ∧ binary m R (fun V => ¬ V e j) ∧
            (∀ B, level m Q B → passes m R (fun V => V e j) B) ∧
            (∀ U, level m R U → ∃ B, level m Q B ∧ ReadThrough Q B U e j) ∧
            (∀ B C, level m Q B → level m Q C →
              (shared m R (fun V => V e j) B C ↔ equal B C) ∧
              (agree m R (fun V => ¬ V e j) B C ↔ equal B C)) ∧
            ∃ W, picks m t d R (fun V => ¬ V e j) W) ∧
       (∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
          IntrinsicSum Q j k n → rpow_at Q e o t n d →
          ∀ R Z F, level q R Z → stable F → (∀ V, level d R V → (F V ↔ level h Z V)) →
            (∃ W, picks d q h R F W) ∧ checks d q h R F ∧
            ∀ A B, level q Q A → level q Q B → ∀ U V, level h A U → level h B V →
              (shared d R F U V ↔ equal A B) ∧ (agree d R F U V ↔ equal A B)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R S, SameViews Q S → ∀ Z, level m R Z → ∃ j,
            ask S j Z ∧ binary m R (ask S j) ∧
            (∀ V, level m R V → (ask S j V ↔ level t (ReadThrough Q Z Z) V)) ∧
            (∃ W, picks m d t R (ask S j) W) ∧ checks m d t R (ask S j) ∧
            ∀ B C, level m Q B → level m Q C →
              (shared m R (ask S j) B C ↔ equal (paired B) (paired C)) ∧
              (agree m R (ask S j) B C ↔ equal B C ∨ equal (cross B) C)) ∧
       (∀ S, SameViews Q S → ∀ i j,
          (∃ x, move S i x) ∧
          (∀ x, move S i x → target S i j x j ∧
            ∀ A, SameViews Q A → (A x j ↔ equal (target S i j) A)) ∧
          ∀ V, SameViews Q V → (query S i j V ↔ equal (target S i j) (ReadThrough Q V V))) ∧
       (∀ d, rc_count Q e o d → ∀ R S, SameViews Q R → SameViews Q S → ∀ i j,
          (level d R (target S i j) ∨ ¬ level d R (target S i j)) ∧
          ∀ x, move S i x →
            (level d R (target S i j) ↔ ∃ A, level d R A ∧ A x j)) ∧
       (∃ lift : (X → X → Prop) → X → X → Prop,
          (∀ A, SameViews Q A → root A (lift A)) ∧
          (∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)) ∧
          ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
            ∀ R S, SameViews Q R → SameViews Q S → ∀ i j,
              (finds m R (query S i j) ↔ level d R (target S i j)) ∧
              ((level m R (lift (target S i j)) ∧ query S i j (lift (target S i j))) ∨
                ∀ V, level m R V → ¬ query S i j V) ∧
              ∀ V, level m R V → query S i j V →
                level m R (lift (target S i j)) ∧
                ∀ T, SameViews Q T → ∀ u v, (query T u v V ↔ equal (target S i j) (target T u v)) ∧
                  (query T u v V ↔ query T u v (lift (target S i j))))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let lower := fun (F : (X → X → Prop) → Prop) R => ∃ U, root R U ∧ F U
       let square := fun U => ReadThrough Q U U
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let factors := fun d R (F : (X → X → Prop) → Prop) =>
         ∃ G, stable G ∧ ∀ U, level d R U → (F U ↔ G (paired U))
       let single := fun m R (B : X → Prop) =>
         binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
         ∀ U, level m R U → (∃ j, query Q e j U) ∧
           ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ R F, SameViews Q R → binary d R F →
           level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
           ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
       let free := fun (B : X → Prop) (A : X → X → Prop) => ∀ j, B j → ¬ A e j
       let seen := fun d R (H : (X → X → Prop) → Prop) (B C : X → Prop) =>
         ∀ j, level d R (target Q e j) → H (target Q e j) → (B j ↔ C j)
       let observed := fun d R (H F G : (X → X → Prop) → Prop) =>
         ∀ A, level d R A → H A → (F A ↔ G A)
       let verifies := fun d m R H U =>
         ∀ B C, binary m R (avoids B) → binary m R (avoids C) →
           seen d R H B C → (avoids B U ↔ avoids C U)
       let decides := fun d m R H =>
         ∀ B C, binary m R (avoids B) → binary m R (avoids C) →
           seen d R H B C → (finds m R (avoids B) ↔ finds m R (avoids C))
       let decidesOne := fun d m R H =>
         ∀ B C, single m R B → single m R C →
           seen d R H B C → (finds m R (avoids B) ↔ finds m R (avoids C))
       let thin := fun d R (H : (X → X → Prop) → Prop) =>
         ∀ A B, level d R A → level d R B → ¬ H A → ¬ H B → equal A B
       let constructs := fun d m R H =>
         ∃ W : (X → Prop) → X → X → Prop,
           ∀ B, binary m R (avoids B) →
             level m R (W B) ∧ (finds m R (avoids B) → avoids B (W B)) ∧
             ∀ C, binary m R (avoids C) → seen d R H B C → equal (W B) (W C)
       let compatible := fun d m R H =>
         ∀ B C, single m R B → single m R C →
           finds m R (avoids B) → finds m R (avoids C) → seen d R H B C →
             ∃ U, level m R U ∧ avoids B U ∧ avoids C U
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       (∀ A, SameViews Q A →
          (∃ j, equal (target Q e j) A) ∧
          ∀ j, A e j ↔ equal (target Q e j) A) ∧
       (∃ lift : (X → X → Prop) → X → X → Prop,
          (∀ A, SameViews Q A → root A (lift A)) ∧
          (∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ F, binary d R F →
            (∀ j, forbid d R F j ∨ ¬ forbid d R F j) ∧
            binary m R (avoids (forbid d R F)) ∧
            (∀ U, level m R U → (avoids (forbid d R F) U ↔ F (square U))) ∧
            (∀ A, level d R A → (F A ↔ lower (avoids (forbid d R F)) A)) ∧
            (finds m R (avoids (forbid d R F)) ↔ finds d R F)) ∧
       (∃ next : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop,
          ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
            ∀ R F, binary m R F →
              binary d R (lower F) ∧ (finds d R (lower F) ↔ finds m R F) ∧
              ∀ A, level d R A →
                root A (next A F) ∧ (F (next A F) ↔ lower F A) ∧
                ∀ B G, equal A B → sameOn m R F G → equal (next A F) (next B G)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ F, binary d R F → single m R (forbid d R F)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ F, binary m R F →
            (factors m R F ↔ ∃ B : X → Prop, single m R B ∧
              ∀ U, level m R U → (F U ↔ avoids B U))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∃ pick, rule d pick) ∧
       ((∀ B, stable (free B) ∧ stable (avoids B) ∧
          ∀ U, SameViews Q U → (avoids B U ↔ free B (square U))) ∧
        ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R (B : X → Prop),
            (binary m R (avoids B) ↔ binary d R (free B)) ∧
            (finds m R (avoids B) ↔ finds d R (free B)) ∧
            ∀ C H, stable H → seen d R H B C → observed d R H (free B) (free C)) ∧
       (∀ d R A, level d R A → binary d R (fun V => equal A V)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∃ B : X → Prop,
            single m R B ∧ (∀ U, level m R U → ¬ avoids B U) ∧
            ∀ A, level d R A → ∃ C : X → Prop,
              single m R C ∧ finds m R (avoids C) ∧
              (∀ U, level m R U → (avoids C U ↔ equal A (square U))) ∧
              ∀ H, stable H → ¬ H A → seen d R H B C) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ H, binary d R H →
            (∀ U, level m R U → (verifies d m R H U ↔ H (square U))) ∧
            (decides d m R H ↔ ∀ A, level d R A → H A) ∧
            (decidesOne d m R H ↔ ∀ A, level d R A → H A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ H, binary d R H → thin d R H →
            ∃ select : ((X → X → Prop) → Prop) → X → X → Prop,
              ∀ F, binary d R F →
                level d R (select F) ∧ (finds d R F → F (select F)) ∧
                ∀ G, binary d R G → observed d R H F G → equal (select F) (select G)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ H, binary d R H →
            (constructs d m R H ↔ thin d R H) ∧
            (compatible d m R H ↔ thin d R H)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            (∀ A, level d R A →
              binary d R (fun U => ¬ equal A U) ∧
              constructs d m R (fun U => ¬ equal A U) ∧
              ¬ decides d m R (fun U => ¬ equal A U)) ∧
            ∀ H, binary d R H →
              ((constructs d m R H ∧ ¬ decides d m R H) ↔
                ∃ A, level d R A ∧ ∀ U, level d R U → (H U ↔ ¬ equal A U)) ∧
              (constructs d m R H → ∃ A p,
                level d R A ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
                indexed p (fun U => level d R U ∧ ¬ equal A U) ∧
                ∀ U, level d R U → ¬ equal A U → H U)) ∧
       (∀ d m q, rc_count Q e o d → IntrinsicSum Q d d m → IntrinsicSum Q m m q →
          ∀ R A, level q R A → ∃ B C, level q R B ∧ level q R C ∧
            ¬ equal A B ∧ ¬ equal A C ∧ ¬ equal B C) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ j k d m q h,
            IntrinsicSum Q n e j ∧ IntrinsicSum Q j e k ∧
            rpow_at Q e o t n d ∧ rpow_at Q e o t k q ∧
            IntrinsicSum Q d d m ∧ IntrinsicSum Q m m q ∧ IntrinsicSum Q q q h ∧
            level h Q Q ∧
            ∀ R U, level h R U →
              binary q R (equal (square U)) ∧
              verifies q h R (equal (square U)) U ∧
              ¬ compatible q h R (equal (square U)) ∧
              ¬ constructs q h R (equal (square U)) ∧
              ¬ decidesOne q h R (equal (square U)) ∧
              constructs q h R (fun A => ¬ equal (square U) A) ∧
              ¬ decides q h R (fun A => ¬ equal (square U) A))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let fits := fun F : (X → X → Prop) → Prop => ∀ U, F U → SameViews Q U
       let joined := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
       let agree := fun F : (X → X → Prop) → Prop => ∀ U V, F U → F V → equal U V
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let covers := fun A B : X → X → Prop => ∀ i j, B i j → A i j
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let seen := fun d R (H : (X → X → Prop) → Prop) (B C : X → Prop) =>
         ∀ j, level d R (target Q e j) → H (target Q e j) → (B j ↔ C j)
       let single := fun m R (B : X → Prop) =>
         binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
         ∀ U, level m R U → (∃ j, query Q e j U) ∧
           ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
       let family := fun m R B T U => equal T U ∨ level m R U ∧ avoids B U
       let overlay := fun m R B (T : X → X → Prop) i j =>
         T i j ∨ level m R (target Q i j) ∧ avoids B (target Q i j)
       let records := fun m R B T A => named A ∧
         ∀ j, query Q e j A ↔ query Q e j (overlay m R B T)
       let restored := fun m R B T => ReadThrough Q (overlay m R B T) Q
       let keeps := fun d m R B H (W : (X → Prop) → X → X → Prop) i j =>
         ∀ C, single m R C → seen d R H B C → W C i j
       let available := fun m R (W : (X → Prop) → X → X → Prop) =>
         ∀ C, single m R C → named (W C)
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let repeats := fun A => named A ∧ equal (ReadThrough Q A A) A
       let combines := fun m R W =>
         ∀ H : X → (X → X → Prop) → ((X → Prop) → X → X → Prop) → Prop,
           (∀ k A j, IntrinsicSum Q e e k → SameViews Q A → A e j →
             H k A (fun B i u => Q i u ∧ B j)) →
           (∀ k l A S T Y Z, IntrinsicSum Q k k l → SameViews Q A →
             root A S → root A T → ¬ equal S T → H k S Y → H k T Z →
             H l A (fun B => ReadThrough Q (Y B) (Z B))) →
           H m R W
       (∀ U V, SameViews Q U → SameViews Q V → ∀ i j, U i j →
          ∀ z, (∀ k, U i k → Q z k) → (∀ k, V i k → Q z k) → equal U V) ∧
       (∀ F, fits F →
          (∀ T, covers T (joined F) ↔ ∀ U, F U → covers T U) ∧
          (blank (joined F) ↔ ¬ ∃ U, F U) ∧
          (SameViews Q (joined F) ↔ (∃ U, F U) ∧ agree F) ∧
          (∀ T, named T → covers T (joined F) → agree F) ∧
          ∀ U, F U → (equal (joined F) U ↔ agree F)) ∧
       (∀ F, fits F → ∀ S, SameViews Q S → ∀ i j,
          (ReadThrough Q (joined F) S i j ↔
            agree F ∧ ∃ U, F U ∧ ReadThrough Q U S i j) ∧
          (query S i j (joined F) ↔ agree F ∧ ∃ U, F U ∧ query S i j U)) ∧
       (∀ m R B T, SameViews Q T →
          fits (family m R B T) ∧ equal (overlay m R B T) (joined (family m R B T))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R B T,
            (agree (family m R B T) ↔ ¬ finds m R (avoids B))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R B T, SameViews Q T →
            (named (overlay m R B T) ↔ ¬ finds m R (avoids B)) ∧
            (equal (overlay m R B T) T ↔ ¬ finds m R (avoids B)) ∧
            (∀ A, named A → covers A (overlay m R B T) → ¬ finds m R (avoids B)) ∧
            ∀ S, SameViews Q S → ∀ i j,
              (ReadThrough Q (overlay m R B T) S i j ↔
                ¬ finds m R (avoids B) ∧ ReadThrough Q T S i j) ∧
              (query S i j (overlay m R B T) ↔ ¬ finds m R (avoids B) ∧ query S i j T)) ∧
       (∀ T, SameViews Q T →
          (∃ j, query Q e j T) ∧
          ∀ A, SameViews Q A →
            ((∃ j, query Q e j T ∧ query Q e j A) ↔ equal T A ∨ equal (cross T) A) ∧
            ((equal T A ∨ equal (cross T) A) ↔
              ∀ S, SameViews Q S → ∀ i j, query S i j T ↔ query S i j A)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R B T, SameViews Q T → ∀ A,
            (records m R B T A ↔
              (¬ finds m R (avoids B) ∧ (equal T A ∨ equal (cross T) A)) ∨
              (¬ ¬ finds m R (avoids B) ∧ blank A)) ∧
            (records m R B T A ↔ named A ∧
              ∀ S, SameViews Q S → ∀ i j, query S i j A ↔ query S i j (overlay m R B T))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ T i j,
            (∀ B, overlay m R B T i j ↔ T i j) ∨
            ∃ A k, level d R A ∧ equal (target Q e k) A ∧
              (∀ B, single m R B → (overlay m R B T i j ↔ T i j ∨ ¬ B k)) ∧
              ∀ B C, binary m R (avoids B) → binary m R (avoids C) →
                seen d R (equal A) B C → (overlay m R B T i j ↔ overlay m R C T i j)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R B T, SameViews Q R → binary m R (avoids B) → SameViews Q T →
            records m R B T (restored m R B T) ∧
            (finds m R (avoids B) ↔ blank (restored m R B T)) ∧
            (finds m R (avoids B) ↔ ¬ named (overlay m R B T)) ∧
            (¬ finds m R (avoids B) ↔ equal (restored m R B T) T)) ∧
       (∀ U V, named U → named V → ∀ i j, ReadThrough Q U V i j →
          ∃ k z, U i k ∧ V z j ∧
            ∀ A (C : X → X → Prop), named A → A i k → C z j → ReadThrough Q A C i j) ∧
       (∀ d m R B, single m R B → ∀ W Z, available m R W → available m R Z →
          (∀ i j, ReadThrough Q (W B) (Z B) i j →
            ∃ k z, W B i k ∧ Z B z j ∧
              ∀ F G, keeps d m R B F W i k → keeps d m R B G Z z j →
                keeps d m R B (fun A => F A ∨ G A) (fun C => ReadThrough Q (W C) (Z C)) i j) ∧
          (∀ S, SameViews Q S → ∀ i j, query S i j (W B) →
            ∃ k, W B e k ∧ ∀ H, keeps d m R B H W e k →
              ∀ C, single m R C → seen d R H B C →
                ∀ T, SameViews Q T → ∀ x y, query T x y (W B) ↔ query T x y (W C))) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∃ B, single m R B ∧ ¬ finds m R (avoids B) ∧
            ∀ T, SameViews Q T →
              (∀ W, (∀ C, single m R C → records m R C T (W C)) →
                SameViews Q (W B) ∧ (∃ k, W B e k) ∧
                ∀ i j, W B i j → ∀ H, binary d R H →
                  keeps d m R B H W i j → ∀ A, level d R A → H A) ∧
              (∀ C, single m R C → records m R C T (restored m R C T)) ∧
              ∀ i j, T i j → ∀ H, binary d R H →
                (keeps d m R B H (fun C => restored m R C T) i j ↔
                  ∀ A, level d R A → H A)) ∧
       ((∀ A, repeats A ↔ equal A Q ∨ blank A) ∧
        ∀ A B, repeats A → repeats B →
          repeats (ReadThrough Q A B) ∧
          ∀ i j, ReadThrough Q A B i j ↔ Q i j ∧ A e e ∧ B e e) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∃ W, combines m R W) ∧
       (∀ m R W, combines m R W → rc_count Q e o m ∧
          ∀ B, single m R B → repeats (W B) ∧ (blank (W B) → finds m R (avoids B)) ∧
            ∀ i j, W B i j ↔ Q i j ∧ ¬ finds m R (avoids B)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            (∃ W, combines m R W) ∧
            ∀ W, combines m R W → ∀ B, single m R B →
              repeats (W B) ∧ equal (W B) (restored m R B Q) ∧
              records m R B Q (W B) ∧
              (finds m R (avoids B) ↔ blank (W B)) ∧
              (¬ finds m R (avoids B) ↔ W B e e))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let off := fun _ : X → X → Prop => ¬ Q e e
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let built := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ T, SameViews Q T → P (fun _ => T)) →
           (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
             P (fun F => choose (F A) U V)) →
           (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
       let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
       let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → SameViews Q (W F)) ∧
         ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
           shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let nested := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → F U → G U
       let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
       let chain := fun d R (Z : X → (X → X → Prop) → Prop) =>
         (∀ i, within d i → binary d R (Z i)) ∧
         (∀ U, level d R U → ¬ Z o U) ∧ (∀ U, level d R U → Z d U) ∧
         (∀ i j, within d i → within d j →
           ((sameOn d R (Z i) (Z j) ↔ SameRow Q i j) ∧
           (ro_less Q e o i j → nested d R (Z i) (Z j) ∧ ∃ A, level d R A ∧ Z j A ∧ ¬ Z i A))) ∧
         ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
           ∃ A, level d R A ∧ ¬ Z i A ∧
             ∀ U, level d R U → (Z j U ↔ Z i U ∨ equal A U)
       let edge := fun A B T => SameViews Q T ∧ equal (ReadThrough Q A T) B
       let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F →
           (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
         ∀ A, level d R A → marks t e (W (equal A))
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level d R (get T) ∧ (finds d R F → F (get T))
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let appendBit := fun D (p : Prop) U => ReadThrough Q U (choose p D Q)
       let fills := fun t d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)) ∧
         ∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (W F)
       let tracks := fun d R (H : (X → X → Prop) → Prop) (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G →
           (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let single := fun m R (B : X → Prop) =>
         binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
         ∀ U, level m R U → (∃ j, query Q e j U) ∧
           ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let thin := fun d R (H : (X → X → Prop) → Prop) =>
         ∀ A B, level d R A → level d R B → ¬ H A → ¬ H B → equal A B
       (∀ t i A B, marks t i A → equal A B → marks t i B) ∧
       (∀ t, IntrinsicSum Q e e t →
          marks t o Q ∧ (∃ D, marks t e D) ∧
          (∀ i A, marks t i A → rc_count Q e o i ∧ (∃ x, A x x) ∧
            (A e e ↔ SameRow Q i o) ∧
            (ReadThrough Q A A e e ↔ A e e) ∧
            ∃ Z, SameViews Q Z ∧ equal (ReadThrough Q A Z) Q ∧ equal (ReadThrough Q Z A) Q) ∧
          ∀ i j A B, marks t i A → marks t j B →
            (equal A B ↔ SameRow Q i j) ∧
            (equal (ReadThrough Q A A) (ReadThrough Q B B) ↔ equal A B) ∧
            (∀ k, IntrinsicSum Q i j k → marks t k (ReadThrough Q A B)) ∧
            (ReadThrough Q A B e e ↔ A e e ∧ B e e)) ∧
       (∀ A B U V, SameViews Q A → SameViews Q B → SameViews Q U → SameViews Q V →
          equal (ReadThrough Q (ReadThrough Q A B) (ReadThrough Q U V))
            (ReadThrough Q (ReadThrough Q A U) (ReadThrough Q B V))) ∧
       (∀ d R W, built d R W → balanced d R W) ∧
       (∀ d R W, balanced d R W →
          (∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)) ∧
          (detects d R W ↔ ∀ F G, binary d R F → binary d R G → nested d R F G →
            (equal (W F) (W G) ↔ sameOn d R F G))) ∧
       (∀ d, rc_count Q e o d →
          within d o ∧ within d d ∧
          ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
            within d i ∧ ro_less Q e o i d) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ Z, chain d R Z) ∧
       (∀ d R W, balanced d R W →
          ∀ A, level d R A → ∀ T, edge (W off) (W (equal A)) T →
          ∀ F G, binary d R F → binary d R G → ¬ F A →
            (∀ U, level d R U → (G U ↔ F U ∨ equal A U)) →
              equal (ReadThrough Q (W F) T) (W G)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ W,
            balanced d R W ↔ ∃ Y, built d R Y ∧ ∀ F, binary d R F → equal (Y F) (W F)) ∧
       (∀ d m i j k, rc_count Q e o d → IntrinsicSum Q d d m →
          within d i → within d j → IntrinsicSum Q i j k → within m k) ∧
       (∀ t d m, IntrinsicSum Q e e t → rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R S T, SameViews Q R → root R S → root R T → ¬ equal S T →
            ∀ Y Z, built d S Y → codes t d S Y → built d T Z → codes t d T Z →
              built m R (fun F => ReadThrough Q (Y F) (Z F)) ∧
              codes t m R (fun F => ReadThrough Q (Y F) (Z F))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ W, built d R W ∧ codes t d R W) ∧
       (∀ d R Z, chain d R Z → ∀ W, balanced d R W → detects d R W →
          ∀ i j, within d i → within d j → (equal (W (Z i)) (W (Z j)) ↔ SameRow Q i j)) ∧
       (∀ t d, IntrinsicSum Q e e t → rc_count Q e o d →
          ∀ R W, balanced d R W → codes t d R W →
            detects d R W ∧
            (∀ Z, chain d R Z → ∀ i, within d i → marks t i (W (Z i))) ∧
            ∀ F, binary d R F →
              (equal (W F) Q ↔ ¬ finds d R F) ∧
              (ReadThrough Q (W F) (W F) e e ↔ ¬ finds d R F)) ∧
       (∀ d R F G, binary d R F → binary d R G → binary d R (fun U => F U ∧ ¬ G U)) ∧
       (∀ d R W, balanced d R W → detects d R W → selects d R W → reflects d R W) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ W, balanced d R W →
            (detects d R W ∧ selects d R W ↔ reflects d R W)) ∧
       (∀ d R A, level d R A → ∀ F, binary d R F →
          ∃ H J, binary d R H ∧ binary d R J ∧ H A ∧ ¬ J A ∧
            ∀ U, level d R U → ¬ equal A U → (H U ↔ F U) ∧ (J U ↔ F U)) ∧
       (∀ t d b, IntrinsicSum Q e e t → ∀ R (Y W : ((X → X → Prop) → Prop) → X → X → Prop),
          (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (Y F)) →
          (∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (Y F)) →
          (∀ F G, binary d R F → binary d R G → (equal (Y F) (Y G) ↔ equal (W F) (W G))) →
          indexed b (fun T => ∃ F, binary d R F ∧ equal (W F) T)) ∧
       (∀ t b D, IntrinsicSum Q e e t → marks t b D →
          (∀ i U, marks t i U → ∀ p,
            (¬ p → marks t i (appendBit D p U)) ∧
            (p → ∀ k, IntrinsicSum Q b i k → marks t k (appendBit D p U))) ∧
          ∀ i j U V, marks t i U → marks t j V → ro_less Q e o i b → ro_less Q e o j b →
            ∀ p q, (p ∨ ¬ p) → (q ∨ ¬ q) →
              (equal (appendBit D p U) (appendBit D q V) ↔ (p ↔ q) ∧ equal U V)) ∧
       (∀ t d b m, IntrinsicSum Q e e t → rc_count Q e o b → ¬ SameRow Q b o → IntrinsicSum Q b b m →
          ∀ R A H J, level d R A → stable H → ¬ H A →
            (∀ U, level d R U → (J U ↔ H U ∨ equal A U)) →
            ∀ W, built d R W → fills t d R b W → tracks d R H W →
              ∃ Y, built d R Y ∧ fills t d R m Y ∧ tracks d R J Y) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ b, rpow_at Q e o t d b → ∀ R, SameViews Q R →
            ∃ W, built d R W ∧ fills t d R b W ∧ reflects d R W) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ p, IntrinsicSum Q d e p → ∀ R, SameViews Q R →
            (∀ W, balanced d R W → detects d R W →
              ∃ H, indexed p H ∧ ∀ T, H T → outputs d R W T) ∧
            ∃ W, built d R W ∧ codes t d R W ∧ fills t d R p W ∧ detects d R W ∧ indexed p (outputs d R W)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ b, rpow_at Q e o t d b → ∀ R, SameViews Q R →
            (∀ W, balanced d R W → detects d R W → selects d R W → indexed b (outputs d R W)) ∧
            ∃ W, built d R W ∧ fills t d R b W ∧ detects d R W ∧ selects d R W ∧ indexed b (outputs d R W)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ W, balanced d R W →
            balanced d R (across W) ∧
            ∀ F G, binary d R F → binary d R G →
              (equal (across W F) (across W G) ↔ equal (W F) (W G) ∨ equal (cross (W F)) (W G)) ∧
              ((∃ x, W F x x) → (∃ y, W G y y) →
                (equal (across W F) (across W G) ↔ equal (W F) (W G)))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ W, (produces d m R W ↔ selects d R W)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ b W, balanced d R W → fills t d R b W →
            indexed b (outputs d R (across W)) ∧
            (detects d R (across W) ↔ detects d R W) ∧
            (reflects d R (across W) ↔ reflects d R W) ∧
            ∀ F G, binary d R F → binary d R G →
              (equal (across W F) (across W G) ↔ equal (W F) (W G))) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d m p b,
            rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧ IntrinsicSum Q d e p ∧
            rpow_at Q e o t d b ∧ level m Q Q ∧
            ∀ R, SameViews Q R →
              (∀ W, balanced d R W → detects d R (across W) →
                (∃ H, indexed p H ∧ ∀ T, H T → outputs d R (across W) T) ∧
                (produces d m R (across W) ↔ reflects d R (across W)) ∧
                (produces d m R (across W) → indexed b (outputs d R (across W)))) ∧
              (∃ W, built d R W ∧ detects d R (across W) ∧ indexed p (outputs d R (across W)) ∧
                (∀ F, binary d R F → single m R (forbid d R F) ∧
                  (query Q e e (W F) ↔ ¬ finds m R (avoids (forbid d R F))) ∧
                  (¬ query Q e e (W F) ↔ finds m R (avoids (forbid d R F)))) ∧
                ∀ A B, level d R A → level d R B → ¬ equal A B →
                  equal (across W (equal A)) (across W (equal B)) ∧ ¬ produces d m R (across W)) ∧
              ∃ Y, built d R Y ∧ detects d R (across Y) ∧ produces d m R (across Y) ∧
                indexed b (outputs d R (across Y))) ∧
       (∀ d R W, balanced d R W → selects d R W → ∃ A, level d R A ∧
          ∀ F G, binary d R F → binary d R G →
            (sameOn d R F G ↔ equal (W F) (W G) ∧ (F A ↔ G A))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ H, binary d R H → thin d R H →
            ∀ W, tracks d R H W → selects d R W) ∧
       (∀ t d p, IntrinsicSum Q e e t → rc_count Q e o p →
          ∀ R H, binary d R H → indexed p (fun U => level d R U ∧ H U) →
            ∀ b, rpow_at Q e o t p b →
              ∃ W, built d R W ∧ fills t d R b W ∧ tracks d R H W) ∧
       (∀ t d b, IntrinsicSum Q e e t → ∀ R A, level d R A →
          ∀ Y, fills t d R b Y → tracks d R (fun U => ¬ equal A U) Y →
          ∀ W : ((X → X → Prop) → Prop) → X → X → Prop,
            (∀ F G, binary d R F → binary d R G →
              (sameOn d R F G ↔ equal (W F) (W G) ∧ (F A ↔ G A))) →
            ∃ H, indexed b H ∧ ∀ T, H T → outputs d R W T) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R A, level d R A → ∀ b Y, built d R Y → fills t d R b Y →
            tracks d R (fun U => ¬ equal A U) Y →
            ∃ W, built d R W ∧ reflects d R W ∧ tracks d R (fun U => ¬ equal A U) (across W) ∧
              (∀ F, binary d R F → (F A → equal (W F) (cross (Y F))) ∧
                (¬ F A → equal (W F) (Y F))) ∧
              ∀ F, binary d R F → equal (across W F) (across Y F)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d m p b,
            rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ rpow_at Q e o t p b ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (∀ W, balanced d R W → produces d m R (across W) →
                ∃ A, level d R A ∧
                  (∀ F G, binary d R F → binary d R G →
                    (sameOn d R F G ↔ equal (across W F) (across W G) ∧ (F A ↔ G A))) ∧
                  ∃ H, indexed b H ∧ ∀ T, H T → outputs d R (across W) T) ∧
              ∀ A, level d R A →
                ∃ W, built d R W ∧ reflects d R W ∧ detects d R W ∧ produces d m R W ∧
                  tracks d R (fun U => ¬ equal A U) (across W) ∧
                  indexed b (outputs d R (across W)) ∧ produces d m R (across W) ∧
                  equal (across W off) (across W (equal A)) ∧ ¬ detects d R (across W))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let off := fun _ : X → X → Prop => ¬ Q e e
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let walk := fun t n d R M Y H =>
         ∀ P : X → X → (X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
             P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
           (∀ i j k l A S T B C V W J L,
             rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
             SameViews Q A → root A S → root A T → ¬ equal S T →
             P i k S B V J → P i k T C W L →
             P j l A (fun F => ReadThrough Q (B F) (C F))
               (fun F => choose (query Q e e (B F)) (W F) (V F))
               (fun F U => level k S U ∨
                 (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
           P n d R M Y H
       let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
         (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
           (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
       let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
       let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
           (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
       let covers := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop)
           (H : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
         (∀ F U, H F U → level d R U) ∧
         (∀ F G, binary d R F → binary d R G →
           (∀ U, H F U → (F U ↔ G U)) → equal (Y F) (Y G) ∧ ∀ U, H F U ↔ H G U) ∧
         ∀ U, H off U ↔ level d R U ∧ ¬ equal (Y off) U
       let asks := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, SameRow Q j o → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
       let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → SameViews Q (W F)) ∧
         ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
           shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level d R (get T) ∧ (finds d R F → F (get T))
       let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
       let built := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ T, SameViews Q T → P (fun _ => T)) →
           (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
             P (fun F => choose (F A) U V)) →
           (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
       let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F →
           (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
         ∀ A, level d R A → marks t e (W (equal A))
       let traces := fun d R m (Y W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → level m Q (Y F)) ∧
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (W F) (W G)
       let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
         ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
           (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
       let driven := fun n d R Y H =>
         ∀ P : X → X → (X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ j k A, SameRow Q j o → SameRow Q k e → SameViews Q A →
             P j k A (fun _ => A) (fun _ _ => ¬ Q e e)) →
           (∀ i j k l A S T B V W J L,
             rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
             SameViews Q A → root A S → root A T → ¬ equal S T →
             emptyOn k S B → P i k S V J → P i k T W L →
             P j l A (fun F => choose (B F) (W F) (V F))
               (fun F U => level k S U ∨ (B F ∧ L F U) ∨ (¬ B F ∧ J F U))) →
           P n d R Y H
       (∀ d m, rc_count Q e o d → rc_count Q e o m →
          ∀ F G, indexed d F → indexed m G → (∀ U, F U → G U) → ¬ ro_less Q e o m d) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R S T, SameViews Q R → root R S → root R T → ¬ equal S T →
            ∀ U, (level m R U ↔ level d S U ∨ level d T U) ∧
              (level d S U → ¬ level d T U)) ∧
       (∀ t n d j m, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t j m →
          (ro_less Q e o n j ↔ ro_less Q e o d m)) ∧
       (∀ d p, rc_count Q e o d → IntrinsicSum Q d e p →
          ∀ F, indexed d F → ∀ A, (∀ U, F U → ¬ equal A U) →
            indexed p (fun U => F U ∨ equal A U)) ∧
       (∀ d, rc_count Q e o d → ∀ F, indexed d F →
          ∀ Y : (X → X → Prop) → X → X → Prop,
            (∀ A B, F A → F B → equal (Y A) (Y B) → equal A B) →
            ∃ H, indexed d H ∧ ∀ T, H T → ∃ A, F A ∧ equal (Y A) T) ∧
       (∃ name : (X → X → Prop) → Prop → X → X → Prop,
          (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
          ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
            (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → indexed d (level d R)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R h W, asks d R h W →
          ∃ m, rpow_at Q e o t h m ∧ ∃ Y, traces d R m Y W) ∧
       (∀ d m, rc_count Q e o d → ∀ R, indexed d (level d R) →
          ∀ Y W, traces d R m Y W → selects d R W →
            (∃ H, indexed d H ∧ ∀ T, H T → level m Q T) ∧
            (separates d R W → ∀ p, IntrinsicSum Q d e p →
              ∃ H, indexed p H ∧ ∀ T, H T → level m Q T)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h W, asks d R h W → selects d R W →
            ¬ ro_less Q e o h n ∧ (separates d R W → ro_less Q e o n h)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ M Y H, walk t n d R M Y H) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n d R M Y H, walk t n d R M Y H →
          SameViews Q R ∧ built d R M ∧ codes t d R M) ∧
       (∀ d R W, selects d R W → ∀ H, binary d R H →
          (∀ F, binary d R F → (∀ U, level d R U → H U → ¬ F U) → equal (W off) (W F)) →
          (∃ A, level d R A ∧ ∀ U, level d R U → ¬ equal A U → H U) ∧
          (separates d R W → ∀ U, level d R U → H U)) ∧
       (∀ d p, rc_count Q e o d → IntrinsicSum Q d e p →
          ∀ R, indexed d (level d R) → ∀ name, tags name → ∀ Y, chooses d R Y →
            (∀ U, outputs d R Y U ↔ level d R U) ∧ detects d R (report name Y) ∧
              indexed p (outputs d R (report name Y))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R M, codes t d R M →
          emptyOn d R (fun F => query Q e e (M F))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n d R M Y H, walk t n d R M Y H → driven n d R Y H) ∧
       (∀ k S B, emptyOn k S B → ∀ F G, binary k S F → binary k S G →
          sameOn k S F G → (B F ↔ B G)) ∧
       (∀ n d R Y H, driven n d R Y H → chooses d R Y) ∧
       (∀ d m R S, (∀ U, level d S U → level m R U) →
          ∀ n Y, asks d S n Y → asks m R n Y) ∧
       (∀ name, tags name → ∀ n d R Y H, driven n d R Y H →
          asks d R n Y ∧ ∀ j, IntrinsicSum Q n e j → asks d R j (report name Y)) ∧
       (∀ n d R Y H, driven n d R Y H → covers d R Y H) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ name, tags name → ∀ Y, chooses d R Y →
            selects d R Y ∧ selects d R (report name Y) ∧ selects d R (across (report name Y)) ∧
            ¬ separates d R Y ∧ ¬ separates d R (across (report name Y)) ∧
            ∀ F, binary d R F →
              level m R (report name Y F) ∧
              equal (ReadThrough Q (report name Y F) (report name Y F)) (Y F) ∧
              equal (cross (across (report name Y) F)) (Y F) ∧
              (avoids (forbid d R F) (report name Y F) ↔ finds m R (avoids (forbid d R F)))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ name, tags name → ∀ Y, chooses d R Y →
            detects d R (report name Y) → selects d R (report name Y) →
            (balanced d R (report name Y) ↔ SameRow Q n o)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R Y H, chooses d R Y → covers d R Y H → ∀ name, tags name →
            binary d R (H off) ∧
            (∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ indexed p (H off)) ∧
            (∀ U, (H off U ∨ equal (Y off) U) ↔ level d R U) ∧
            ∀ F, binary d R F → (∀ U, H off U → ¬ F U) →
              equal (Y off) (Y F) ∧
              (equal (report name Y off) (report name Y F) ↔ ¬ F (Y off))) ∧
       (∃ t name, IntrinsicSum Q e e t ∧ tags name ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d m j p,
            rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧
            IntrinsicSum Q d e p ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (∀ W, produces d m R W →
                (∀ h, asks d R h W → ¬ ro_less Q e o h n ∧ (separates d R W → ro_less Q e o n h)) ∧
                ∀ G, binary d R G →
                  (∀ F, binary d R F → (∀ U, level d R U → G U → ¬ F U) → equal (W off) (W F)) →
                  (∃ A, level d R A ∧ ∀ U, level d R U → ¬ equal A U → G U) ∧
                  (separates d R W → ∀ U, level d R U → G U)) ∧
              ∃ M Y H, walk t n d R M Y H ∧ chooses d R Y ∧ covers d R Y H ∧
                asks d R n Y ∧ produces d m R Y ∧ ¬ separates d R Y ∧ indexed d (outputs d R Y) ∧
                binary d R (H off) ∧ (∃ q, rc_count Q e o q ∧ IntrinsicSum Q q e d ∧ indexed q (H off)) ∧
                (∀ U, (H off U ∨ equal (Y off) U) ↔ level d R U) ∧
                asks d R j (report name Y) ∧ produces d m R (report name Y) ∧
                detects d R (report name Y) ∧ indexed p (outputs d R (report name Y)) ∧
                (balanced d R (report name Y) ↔ SameRow Q n o) ∧
                produces d m R (across (report name Y)) ∧ ¬ separates d R (across (report name Y)) ∧
                ∀ F, binary d R F →
                  level m R (report name Y F) ∧
                  equal (cross (across (report name Y) F)) (Y F) ∧
                  (avoids (forbid d R F) (report name Y F) ↔ finds m R (avoids (forbid d R F))))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let off := fun _ : X → X → Prop => ¬ Q e e
       let on := fun _ : X → X → Prop => Q e e
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let localAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) F A =>
         ∀ G, binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let viaTable := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∃ W, supplied d R W ∧ cells d R W ∧
           ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → (B F ↔ B G)
       let usesOne := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ A, level d R A ∧ ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → (B F ↔ B G)
       let viaUnit := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W, cells d R W ∧ ∀ F, binary d R F → SameViews Q (W F) ∧ (query Q e e (W F) ↔ B F)
       let scans := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             viaTable d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W, cells d R W ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let returnsViaPair := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level d R (get T) ∧ (finds d R F → F (get T))
       let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let overlay := fun m R B (T : X → X → Prop) i j =>
         T i j ∨ level m R (target Q i j) ∧ avoids B (target Q i j)
       let cover := fun d m R F => overlay m R (forbid d R F) Q
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F →
           (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
         ∀ A, level d R A → marks t e (W (equal A))
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let viaGate := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ A U V, level d R A ∧ SameViews Q U ∧ SameViews Q V ∧
           ∀ F, binary d R F →
             (query Q e e (choose (F A) U V) ↔ B F) ∧
             (cross (paired (choose (F A) U V)) e e ↔ B F)
       let built := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ T, SameViews Q T → P (fun _ => T)) →
           (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
             P (fun F => choose (F A) U V)) →
           (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
       let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
         ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
           (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
       let nested := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → F U → G U
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let chain := fun d R (Z : X → (X → X → Prop) → Prop) =>
         (∀ i, within d i → binary d R (Z i)) ∧
         (∀ U, level d R U → ¬ Z o U) ∧ (∀ U, level d R U → Z d U) ∧
         (∀ i j, within d i → within d j →
           ((sameOn d R (Z i) (Z j) ↔ SameRow Q i j) ∧
           (ro_less Q e o i j → nested d R (Z i) (Z j) ∧ ∃ A, level d R A ∧ Z j A ∧ ¬ Z i A))) ∧
         ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
           ∃ A, level d R A ∧ ¬ Z i A ∧
             ∀ U, level d R U → (Z j U ↔ Z i U ∨ equal A U)
       (∀ d R W, (∀ F, binary d R F → ∃ A, level d R A ∧ localAt d R W F A) ↔
          ∃ A, level d R A ∧ fixedAt d R W A) ∧
       (∀ d R A, level d R A → ∀ h j, rc_count Q e o h → IntrinsicSum Q h e j →
          ∀ H, binary d R H →
          ∀ k, rc_count Q e o k → ¬ ro_less Q e o h k → indexed k H →
            binary d R (fun U => H U ∨ equal A U) ∧
            ∃ l, rc_count Q e o l ∧ ¬ ro_less Q e o j l ∧ indexed l (fun U => H U ∨ equal A U)) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R → ∀ W, selects d R W → ∀ H, binary d R H →
            (∀ F, binary d R F → (∀ U, level d R U → H U → ¬ F U) → equal (W off) (W F)) →
            ∀ k h, rc_count Q e o k → rc_count Q e o h → indexed k H → ¬ ro_less Q e o h k →
              ¬ ro_less Q e o h p ∧ (separates d R W → ¬ ro_less Q e o h d)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ A0, level d R A0 → cells d R (cover d m R)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ((∃ A, level d R A ∧ ∀ F G, binary d R F → binary d R G →
              (F A ↔ G A) → (¬ finds d R F ↔ ¬ finds d R G)) ↔ SameRow Q n o)) ∧
       (∃ D, SameViews Q D ∧ ∀ b : Prop, b ∨ ¬ b →
          SameViews Q (choose b Q D) ∧ (query Q e e (choose b Q D) ↔ b) ∧
          ∀ c : Prop, c ∨ ¬ c → (equal (choose b Q D) (choose c Q D) ↔ (b ↔ c))) ∧
       (∀ d R W, supplied d R W → (cells d R W ↔ ∃ A, level d R A ∧ fixedAt d R W A)) ∧
       (∀ d R B, (∀ F, binary d R F → B F ∨ ¬ B F) →
          (viaTable d R B ↔ usesOne d R B) ∧ (usesOne d R B ↔ viaUnit d R B)) ∧
       (∀ d R h W, scans d R h W → rc_count Q e o h ∧
          ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧
            (∀ F, binary d R F → (∀ U, level d R U → H U → ¬ F U) → equal (W off) (W F)) ∧
            ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H) ∧
       (∀ d, rc_count Q e o d → ∀ R Z, chain d R Z → ∀ k, within d k →
          ∀ T (out : (X → X → Prop) → X → X → Prop),
            ∃ W, scans d R k W ∧ ∀ F, binary d R F →
              (∃ U, level d R U ∧ Z k U ∧ F U ∧ equal (W F) (out U)) ∨
              ((∀ U, level d R U → Z k U → ¬ F U) ∧ equal (W F) T)) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R → ∃ A W, level d R A ∧ scans d R p W ∧ selects d R W ∧
            (∀ F, binary d R F → level d R (W F)) ∧ equal (W off) (W (equal A)) ∧
            ¬ separates d R W) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ A, level d R A →
            ∃ W, scans d R d W ∧ selects d R W ∧ detects d R W ∧
              ∀ F, binary d R F → SameViews Q (W F)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ A, level d R A →
            cells d R (cover d m R) ∧
            (∀ F, binary d R F →
              (named (cover d m R F) ↔ ¬ finds d R F) ∧
              (query Q e e (cover d m R F) ↔ ¬ finds d R F)) ∧
            (viaTable d R (fun F => ¬ finds d R F) ↔ SameRow Q n o) ∧
            (viaUnit d R (fun F => ¬ finds d R F) ↔ SameRow Q n o) ∧
            ∃ M, built d R M ∧ codes t d R M ∧ supplied d R M ∧
              emptyOn d R (fun F => query Q e e (M F)) ∧ (cells d R M ↔ SameRow Q n o)) ∧
       (∀ d R B, (∀ F, binary d R F → B F ∨ ¬ B F) →
          (viaTable d R B ↔ viaPair d R B) ∧
          (∀ U, SameViews Q U → SameViews Q (paired U) ∧
            equal (cross (paired U)) (ReadThrough Q U U) ∧
            (cross (paired U) e e ↔ query Q e e U))) ∧
       (∀ d R,
          (∀ W, supplied d R W → (cells d R W ↔
            ∃ A, level d R A ∧ ∀ F, binary d R F → equal (W F) (choose (F A) (W on) (W off)))) ∧
          ∀ B, (∀ F, binary d R F → B F ∨ ¬ B F) → (viaPair d R B ↔ viaGate d R B)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h W, scans d R h W → separates d R W → ¬ ro_less Q e o h d) ∧
       (∀ d R h W, scans d R h W ↔ returnsViaPair d R h W) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d m p, rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (viaPair d R (fun F => ¬ finds d R F) ↔ SameRow Q n o) ∧
              (∀ h W, scans d R h W ↔ returnsViaPair d R h W) ∧
              (∀ h W, returnsViaPair d R h W →
                (produces d m R W → ¬ ro_less Q e o h p) ∧
                (separates d R W → ¬ ro_less Q e o h d)) ∧
              (∃ A W, level d R A ∧ returnsViaPair d R p W ∧ produces d m R W ∧
                (∀ F, binary d R F → level d R (W F)) ∧ equal (W off) (W (equal A)) ∧
                ¬ separates d R W) ∧
              ∃ W, returnsViaPair d R d W ∧ produces d m R W ∧ detects d R W ∧
                ∀ F, binary d R F → SameViews Q (W F))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
         L W ∨ derives d R V W
       let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let joins := fun d R k L W =>
         ∀ P : X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V, SameRow Q i o → S V → P i S V) →
           (∀ i j (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i (put d R S V) U → P j S U) →
           P k L W
       let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let covered := fun d R h W =>
         ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧ supports d R H W ∧
           ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H
       let bundle := fun (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) k H =>
         ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
           (∀ i j (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) Y,
             rc_count Q e o i → IntrinsicSum Q i e j → L Y → P i D →
             P j (fun F G => D F G ∧ equal (Y F) (Y G))) → P k H
       let layers := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i Y, SameRow Q i o → initial d R Y → P i Y) →
           (∀ i j Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
             combines d R Y Z V → P i Y → P i Z → P j V) → P h W
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let small := fun t d R b (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let factors := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun _ => Q)) →
           (∀ i j A U Y, rc_count Q e o i → IntrinsicSum Q i e j →
             level d R A → SameViews Q U → P i Y →
             P j (fun F => ReadThrough Q (Y F) (choose (F A) U Q))) → P h W
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let carries := fun t d R h b W =>
         ∃ M, factors d R h M ∧ small t d R b M ∧
           (∀ F, binary d R F → SameViews Q (M F) ∧ SameViews Q (across M F) ∧
             equal (cross (across M F)) (ReadThrough Q (M F) (M F))) ∧
           derives d R M (across M) ∧ derives d R (across M) M ∧ derives d R (across M) W
       let built := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ T, SameViews Q T → P (fun _ => T)) →
           (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
             P (fun F => choose (F A) U V)) →
           (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
       let records := fun t d R i b (H : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) W =>
         factors d R i W ∧ small t d R b W ∧
         ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → H F G
       let afterPair := fun t n d p b R W =>
         layers d R n W ∧
         ((SameRow Q p o ∨ SameRow Q p e) → layers d R o W ∧ joins d R o (initial d R) W) ∧
         ∀ k, rc_count Q e o k → IntrinsicSum Q k e p →
           joins d R k (initial d R) W ∧ carries t d R p b W
       let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let off := fun _ : X → X → Prop => ¬ Q e e
       let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let walk := fun t n d R M Y H =>
         ∀ P : X → X → (X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
             P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
           (∀ i j k l A S T B C V W J L,
             rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
             SameViews Q A → root A S → root A T → ¬ equal S T →
             P i k S B V J → P i k T C W L →
             P j l A (fun F => ReadThrough Q (B F) (C F))
               (fun F => choose (query Q e e (B F)) (W F) (V F))
               (fun F U => level k S U ∨
                 (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
           P n d R M Y H
       let bounds := fun n d m p R =>
         ∀ W,
           (∀ k, joins d R k (initial d R) W → ∀ h, IntrinsicSum Q k e h →
             (produces d m R W → ¬ ro_less Q e o h p) ∧
             (separates d R W → ¬ ro_less Q e o h d)) ∧
           (∀ i, layers d R i W →
             (produces d m R W → ro_less Q e o i n → SameRow Q p e ∧ SameRow Q i o) ∧
             (separates d R W → ¬ ro_less Q e o i n))
       let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
         ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
           (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
       let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level d R (get T) ∧ (finds d R F → F (get T))
       (∀ d R h D, bundle (initial d R) h D → rc_count Q e o h ∧
          ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧
            (∀ F G, binary d R F → binary d R G →
              (∀ U, level d R U → H U → (F U ↔ G U)) → D F G) ∧
            ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H) ∧
       (∀ t n d R M Y H, walk t n d R M Y H → layers d R n M) ∧
       (∀ d R k (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop)
            (Y Z V : ((X → X → Prop) → Prop) → X → X → Prop),
          L Y → combines d R Y Z V →
            ∀ H, bundle (put d R L V) k H → ∃ J, bundle L k J ∧
              ∀ F G, binary d R F → binary d R G → J F G → equal (Z F) (Z G) → H F G) ∧
       (∀ d R k L W, joins d R k L W → rc_count Q e o k ∧
          ∀ h, IntrinsicSum Q k e h → ∃ H, bundle L h H ∧
            ∀ F G, binary d R F → binary d R G → H F G → equal (W F) (W G)) ∧
       (∀ d R k L W, joins d R k L W →
          ∀ (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) i V, (∀ Y, L Y → S Y) → rc_count Q e o i →
            (∀ T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), (∀ Y, S Y → T Y) → T W → joins d R i T V) →
            ∃ h, IntrinsicSum Q i k h ∧ joins d R h S V) ∧
       (∀ d R k L W, joins d R k L W → ∀ h, SameRow Q k h → joins d R h L W) ∧
       (∀ d R L p q a b m, rc_count Q e o p → rc_count Q e o q →
          IntrinsicSum Q p e a → IntrinsicSum Q q e b → IntrinsicSum Q a b m →
          ∀ Y Z V, joins d R p L Y → joins d R q L Z → combines d R Y Z V →
            ∃ j, rc_count Q e o j ∧ IntrinsicSum Q j e m ∧ joins d R j L V) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R h W, layers d R h W →
          rc_count Q e o h ∧ ∀ b, rpow_at Q e o t h b →
            ∃ j, rc_count Q e o j ∧ IntrinsicSum Q j e b ∧ joins d R j (initial d R) W) ∧
       (∀ d R k W, joins d R k (initial d R) W →
          ∀ V, derives d R W V → joins d R k (initial d R) V) ∧
       (∀ t d b m, IntrinsicSum Q e e t → rc_count Q e o b → ¬ SameRow Q b o → IntrinsicSum Q b b m →
          ∀ R A, level d R A → ∀ W, small t d R b W →
            ∃ D, SameViews Q D ∧ small t d R m (fun F => ReadThrough Q (W F) (choose (F A) D Q)) ∧
              ∀ F G, binary d R F → binary d R G →
                (equal (ReadThrough Q (W F) (choose (F A) D Q))
                  (ReadThrough Q (W G) (choose (G A) D Q)) ↔ (F A ↔ G A) ∧ equal (W F) (W G))) ∧
       (∀ d R A, level d R A → ∀ h, rc_count Q e o h →
          ∀ k, rc_count Q e o k → ¬ ro_less Q e o h k →
            ∀ H : (X → X → Prop) → Prop, (∀ U, H U → level d R U) → indexed k H →
              ∃ D, bundle (initial d R) h D ∧
                ∀ F G, binary d R F → binary d R G → D F G → ∀ U, H U → (F U ↔ G U)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n d R M Y H, walk t n d R M Y H →
          ∀ W, supports d R (level d R) W → layers d R n W) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R i j, rc_count Q e o i → IntrinsicSum Q i e j →
          ∀ b m, rpow_at Q e o t i b → IntrinsicSum Q b b m →
          ∀ H W, records t d R i b H W → ∀ Y, initial d R Y →
            ∃ V, records t d R j m (fun F G => H F G ∧ equal (Y F) (Y G)) V) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R h D, bundle (initial d R) h D →
          ∀ b, rpow_at Q e o t h b → ∃ W, records t d R h b D W) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R b W, small t d R b W →
          (∀ F, binary d R F → SameViews Q (W F) ∧ SameViews Q (across W F) ∧
            equal (cross (across W F)) (ReadThrough Q (W F) (W F))) ∧
          derives d R W (across W) ∧ derives d R (across W) W) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R → ∀ W H, binary d R H → supports d R H W →
            ∀ k, rc_count Q e o k → indexed k H →
              (selects d R W → ¬ ro_less Q e o k p) ∧ (separates d R W → ¬ ro_less Q e o k d)) ∧
       (∀ d R h W, factors d R h W → built d R W ∧
          (SameRow Q h o → ∀ F G, binary d R F → binary d R G → equal (W F) (W G)) ∧
          ∀ k, rc_count Q e o k → IntrinsicSum Q k e h → joins d R k (initial d R) W) ∧
       (∀ d R k W, joins d R k (initial d R) W → rc_count Q e o k ∧
          ∀ h, IntrinsicSum Q k e h → covered d R h W) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R A, level d R A → ∀ k h b, rc_count Q e o k →
          IntrinsicSum Q k e h → rpow_at Q e o t h b → ∀ W,
            (joins d R k (initial d R) W ↔ covered d R h W) ∧
            (covered d R h W ↔ carries t d R h b W)) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R → ∀ W h, rc_count Q e o h → covered d R h W →
            (selects d R W → ¬ ro_less Q e o h p) ∧
            (separates d R W → ¬ ro_less Q e o h d)) ∧
       (∀ t n d p h b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t h b →
          ¬ ro_less Q e o b p → ro_less Q e o h n → SameRow Q p e ∧ SameRow Q h o) ∧
       (∀ t n d p m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → bounds n d m p R) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R M Y H, walk t n d R M Y H → ∀ W,
            (supports d R (level d R) W ↔ layers d R n W) ∧
            (layers d R n W ↔ joins d R p (initial d R) W)) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d → rc_count Q e o p →
          IntrinsicSum Q p e d → ∀ R A, level d R A → ∀ W, tracks d R (fun U => ¬ equal A U) W →
            covered d R p W ∧ supports d R (level d R) W ∧
            (SameRow Q p o → initial d R W) ∧ (SameRow Q p e → initial d R W)) ∧
       (∀ t n d p b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t p b →
          ∀ R M Y H, walk t n d R M Y H → ∀ A, level d R A →
            ∀ W, tracks d R (fun U => ¬ equal A U) W → afterPair t n d p b R W) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d m p b c,
            rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            rpow_at Q e o t p b ∧ rpow_at Q e o t d c ∧ level d Q Q ∧
            ∀ R, SameViews Q R → bounds n d m p R ∧
              (∃ M Y H, walk t n d R M Y H ∧ layers d R n M ∧ joins d R p (initial d R) M ∧
                emptyOn d R (fun F => query Q e e (M F)) ∧ separates d R M) ∧
              (∃ A, level d R A) ∧
              ∀ A, level d R A → ∃ W,
                produces d m R W ∧ detects d R W ∧ layers d R n W ∧
                joins d R p (initial d R) W ∧ carries t d R d c W ∧
                tracks d R (fun U => ¬ equal A U) (across W) ∧
                produces d m R (across W) ∧ equal (across W off) (across W (equal A)) ∧
                ¬ separates d R (across W) ∧ afterPair t n d p b R (across W))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let built := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ T, SameViews Q T → P (fun _ => T)) →
           (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
             P (fun F => choose (F A) U V)) →
           (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
       let fills := fun t d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)) ∧
         ∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (W F)
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let checksAll := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T → ∀ U, level m R U →
             (check T U ↔ avoids (forbid d R F) U)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W, cells d R W ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let returnsViaPair := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let asks := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, SameRow Q j o → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → level b Q (W F)
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let traces := fun d R m (Y W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → level m Q (Y F)) ∧
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (W F) (W G)
       let conflict := fun d m R (F G : (X → X → Prop) → Prop) =>
         ∃ U, level m R U ∧
           ((avoids (forbid d R F) U ∧ ¬ avoids (forbid d R G) U) ∨
            (avoids (forbid d R G) U ∧ ¬ avoids (forbid d R F) U))
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let protects := fun d R b (W Z : ((X → X → Prop) → Prop) → X → X → Prop) =>
         fits d R b Z ∧ (∀ F, binary d R F → root (W F) (Z F) ∧ equal (cross (across Z F)) (W F)) ∧
           ∀ F G, binary d R F → binary d R G →
             (equal (across Z F) (across Z G) ↔ equal (W F) (W G))
       let retains := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let viaTable := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∃ W, supplied d R W ∧ cells d R W ∧
           ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → (B F ↔ B G)
       let scans := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             viaTable d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
       let nested := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → F U → G U
       let chain := fun d R (Z : X → (X → X → Prop) → Prop) =>
         (∀ i, within d i → binary d R (Z i)) ∧
         (∀ U, level d R U → ¬ Z o U) ∧ (∀ U, level d R U → Z d U) ∧
         (∀ i j, within d i → within d j →
           ((sameOn d R (Z i) (Z j) ↔ SameRow Q i j) ∧
           (ro_less Q e o i j → nested d R (Z i) (Z j) ∧ ∃ A, level d R A ∧ Z j A ∧ ¬ Z i A))) ∧
         ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
           ∃ A, level d R A ∧ ¬ Z i A ∧
             ∀ U, level d R U → (Z j U ↔ Z i U ∨ equal A U)
       let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
       let loses := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∃ G, binary d R G ∧ ¬ sameOn d R F G ∧
           equal (cross (W F)) (W G) ∧ equal (across W F) (across W G)
       let recovers := fun (H get : (X → X → Prop) → X → X → Prop) =>
         ∀ U, SameViews Q U → ∀ T, equal (paired U) T → equal (H U) (get T)
       let invariant := fun H : (X → X → Prop) → X → X → Prop =>
         (∀ U V, SameViews Q U → SameViews Q V → equal U V → equal (H U) (H V)) ∧
         ∀ U, SameViews Q U → equal (H U) (H (cross U))
       let signal := fun D (U : X → X → Prop) (F : (X → X → Prop) → Prop) =>
         choose (F (ReadThrough Q U U)) Q D
       let off := fun _ : X → X → Prop => ¬ Q e e
       (∀ d, rc_count Q e o d → ∀ F, indexed d F →
          ∀ Y : (X → X → Prop) → (X → X → Prop) → Prop,
            (∀ A, F A → ∃ U, Y A U) →
            (∀ A B U V, F A → F B → Y A U → Y B V → equal U V → equal A B) →
            ∃ H, indexed d H ∧ ∀ T, H T → ∃ A U, F A ∧ Y A U ∧ equal U T) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ W, checksAll d m R W ↔ retains d R W) ∧
       (∀ d, rc_count Q e o d → ∀ R Z, chain d R Z → ∀ k, within d k →
          ∀ W, supports d R (Z k) W → ∃ Y, scans d R k Y ∧ asks d R k Y ∧
            ∀ F, binary d R F → equal (Y F) (W F)) ∧
       (∀ b, rc_count Q e o b → ∀ H G, indexed b H → indexed b G →
          (∀ U, H U → G U) → (∀ T U, G T → G U → equal T U ∨ ¬ equal T U) →
          ∀ T, G T → ∃ U, H U ∧ equal U T) ∧
       (∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∀ W, retains d R W →
            ∀ S : (X → X → Prop) → Prop,
              (∀ F, binary d R F → ∃ G, binary d R G ∧ sameOn d R F G ∧ S (W G)) →
              ∃ H, indexed b H ∧ ∀ T, H T → ∃ G, binary d R G ∧ S (W G) ∧ equal (W G) T) ∧
       (∃ D, SameViews Q D ∧ ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            ∀ U, level m R U → cells d R (signal D U) ∧
              ∀ F, binary d R F → SameViews Q (signal D U F) ∧
                (cross (paired (signal D U F)) e e ↔ avoids (forbid d R F) U) ∧
                ∀ V, level m R V → ∀ G, binary d R G →
                  (equal (paired (signal D U F)) (paired (signal D V G)) ↔
                    (avoids (forbid d R F) U ↔ avoids (forbid d R G) V))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ U, level m R U →
            viaPair d R (fun F => avoids (forbid d R F) U) ∧
            (∃ F, binary d R F ∧ avoids (forbid d R F) U) ∧
            (∃ F, binary d R F ∧ ¬ avoids (forbid d R F) U)) ∧
       (∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∀ W, retains d R W →
            (∀ h c, rpow_at Q e o t h c → fits d R c W → ¬ ro_less Q e o h d) ∧
            (fits d R b W → reflects d R W ∧ ∀ T, outputs d R W T ↔ level b Q T)) ∧
       (∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∀ W, retains d R W → fits d R b W →
            reflects d R W ∧ (∀ T, outputs d R W T ↔ level b Q T) ∧ loses d R W) ∧
       (∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R W, fits d R b W → ∃ Z, protects d R c W Z) ∧
       (∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∀ h c, rpow_at Q e o t h c →
            ∀ W, fits d R c W → retains d R (across W) → ro_less Q e o d h) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ W, (∀ F, binary d R F → SameViews Q (W F)) →
            (checksAll d m R (across W) ↔ checksAll d m R W ∧
              ∀ F G, binary d R F → binary d R G → equal (cross (W F)) (W G) → sameOn d R F G)) ∧
       (∀ t n d m b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → rpow_at Q e o t d b →
          ∀ R, SameViews Q R →
            ∃ M W, built d R M ∧ fills t d R b M ∧ indexed b (outputs d R (across M)) ∧
              checksAll d m R (across M) ∧ produces d m R (across M) ∧
              (∀ F, binary d R F → equal (W F) (across M F)) ∧
              returnsViaPair d R d W ∧ asks d R d W ∧ checksAll d m R W) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ F G, binary d R F → binary d R G →
            (¬ sameOn d R F G ↔ conflict d m R F G)) ∧
       (∃ lift : (X → X → Prop) → X → X → Prop,
          (∀ T, SameViews Q T → SameViews Q (lift T) ∧ equal (paired (lift T)) T) ∧
          (∀ U, SameViews Q U → ∀ T, equal (paired U) T →
            equal U (lift T) ∨ equal (cross U) (lift T)) ∧
          (∀ H, ((∃ get, recovers H get) ↔ invariant H) ∧
            (invariant H ↔ recovers H (fun T => H (lift T)))) ∧
          recovers (fun U => ReadThrough Q U U) cross ∧
          ¬ ∃ get, recovers (fun U => U) get) ∧
       (∀ t n d m b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → rpow_at Q e o t d b →
          ∀ R, SameViews Q R →
            ∀ h W, asks d R h W → checksAll d m R W →
              ¬ ro_less Q e o h d ∧
              (SameRow Q h d → ∃ Y, traces d R b Y W ∧ checksAll d m R Y)) ∧
       (∀ t n d m b c, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → rpow_at Q e o t d b → IntrinsicSum Q b b c →
          ∀ R, SameViews Q R →
            ∀ Y, fits d R b Y → checksAll d m R Y →
              reflects d R Y ∧ (∀ T, outputs d R Y T ↔ level b Q T) ∧
              ¬ checksAll d m R (across Y) ∧
              (¬ finds m R (avoids (forbid d R off)) ∧
                ∃ G, binary d R G ∧ finds m R (avoids (forbid d R G)) ∧
                  equal (across Y off) (across Y G)) ∧
              (∀ F, binary d R F → ∃ G, binary d R G ∧ conflict d m R F G ∧
                equal (cross (Y F)) (Y G) ∧ equal (across Y F) (across Y G)) ∧
              ∃ Z, protects d R c Y Z ∧ checksAll d m R (across Z)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d m b j c,
            rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧ rpow_at Q e o t d b ∧
            IntrinsicSum Q d e j ∧ IntrinsicSum Q b b c ∧ rpow_at Q e o t j c ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (∀ U, level m R U →
                viaPair d R (fun F => avoids (forbid d R F) U) ∧
                (∃ F, binary d R F ∧ avoids (forbid d R F) U) ∧
                (∃ F, binary d R F ∧ ¬ avoids (forbid d R F) U)) ∧
              (∀ h W, asks d R h W → checksAll d m R W →
                ¬ ro_less Q e o h d ∧
                (SameRow Q h d → ∃ Y, traces d R b Y W ∧ checksAll d m R Y)) ∧
              (∀ h k, rpow_at Q e o t h k → ∀ Y, fits d R k Y →
                checksAll d m R (across Y) → ro_less Q e o d h) ∧
              (∀ Y, fits d R b Y → checksAll d m R Y →
                reflects d R Y ∧ (∀ T, outputs d R Y T ↔ level b Q T) ∧
                ¬ checksAll d m R (across Y) ∧
                (¬ finds m R (avoids (forbid d R off)) ∧
                  ∃ G, binary d R G ∧ finds m R (avoids (forbid d R G)) ∧
                    equal (across Y off) (across Y G)) ∧
                (∀ F, binary d R F → ∃ G, binary d R G ∧ conflict d m R F G ∧
                  equal (cross (Y F)) (Y G) ∧ equal (across Y F) (across Y G)) ∧
                ∃ Z, protects d R c Y Z ∧ checksAll d m R (across Z)) ∧
              ∃ M W, built d R M ∧ fills t d R b M ∧ indexed b (outputs d R (across M)) ∧
                checksAll d m R (across M) ∧ produces d m R (across M) ∧
                (∀ F, binary d R F → equal (W F) (across M F)) ∧
                returnsViaPair d R d W ∧ asks d R d W ∧ checksAll d m R W)) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
         L W ∨ derives d R V W
       let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
       let runs := fun d R k h L W =>
         ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a S T, SameRow Q i o → SameRow Q a o → P i a S (fun _ => T)) →
           (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
           (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → reads d R M B → P i a S Y → P i a S Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j b S V) → P k h L W
       let bounded := fun d R k h L W =>
         ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a S T, rc_count Q e o i → rc_count Q e o a → P i a S (fun _ => T)) →
           (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
           (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → reads d R M B → P i a S Y → P i a S Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j b S V) → P k h L W
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let off := fun _ : X → X → Prop => ¬ Q e e
       let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let checksAll := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T → ∀ U, level m R U →
             (check T U ↔ avoids (forbid d R F) U)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let answers := fun d R W B =>
         reads d R W B ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let accepts := fun d m R F => finds m R (avoids (forbid d R F))
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let walk := fun t n d R M Y H =>
         ∀ P : X → X → (X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
             P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
           (∀ i j k l A S T B C V W J L,
             rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
             SameViews Q A → root A S → root A T → ¬ equal S T →
             P i k S B V J → P i k T C W L →
             P j l A (fun F => ReadThrough Q (B F) (C F))
               (fun F => choose (query Q e e (B F)) (W F) (V F))
               (fun F U => level k S U ∨
                 (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
           P n d R M Y H
       let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
         (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
           (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
       let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
           (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
       let joins := fun d R k L W =>
         ∀ P : X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V, SameRow Q i o → S V → P i S V) →
           (∀ i j (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i (put d R S V) U → P j S U) →
           P k L W
       let possible := fun d R k h W =>
         ∀ S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), (∀ U, initial d R U → S U) → runs d R k h S W
       let forkAt := fun d R (B : ((X → X → Prop) → Prop) → Prop)
           (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
       let bundle := fun (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) k H =>
         ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
           (∀ i j (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) Y,
             rc_count Q e o i → IntrinsicSum Q i e j → L Y → P i D →
             P j (fun F G => D F G ∧ equal (Y F) (Y G))) → P k H
       let asks := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, SameRow Q j o → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let held := fun d R k (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F →
           ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧
             (∀ G, binary d R G → (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)) ∧
             ∃ i, rc_count Q e o i ∧ ¬ ro_less Q e o k i ∧ indexed i H
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W, cells d R W ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let returnsViaPair := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let routed := fun d R k h L W =>
         ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a S T, SameRow Q i o → SameRow Q a o → P i a S (fun _ => T)) →
           (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
           (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → answers d R M B → P i a S Y → P i a S Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j b S V) → P k h L W
       (∀ d R k h L W, bounded d R k h L W → rc_count Q e o k ∧ asks d R h W ∧
          ∀ K, L K → ∀ F, binary d R F → ∃ H, bundle L k H ∧
            ∀ G, binary d R G → H F G → equal (W F) (W G)) ∧
       (∀ d R k h L W, runs d R k h L W →
          ∀ i a, SameRow Q k i → SameRow Q h a → runs d R i a L W) ∧
       (∀ d R k L W, joins d R k L W →
          ∀ (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) i h V,
            (∀ Y, L Y → S Y) → rc_count Q e o i →
            (∀ T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop),
              (∀ Y, S Y → T Y) → T W → runs d R i h T V) →
            ∃ j, IntrinsicSum Q i k j ∧ runs d R j h S V) ∧
       (∀ name, tags name → ∀ d R A, level d R A →
          ∀ S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
            (∀ W, initial d R W → S W) → ∀ i j, SameRow Q i o → IntrinsicSum Q i e j →
              runs d R e j S (report name (fun _ => A))) ∧
       (∀ d R k M, joins d R k (initial d R) M →
          ∀ B, reads d R M B → ∀ i j a b s,
            rc_count Q e o i → IntrinsicSum Q i e j →
            rc_count Q e o a → IntrinsicSum Q a e b → IntrinsicSum Q j k s →
            ∀ Y Z V, possible d R i a Y → possible d R i a Z → forkAt d R B Y Z V →
              possible d R s b V) ∧
       (∀ t n d R M Y H, walk t n d R M Y H →
          ∀ m A, (∀ U, level d R U → level m A U) →
            ∃ k, rc_count Q e o k ∧ IntrinsicSum Q k e d ∧ joins m A k (initial m A) M) ∧
       (∀ d R A, level d R A → ∀ k h W, bounded d R k h (initial d R) W →
          rc_count Q e o k ∧ asks d R h W ∧ held d R k W) ∧
       (∀ t n d p m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            ∀ k h W, bounded d R k h (initial d R) W →
              (separates d R W → ¬ ro_less Q e o k d) ∧
              (produces d m R W → ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n ∧
                (separates d R W → ro_less Q e o n h)) ∧
              (checksAll d m R W → ¬ ro_less Q e o h d)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n d R M Y H, walk t n d R M Y H →
          ∀ m A, (∀ U, level d R U → level m A U) →
            reads m A M (fun F => query Q e e (M F)) ∧
            ∀ F, binary m A F → SameViews Q (M F) ∧
              (cross (paired (M F)) e e ↔ query Q e e (M F))) ∧
       (∀ name, tags name → ∀ d R B Y Z V, forkAt d R B Y Z V →
          (∀ F, binary d R F → level d R (Y F)) →
          (∀ F, binary d R F → level d R (Z F)) →
            forkAt d R B (report name Y) (report name Z) (report name V)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ name, tags name →
          ∀ n d R M Y H, walk t n d R M Y H →
            ∀ p, rc_count Q e o p → IntrinsicSum Q p e d →
              possible d R p n Y ∧
              ∀ j, IntrinsicSum Q n e j → possible d R d j (report name Y)) ∧
       (∀ d R k h L W, bounded d R k h L W →
          ∀ B, reads d R W B → (∃ F, binary d R F ∧ B F) → (∃ G, binary d R G ∧ ¬ B G) →
            ¬ ro_less Q e o k e ∧ ¬ ro_less Q e o h e) ∧
       (∀ d R p k, rc_count Q e o p → IntrinsicSum Q p e k →
          ∀ M, joins d R p (initial d R) M → ∀ B, reads d R M B →
            ∃ W, runs d R k e (initial d R) W ∧ answers d R W B) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            ∀ U, level m R U →
              (∃ W, runs d R e e (initial d R) W ∧
                answers d R W (fun F => avoids (forbid d R F) U)) ∧
              ∀ k h W, bounded d R k h (initial d R) W →
                reads d R W (fun F => avoids (forbid d R F) U) →
                ¬ ro_less Q e o k e ∧ ¬ ro_less Q e o h e) ∧
       (∀ t n d p m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ M Y H, walk t n d R M Y H →
            (∃ W, runs d R d e (initial d R) W ∧ answers d R W (accepts d m R)) ∧
            ∀ k h W, bounded d R k h (initial d R) W → reads d R W (accepts d m R) →
              ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h e) ∧
       (∀ d R k h L W, runs d R k h L W →
          ¬ ro_less Q e o k h ∧
          (SameRow Q k h → (∀ V, L V → initial d R V) → returnsViaPair d R h W)) ∧
       (∀ d R A, level d R A → ∀ h W,
          (runs d R h h (initial d R) W ↔ returnsViaPair d R h W)) ∧
       (∀ t n d p m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            (∃ W, runs d R d d (initial d R) W ∧ checksAll d m R W ∧ produces d m R W) ∧
            ∀ k h W, bounded d R k h (initial d R) W → checksAll d m R W →
              ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
       (∃ t name, IntrinsicSum Q e e t ∧ tags name ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d p m j,
            rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (∀ U, level m R U →
                (∃ W, runs d R e e (initial d R) W ∧
                  answers d R W (fun F => avoids (forbid d R F) U)) ∧
                ∀ k h W, bounded d R k h (initial d R) W →
                  reads d R W (fun F => avoids (forbid d R F) U) →
                  ¬ ro_less Q e o k e ∧ ¬ ro_less Q e o h e) ∧
              (∀ k h W, bounded d R k h (initial d R) W →
                (separates d R W → ¬ ro_less Q e o k d) ∧
                (produces d m R W → ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n ∧
                  (separates d R W → ro_less Q e o n h)) ∧
                (checksAll d m R W → ¬ ro_less Q e o h d)) ∧
              ((∃ W, runs d R d e (initial d R) W ∧ answers d R W (accepts d m R)) ∧
              ∀ k h W, bounded d R k h (initial d R) W → reads d R W (accepts d m R) →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h e) ∧
              ((∃ W, runs d R d d (initial d R) W ∧ checksAll d m R W ∧ produces d m R W) ∧
              ∀ k h W, bounded d R k h (initial d R) W → checksAll d m R W →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
              ∃ M Y H, walk t n d R M Y H ∧
                runs d R p n (initial d R) Y ∧ produces d m R Y ∧ ¬ separates d R Y ∧
                runs d R d j (initial d R) (report name Y) ∧
                produces d m R (report name Y) ∧ detects d R (report name Y) ∧
                separates d R (report name Y) ∧
                ∀ F, binary d R F → level m R (report name Y F) ∧
                  equal (cross (paired (report name Y F))) (Y F) ∧
                  (avoids (forbid d R F) (report name Y F) ↔ accepts d m R F)) ∧
       (∀ d R k h W,
          (runs d R k h (initial d R) W ↔ routed d R k h (initial d R) W)) ∧
       (∀ d R k h L W, runs d R k h L W → bounded d R k h L W)) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let fixAt := fun (A : X → X → Prop) (p : Prop) (F : ((X → X → Prop) → Prop)) U =>
         (equal A U ∧ p) ∨ (¬ equal A U ∧ F U)
       let localOn := fun d R (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → C (g F)) ∧
         ∀ M, S M → initial d R (fun F => M (g F))
       let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
       let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, C F → B F ∨ ¬ B F) ∧
         ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
       let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
       let adaptive := fun k h C L W =>
         ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
           (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
           (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → probe D M B →
             P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
             routes D B Y Z V → P j b D S V) → P k h C L W
       let direct := fun d R k W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
           (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
             level d R A → P i Y → P i Z →
             (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
             P j V) → P k W
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
         L W ∨ derives d R V W
       let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
       let bounded := fun d R k h L W =>
         ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a S T, rc_count Q e o i → rc_count Q e o a → P i a S (fun _ => T)) →
           (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
           (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → reads d R M B → P i a S Y → P i a S Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j b S V) → P k h L W
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W, cells d R W ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let returnsViaPair := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let restrictTo := fun (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A p F => g (fixAt A p F)
       let unchanged := fun d R (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A p =>
         ∀ F, binary d R F → (F A ↔ p) →
           ∀ M, S M → equal (M (g F)) (M (restrictTo g A p F))
       let reduces := fun d R k C S (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ g, localOn d R C S g → direct d R k (fun F => W (g F))
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let asks := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, SameRow Q j o → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → level b Q (W F)
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
       let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, binary d R F → C F ∨ ¬ C F) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
       let resolves := fun d R => ∀ C, clear d R C →
         (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
       let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
       let stored := fun d R b H V => binary d R H ∧ fits d R b V ∧ tracks d R H V
       let records := fun d R b => ∀ H, binary d R H → ∃ V, stored d R b H V
       let covers := fun d R b (C : (((X → X → Prop) → Prop) → Prop)) (S T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
         ∀ M, S M → ∃ H V, stored d R b H V ∧ T V ∧
           ∀ F G, C F → C G → equal (V F) (V G) → equal (M F) (M G)
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let protects := fun d R b (W Z : ((X → X → Prop) → Prop) → X → X → Prop) =>
         fits d R b Z ∧ (∀ F, binary d R F → root (W F) (Z F) ∧ equal (cross (across Z F)) (W F)) ∧
           ∀ F G, binary d R F → binary d R G →
             (equal (across Z F) (across Z G) ↔ equal (W F) (W G))
       let recorded := fun d R b V => ∃ H, stored d R b H V
       let transmitted := fun (lift : ((X → X → Prop) → X → X → Prop)) (V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         across (fun F => lift (V F))
       let clean := fun d R b c (lift : ((X → X → Prop) → X → X → Prop)) (V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         recorded d R b V ∧ protects d R c V (fun F => lift (V F))
       let transit := fun d R b c lift k h L W =>
         ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a S T, rc_count Q e o i → rc_count Q e o a → P i a S (fun _ => T)) →
           (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → clean d R b c lift Y → clean d R b c lift Z → clean d R b c lift V →
             combines d R (transmitted lift Y) (transmitted lift Z) V →
             P i a (put d R S V) U → P j a S U) →
           (∀ i j a x (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e x →
             S M → clean d R b c lift M → reads d R (transmitted lift M) B →
             P i a S Y → P i a S Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j x S V) → P k h L W
       let ready := fun d R b c (lift : ((X → X → Prop) → X → X → Prop)) => ∀ V, fits d R b V →
         protects d R c V (fun F => lift (V F))
       let extendsOn := fun d R b c lift k h (C : (((X → X → Prop) → Prop) → Prop)) T (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∃ V, transit d R b c lift k h T V ∧ ∀ F, C F → equal (W F) (V F)) ∧
         ((∀ F, binary d R F → C F) → transit d R b c lift k h T W)
       let region := fun d R b (C : (((X → X → Prop) → Prop) → Prop)) S T =>
         (∀ F, C F → binary d R F) ∧ clear d R C ∧ covers d R b C S T
       let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
         (∀ A, SameViews Q A → root A (lift A)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let off := fun _ : X → X → Prop => ¬ Q e e
       let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let checksAll := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T → ∀ U, level m R U →
             (check T U ↔ avoids (forbid d R F) U)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let answers := fun d R W B =>
         reads d R W B ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let accepts := fun d m R F => finds m R (avoids (forbid d R F))
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let walk := fun t n d R M Y H =>
         ∀ P : X → X → (X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
             P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
           (∀ i j k l A S T B C V W J L,
             rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
             SameViews Q A → root A S → root A T → ¬ equal S T →
             P i k S B V J → P i k T C W L →
             P j l A (fun F => ReadThrough Q (B F) (C F))
               (fun F => choose (query Q e e (B F)) (W F) (V F))
               (fun F U => level k S U ∨
                 (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
           P n d R M Y H
       let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
         (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
           (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
       let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
           (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
       let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∀ F, C F → named (W F)) ∧
         ∀ F, C F → ∀ i j, ∃ M, S M ∧
           ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
       let flexible := fun k h C L W =>
         ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
           (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
           (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
           (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → probe D M B →
             P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
             routes D B Y Z V → P j b D S V) → P k h C L W
       (∀ d R i j, rc_count Q e o i → IntrinsicSum Q i e j →
          ∀ A, level d R A → ∀ W : (((X → X → Prop) → Prop) → X → X → Prop),
            (∀ p : Prop, p ∨ ¬ p → ∃ V, direct d R i V ∧
              ∀ F, binary d R F → (F A ↔ p) → equal (W F) (V F)) →
            direct d R j W) ∧
       (∀ k h C L W, adaptive k h C L W → ∀ F G, C F → C G →
          (∀ M, L M → equal (M F) (M G)) → equal (W F) (W G)) ∧
       (∀ d R k h L W, bounded d R k h L W → adaptive k h (binary d R) L W) ∧
       (∀ d R A, level d R A → ∀ p : Prop, p ∨ ¬ p →
          (∀ F, binary d R F → binary d R (fixAt A p F)) ∧
          (∀ F, fixAt A p F A ↔ p) ∧
          (∀ (F G : (X → X → Prop) → Prop) U, (F U ↔ G U) → (fixAt A p F U ↔ fixAt A p G U)) ∧
          ∀ F, binary d R F → (F A ↔ p) → sameOn d R F (fixAt A p F)) ∧
       (∀ d R k W, direct d R k W → returnsViaPair d R k W) ∧
       (∀ d R k h C L W, adaptive k h C L W →
          (∀ F, binary d R F → C F ∨ ¬ C F) →
          ∃ V, asks d R h V ∧ ∀ F, binary d R F → C F → equal (V F) (W F)) ∧
       (∀ d R C S g, localOn d R C S g → ∀ A, level d R A → ∀ p : Prop, p ∨ ¬ p →
          localOn d R C S (restrictTo g A p) ∧ unchanged d R S g A p ∧
            ∀ M : (((X → X → Prop) → Prop) → X → X → Prop), fixedAt d R (fun F => M (g F)) A →
              ∀ F G, binary d R F → binary d R G →
                equal (M (restrictTo g A p F)) (M (restrictTo g A p G))) ∧
       (∀ d R C S g, localOn d R C S g → ∀ Y Z V, S Y → S Z → mix C Y Z V →
          ∃ A, level d R A ∧ ∀ p : Prop, p ∨ ¬ p →
            localOn d R C (enlarge C S V) (restrictTo g A p) ∧ unchanged d R S g A p) ∧
       (∀ d R C S g, localOn d R C S g → ∀ M B, S M → probe C M B →
          ∃ A, level d R A ∧ ∀ p : Prop, p ∨ ¬ p →
            unchanged d R S g A p ∧
              (localOn d R (fun F => C F ∧ B F) S (restrictTo g A p) ∨
               localOn d R (fun F => C F ∧ ¬ B F) S (restrictTo g A p))) ∧
       (∀ d R k h C L W, adaptive k h C L W → reduces d R k C L W) ∧
       (∀ d R A, level d R A → ∀ k W,
          ((∃ h, adaptive k h (binary d R) (initial d R) W) ↔ direct d R k W) ∧
          (direct d R k W ↔ returnsViaPair d R k W) ∧
          (returnsViaPair d R k W ↔ ∃ h, bounded d R k h (initial d R) W)) ∧
       (∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∃ Y, archive d R b Y) ∧
       (∀ t d b, IntrinsicSum Q e e t → rpow_at Q e o t d b →
          ∀ R Y, archive d R b Y → resolves d R) ∧
       (∀ d R b Y, archive d R b Y → records d R b) ∧
       (∀ d R b, records d R b → covers d R b (binary d R) (initial d R) (initial d R)) ∧
       (∀ d R b, records d R b →
          ∀ (C : ((X → X → Prop) → Prop) → Prop) S T,
            (∀ F, C F → binary d R F) → covers d R b C S T →
            ∀ Y Z V, S Y → S Z → mix C Y Z V →
              ∃ U W A, T U ∧ T W ∧ recorded d R b U ∧ recorded d R b W ∧ recorded d R b A ∧
                combines d R U W A ∧
                covers d R b C (enlarge C S V) (put d R T A)) ∧
       (∀ d R b, resolves d R → ∀ (C : ((X → X → Prop) → Prop) → Prop) S T,
          (∀ F, C F → binary d R F) → clear d R C → covers d R b C S T →
          ∀ M B, S M → probe C M B → ∃ V E, T V ∧ recorded d R b V ∧
            reads d R V E ∧ ∀ F, C F → (B F ↔ E F)) ∧
       (∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R, ready d R b c lift) ∧
       (∀ d R b c lift k h L W, transit d R b c lift k h L W → bounded d R k h L W) ∧
       (∀ d R b C S T, region d R b C S T → ∀ M (B : (((X → X → Prop) → Prop) → Prop)) E, recorded d R b M → reads d R M E →
          (∀ F, C F → (B F ↔ E F)) →
          region d R b (fun F => C F ∧ B F) S T ∧ region d R b (fun F => C F ∧ ¬ B F) S T) ∧
       (∀ d R b c lift i j a x (C : (((X → X → Prop) → Prop) → Prop)) (T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M (B : (((X → X → Prop) → Prop) → Prop)) E Y Z W,
          rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o a → IntrinsicSum Q a e x →
          (∀ F, C F → binary d R F) → T M → clean d R b c lift M →
          reads d R (transmitted lift M) E → (∀ F, C F → (B F ↔ E F)) →
          extendsOn d R b c lift i a (fun F => C F ∧ B F) T Y →
          extendsOn d R b c lift i a (fun F => C F ∧ ¬ B F) T Z → routes C B Y Z W →
          extendsOn d R b c lift j x C T W) ∧
       (∀ d R b c lift, ready d R b c lift → records d R b → resolves d R →
          ∀ k h C S W, adaptive k h C S W → ∀ T, region d R b C S T →
            extendsOn d R b c lift k h C T W) ∧
       (∀ lift, orients lift → ∀ t n d b c, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rpow_at Q e o t d b → IntrinsicSum Q b b c → ∀ R, SameViews Q R →
          ∀ k h W, (adaptive k h (binary d R) (initial d R) W ↔
            transit d R b c lift k h (initial d R) W) ∧
            (transit d R b c lift k h (initial d R) W ↔ bounded d R k h (initial d R) W)) ∧
       (∃ lift t name, orients lift ∧ IntrinsicSum Q e e t ∧ tags name ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d p m j b c,
            rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧ level d Q Q ∧
            rpow_at Q e o t d b ∧ IntrinsicSum Q b b c ∧
            ∀ R, SameViews Q R →
              (∀ k h W, (adaptive k h (binary d R) (initial d R) W ↔
                transit d R b c lift k h (initial d R) W) ∧
                (transit d R b c lift k h (initial d R) W ↔ bounded d R k h (initial d R) W)) ∧
              (∀ k W, ((∃ h, adaptive k h (binary d R) (initial d R) W) ↔ direct d R k W) ∧
                (direct d R k W ↔ returnsViaPair d R k W)) ∧
              (∀ U, level m R U →
                (∃ W, transit d R b c lift e e (initial d R) W ∧
                  answers d R W (fun F => avoids (forbid d R F) U)) ∧
                ∀ k h W, adaptive k h (binary d R) (initial d R) W →
                  reads d R W (fun F => avoids (forbid d R F) U) →
                  ¬ ro_less Q e o k e ∧ ¬ ro_less Q e o h e) ∧
              (∀ k h W, adaptive k h (binary d R) (initial d R) W →
                (separates d R W → ¬ ro_less Q e o k d) ∧
                (produces d m R W → ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n ∧
                  (separates d R W → ro_less Q e o n h)) ∧
                (checksAll d m R W → ¬ ro_less Q e o h d)) ∧
              ((∃ W, transit d R b c lift d e (initial d R) W ∧ answers d R W (accepts d m R)) ∧
              ∀ k h W, adaptive k h (binary d R) (initial d R) W → reads d R W (accepts d m R) →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h e) ∧
              ((∃ W, transit d R b c lift d d (initial d R) W ∧ checksAll d m R W ∧ produces d m R W) ∧
              ∀ k h W, adaptive k h (binary d R) (initial d R) W → checksAll d m R W →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
              ∃ M Y H, walk t n d R M Y H ∧
                transit d R b c lift p n (initial d R) Y ∧ produces d m R Y ∧ ¬ separates d R Y ∧
                transit d R b c lift d j (initial d R) (report name Y) ∧
                produces d m R (report name Y) ∧ detects d R (report name Y) ∧
                separates d R (report name Y) ∧
                ∀ F, binary d R F → level m R (report name Y F) ∧
                  equal (cross (paired (report name Y F))) (Y F) ∧
                  (avoids (forbid d R F) (report name Y F) ↔ accepts d m R F)) ∧
       (∀ k h C L W, flexible k h C L W → ∀ F G, C F → C G →
          (∀ M, L M → equal (M F) (M G)) → equal (W F) (W G)) ∧
       (∀ d R W, offers d R W ↔ initial d R W) ∧
       (∀ d R C S g, localOn d R C S g → ∀ V, fresh C S V →
          localOn d R C (enlarge C S V) g) ∧
       (∀ d R k h C L W, flexible k h C L W →
          (∀ F, binary d R F → C F ∨ ¬ C F) →
          ∃ V, asks d R h V ∧ ∀ F, binary d R F → C F → equal (V F) (W F)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → ∀ R, SameViews Q R →
            ∀ h (W : ((X → X → Prop) → Prop) → X → X → Prop),
              (∃ V, asks d R h V ∧ ∀ F, binary d R F → equal (V F) (W F)) →
              (produces d m R W → ¬ ro_less Q e o h n ∧
                (separates d R W → ro_less Q e o n h)) ∧
              (checksAll d m R W → ¬ ro_less Q e o h d)) ∧
       (∀ d R k h C L W, flexible k h C L W → reduces d R k C L W) ∧
       (∀ k h C S W, adaptive k h C S W → ∀ T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), (∀ M, S M → T M) → flexible k h C T W) ∧
       (∀ d R A, level d R A → ∀ k W,
          ((∃ h, flexible k h (binary d R) (offers d R) W) ↔ direct d R k W) ∧
          (direct d R k W ↔ returnsViaPair d R k W) ∧
          ((∃ h, flexible k h (binary d R) (offers d R) W) ↔
            ∃ h, bounded d R k h (initial d R) W)) ∧
       (∀ k h C S W, flexible k h C S W → ro_less Q e o h e → ∀ T, adaptive o h C T W) ∧
       (∃ lift t name, orients lift ∧ IntrinsicSum Q e e t ∧ tags name ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d p m j b c,
            rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧ level d Q Q ∧
            rpow_at Q e o t d b ∧ IntrinsicSum Q b b c ∧
            ∀ R, SameViews Q R →
              (∀ k h W, transit d R b c lift k h (initial d R) W →
                flexible k h (binary d R) (offers d R) W) ∧
              (∀ k W, ((∃ h, flexible k h (binary d R) (offers d R) W) ↔ direct d R k W) ∧
                (direct d R k W ↔ returnsViaPair d R k W)) ∧
              (∀ U, level m R U →
                (∃ W, transit d R b c lift e e (initial d R) W ∧
                  answers d R W (fun F => avoids (forbid d R F) U)) ∧
                ∀ k h W, flexible k h (binary d R) (offers d R) W →
                  reads d R W (fun F => avoids (forbid d R F) U) →
                  ¬ ro_less Q e o k e ∧ ¬ ro_less Q e o h e) ∧
              (∀ k h W, flexible k h (binary d R) (offers d R) W →
                (separates d R W → ¬ ro_less Q e o k d) ∧
                (produces d m R W → ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n ∧
                  (separates d R W → ro_less Q e o n h)) ∧
                (checksAll d m R W → ¬ ro_less Q e o h d)) ∧
              ((∃ W, transit d R b c lift d e (initial d R) W ∧ answers d R W (accepts d m R)) ∧
              ∀ k h W, flexible k h (binary d R) (offers d R) W → reads d R W (accepts d m R) →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h e) ∧
              ((∃ W, transit d R b c lift d d (initial d R) W ∧ checksAll d m R W ∧ produces d m R W) ∧
              ∀ k h W, flexible k h (binary d R) (offers d R) W → checksAll d m R W →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
              ∃ M Y H, walk t n d R M Y H ∧
                transit d R b c lift p n (initial d R) Y ∧ produces d m R Y ∧ ¬ separates d R Y ∧
                transit d R b c lift d j (initial d R) (report name Y) ∧
                produces d m R (report name Y) ∧ detects d R (report name Y) ∧
                separates d R (report name Y) ∧
                ∀ F, binary d R F → level m R (report name Y F) ∧
                  equal (cross (paired (report name Y F))) (Y F) ∧
                  (avoids (forbid d R F) (report name Y F) ↔ accepts d m R F))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → level b Q (W F)
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
         L W ∨ derives d R V W
       let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
       let runs := fun d R k h L W =>
         ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a S T, SameRow Q i o → SameRow Q a o → P i a S (fun _ => T)) →
           (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
           (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → reads d R M B → P i a S Y → P i a S Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j b S V) → P k h L W
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
         (∀ A, SameViews Q A → root A (lift A)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → equal (Y F) (W F)
       let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
       let recordsAt := fun d R b W => ∃ Y, fits d R b Y ∧ derives d R Y W
       let crossesAt := fun d R b W => ∃ Z, fits d R b Z ∧ derives d R (across Z) W
       let expresses := fun d R b W => ∃ Y, fits d R b Y ∧ visible d R Y ∧ derives d R Y W
       let selectsAt := fun (S : ((X → X → Prop) → Prop)) (B : (X → X → Prop) → (X → X → Prop) → Prop)
           (get : ((X → X → Prop) → X → X → Prop)) =>
         (∀ A, S A → ∃ T, B A T ∧ equal (get A) T) ∧
         ∀ A U, S A → S U → equal A U → equal (get A) (get U)
       let lastBit := fun (lift : ((X → X → Prop) → X → X → Prop)) (U : X → X → Prop) =>
         equal U (lift (ReadThrough Q U U))
       let joins := fun d R k L W =>
         ∀ P : X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V, SameRow Q i o → S V → P i S V) →
           (∀ i j (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → combines d R Y Z V → P i (put d R S V) U → P j S U) →
           P k L W
       let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
       let covered := fun d R h W =>
         ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧ supports d R H W ∧
           ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H
       let formed := fun d R p b W => ∃ Y, joins d R p (initial d R) Y ∧ fits d R b Y ∧ derives d R Y W
       let passed := fun d R p c W => ∃ Z, joins d R p (initial d R) Z ∧ fits d R c Z ∧
         derives d R (across Z) W
       let executed := fun d R p h W => ∃ k V, IntrinsicSum Q h p k ∧
         runs d R k h (initial d R) V ∧ agrees d R V W
       let resolvesOn := fun d R (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → D F G → equal (W F) (W G)
       let readings := fun d R M h D =>
         ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
           (∀ i j C B, rc_count Q e o i → IntrinsicSum Q i e j → reads d R M B →
             P i C → P j (fun F G => C F G ∧ (B F ↔ B G))) → P h D
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
       let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
       let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, C F → B F ∨ ¬ B F) ∧
         ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
       let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
       let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∀ F, C F → named (W F)) ∧
         ∀ F, C F → ∀ i j, ∃ M, S M ∧
           ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
       let flexible := fun k h C L W =>
         ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
           (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
           (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
           (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → probe D M B →
             P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
             routes D B Y Z V → P j b D S V) → P k h C L W
       let attainable := fun d R h W => ∃ k V, flexible k h (binary d R) (offers d R) V ∧
         agrees d R V W
       let asks := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, SameRow Q j o → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let staged := fun d R p h W => ∃ M D, joins d R p (initial d R) M ∧
         readings d R M h D ∧ resolvesOn d R D W
       let readsOut := fun d R M h W =>
         ∃ V, agrees d R V W ∧ asks d R h V ∧
           ∀ S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), S M → runs d R h h S V
       let answered := fun d R h W => ∃ V, asks d R h V ∧ agrees d R V W
       let square := fun U => ReadThrough Q U U
       let digits := fun lift h D =>
         ∀ P : X → ((X → X → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
           (∀ i j C, rc_count Q e o i → IntrinsicSum Q i e j → P i C →
             P j (fun U V => C (square U) (square V) ∧ (lastBit lift U ↔ lastBit lift V))) → P h D
       let separatesOn := fun b (D : ((X → X → Prop) → (X → X → Prop) → Prop)) =>
         ∀ U V, level b Q U → level b Q V → (D U V ↔ equal U V)
       let congruent := fun d R (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, binary d R F → D F F) ∧
         ∀ F G, binary d R F → binary d R G → D F G →
           ∀ H, binary d R H → (D F H ↔ D G H)
       let fromList := fun d R h W => ∃ M D, readings d R M h D ∧ resolvesOn d R D W
       let secured := fun d R c W => ∃ Z, fits d R c Z ∧ visible d R Z ∧ derives d R (across Z) W
       let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
       let sends := fun d R (S : ((X → X → Prop) → Prop)) W =>
         ∃ Y : (((X → X → Prop) → Prop) → X → X → Prop), (∀ F, binary d R F → represented S (Y F)) ∧
           derives d R Y W
       let fitsSize := fun d R k W => ∃ S, indexed k S ∧ sends d R S W
       let carried := fun d R S (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → represented S (Y F)
       let inherited := fun d R (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
         ∀ W Y, P W → derives d R Y W → P Y
       let minimum := fun d R a (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
         (∃ W, fitsSize d R a W ∧ P W) ∧
           ∀ k W, rc_count Q e o k → fitsSize d R k W → P W → ¬ ro_less Q e o k a
       let possibleOn := fun d R S (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
         ∃ Y, carried d R S Y ∧ P Y
       let decodes := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) (get : ((X → X → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → ∀ T, equal (Y F) T → equal (W F) (get T)
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let off := fun _ : X → X → Prop => ¬ Q e e
       let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let checksAll := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T → ∀ U, level m R U →
             (check T U ↔ avoids (forbid d R F) U)
       let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level m R (get T) ∧
             (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let accepts := fun d m R F => finds m R (avoids (forbid d R F))
       (∀ d, rc_count Q e o d → ∀ S, indexed d S →
          (∀ A U, S A → S U → equal A U ∨ ¬ equal A U) →
          ∀ B : (X → X → Prop) → (X → X → Prop) → Prop,
            (∀ A, S A → ∃ T, B A T) →
            (∀ A U T, S A → S U → equal A U → B A T → B U T) →
            ∃ get, selectsAt S B get) ∧
       (∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ U, level c Q U → (lastBit lift U ∨ ¬ lastBit lift U) ∧
            (¬ lastBit lift U → equal U (cross (lift (ReadThrough Q U U)))) ∧
            ∀ V, level c Q V → equal U V → (lastBit lift U ↔ lastBit lift V)) ∧
       (∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∀ d R W, (∃ V, asks d R h V ∧ agrees d R V W) → recordsAt d R b W) ∧
       (∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R W, recordsAt d R b W ↔ crossesAt d R c W) ∧
       (∀ t d b, IntrinsicSum Q e e t → rpow_at Q e o t d b →
          ∀ R M, archive d R b M → ∀ a W,
            (visible d R W ∧ recordsAt d R a W ↔ expresses d R a W)) ∧
       (∀ d R M h D, readings d R M h D → congruent d R D) ∧
       (∀ d R M h D, readings d R M h D → ∀ W, resolvesOn d R D W → readsOut d R M h W) ∧
       (∀ lift, orients lift → ∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∃ D, digits lift h D ∧ separatesOn b D ∧
            ∀ d R M Y, fits d R b Y → derives d R M Y →
              readings d R M h (fun F G => D (Y F) (Y G))) ∧
       (∀ lift, orients lift → ∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∀ d R Y W, fits d R b Y → derives d R Y W →
            ∃ D, digits lift h D ∧ separatesOn b D ∧
              ∀ M, derives d R M Y →
                readings d R M h (fun F G => D (Y F) (Y G)) ∧ readsOut d R M h W) ∧
       (∀ t h b c, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          IntrinsicSum Q b b c → ∀ d R W,
            (answered d R h W ↔ recordsAt d R b W) ∧
            (recordsAt d R b W ↔ crossesAt d R c W) ∧
            (fromList d R h W ↔ answered d R h W)) ∧
       (∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R W, (expresses d R b W ↔ secured d R c W) ∧
            (expresses d R b W → ∃ Y Z, fits d R b Y ∧ visible d R Y ∧
              fits d R c Z ∧ visible d R Z ∧ derives d R (across Z) W ∧
              ∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧ equal (cross (across Z F)) (Y F))) ∧
       (∀ d R p h W, staged d R p h W →
          (joins d R p (initial d R) W ∧ answered d R h W) ∧
          (rc_count Q e o h → executed d R p h W)) ∧
       (∀ d R a b W, covered d R a W → expresses d R b W →
          ∃ Y, covered d R a Y ∧ fits d R b Y ∧ derives d R Y W) ∧
       (∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R p W, formed d R p b W ↔ passed d R p c W) ∧
       (∀ d R h W, attainable d R h W → visible d R W ∧ answered d R h W) ∧
       (∀ lift, orients lift → ∀ t d z, IntrinsicSum Q e e t → rpow_at Q e o t d z →
          ∀ R A, level d R A → ∀ M, archive d R z M →
            ∀ h b c, rpow_at Q e o t h b → IntrinsicSum Q b b c →
              ∀ p, rc_count Q e o p → ∀ W,
                (staged d R p h W ↔ joins d R p (initial d R) W ∧ answered d R h W) ∧
                (staged d R p h W ↔ formed d R p b W) ∧
                (formed d R p b W ↔ passed d R p c W)) ∧
       (∀ d R p h W, executed d R p h W → attainable d R h W) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → ∀ R, SameViews Q R →
            ∀ W, visible d R W ↔ joins d R p (initial d R) W) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ h b c, rpow_at Q e o t h b → IntrinsicSum Q b b c →
            ∀ W, (attainable d R h W ↔ visible d R W ∧ answered d R h W) ∧
              (attainable d R h W ↔ expresses d R b W) ∧
              (expresses d R b W ↔ secured d R c W) ∧
              (attainable d R h W ↔ staged d R p h W) ∧
              (staged d R p h W ↔ executed d R p h W) ∧
              (∀ i, rc_count Q e o i →
                (staged d R i h W ↔ joins d R i (initial d R) W ∧ answered d R h W) ∧
                (staged d R i h W ↔ formed d R i b W) ∧
                (formed d R i b W ↔ passed d R i c W))) ∧
       (∀ k S, indexed k S → indexed k (represented S)) ∧
       (∀ k b, rc_count Q e o k → rc_count Q e o b → ¬ ro_less Q e o b k →
          ∀ S T, indexed k S → indexed b T →
            ∃ get : (X → X → Prop) → X → X → Prop,
              (∀ A, represented S A → represented T (get A)) ∧
              ∀ A B, represented S A → represented S B →
                (equal (get A) (get B) ↔ equal A B)) ∧
       (∀ t n d m j b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → IntrinsicSum Q d e j → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∀ k W, rc_count Q e o k → fitsSize d R k W →
            (produces d m R W → ¬ ro_less Q e o k d ∧
              (separates d R W → ¬ ro_less Q e o k j)) ∧
            (checksAll d m R W → ¬ ro_less Q e o k b)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R (B : ((X → X → Prop) → Prop) → Prop),
          (∀ F, binary d R F → B F ∨ ¬ B F) →
          (∃ F, binary d R F ∧ B F) → (∃ F, binary d R F ∧ ¬ B F) →
          (∃ W, fitsSize d R t W ∧ reads d R W B) ∧
          ∀ k W, rc_count Q e o k → fitsSize d R k W → reads d R W B → ¬ ro_less Q e o k t) ∧
       (∀ d R Y W, derives d R Y W ↔ ∃ get, decodes d R Y W get) ∧
       (∀ d R a b, rc_count Q e o a → rc_count Q e o b → ¬ ro_less Q e o b a →
          ∀ W, fitsSize d R a W → ∀ S, indexed b S → sends d R S W) ∧
       (∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b → ∀ d R W,
          (recordsAt d R b W ↔ fitsSize d R b W) ∧
          (fitsSize d R b W ↔ ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ fitsSize d R k W)) ∧
       (∀ d R a, rc_count Q e o a → ∀ P, inherited d R P → minimum d R a P →
          ∀ k S, rc_count Q e o k → indexed k S →
            (possibleOn d R S P ↔ ¬ ro_less Q e o k a)) ∧
       (∀ d m R,
          (∀ B, inherited d R (fun W => reads d R W B)) ∧
          inherited d R (produces d m R) ∧
          inherited d R (fun W => produces d m R W ∧ separates d R W) ∧
          inherited d R (checksAll d m R)) ∧
       (∀ t n d m j b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → IntrinsicSum Q d e j → rpow_at Q e o t d b →
          ∀ R, SameViews Q R →
            (∃ W, fitsSize d R d W ∧ produces d m R W) ∧
            (∃ W, fitsSize d R j W ∧ produces d m R W ∧ separates d R W) ∧
            (∃ W, fitsSize d R b W ∧ checksAll d m R W)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R →
            minimum d R t (fun W => reads d R W (accepts d m R)) ∧
            ∀ U, level m R U →
              minimum d R t (fun W => reads d R W (fun F => avoids (forbid d R F) U))) ∧
       (∀ t n d m j b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → IntrinsicSum Q d e j → rpow_at Q e o t d b →
          ∀ R, SameViews Q R →
            ∀ k S, rc_count Q e o k → indexed k S →
              (possibleOn d R S (fun W => reads d R W (accepts d m R)) ↔ ¬ ro_less Q e o k t) ∧
              (∀ U, level m R U →
                (possibleOn d R S (fun W => reads d R W (fun F => avoids (forbid d R F) U)) ↔
                  ¬ ro_less Q e o k t)) ∧
              (possibleOn d R S (produces d m R) ↔ ¬ ro_less Q e o k d) ∧
              (possibleOn d R S (fun W => produces d m R W ∧ separates d R W) ↔
                ¬ ro_less Q e o k j) ∧
              (possibleOn d R S (checksAll d m R) ↔ ¬ ro_less Q e o k b)) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ h b c, rpow_at Q e o t h b → IntrinsicSum Q b b c →
            ∀ W, ∀ k S, rc_count Q e o k → indexed k S → ¬ ro_less Q e o k b →
              (attainable d R h W ↔
                ∃ Y Z V get, fits d R b Y ∧ visible d R Y ∧ fits d R c Z ∧ visible d R Z ∧
                  carried d R S V ∧ executed d R p h V ∧ decodes d R V W get ∧
                  (∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧
                    equal (cross (across Z F)) (Y F)) ∧
                  ∀ F G, binary d R F → binary d R G →
                    (equal (V F) (V G) ↔ equal (cross (across Z F)) (cross (across Z G))))) ∧
       (∀ t, IntrinsicSum Q e e t →
          ∀ h, rc_count Q e o h → ∃ b n d m,
            rpow_at Q e o t h b ∧ IntrinsicSum Q h e n ∧ rpow_at Q e o t n d ∧
            IntrinsicSum Q d d m ∧ ro_less Q e o b d ∧
            ∀ R, SameViews Q R →
              (∃ U, level m R U) ∧
              possibleOn d R (level t Q) (fun W => reads d R W (accepts d m R)) ∧
              (∀ U, level m R U →
                possibleOn d R (level t Q) (fun W => reads d R W (fun F => avoids (forbid d R F) U))) ∧
              ¬ possibleOn d R (level b Q) (produces d m R) ∧
              (¬ ∃ W, answered d R h W ∧ produces d m R W) ∧
              ∃ W, attainable d R n W ∧ produces d m R W) ∧
       (∃ lift t, orients lift ∧ IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          (∀ h, rc_count Q e o h → ∃ b n d m,
            rpow_at Q e o t h b ∧ IntrinsicSum Q h e n ∧ rpow_at Q e o t n d ∧
            IntrinsicSum Q d d m ∧ ro_less Q e o b d ∧
            ∀ R, SameViews Q R →
              (∃ U, level m R U) ∧
              possibleOn d R (level t Q) (fun W => reads d R W (accepts d m R)) ∧
              (∀ U, level m R U →
                possibleOn d R (level t Q) (fun W => reads d R W (fun F => avoids (forbid d R F) U))) ∧
              ¬ possibleOn d R (level b Q) (produces d m R) ∧
              (¬ ∃ W, answered d R h W ∧ produces d m R W) ∧
              ∃ W, attainable d R n W ∧ produces d m R W) ∧
          (∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
            level b Q Q ∧ indexed b (level b Q) ∧
            (∃ D, digits lift h D ∧ separatesOn b D ∧
                ∀ d R M Y, fits d R b Y → derives d R M Y →
                  readings d R M h (fun F G => D (Y F) (Y G))) ∧
            ∀ d R W, (answered d R h W ↔ fitsSize d R b W) ∧
              (answered d R h W ↔ crossesAt d R c W) ∧
              (fromList d R h W ↔ answered d R h W)) ∧
          ∀ n, rc_count Q e o n → ∃ d p m j z, rpow_at Q e o t n d ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
            IntrinsicSum Q d e j ∧ rpow_at Q e o t d z ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (∃ U, level m R U) ∧
              (∀ k S, rc_count Q e o k → indexed k S →
                  (possibleOn d R S (fun W => reads d R W (accepts d m R)) ↔ ¬ ro_less Q e o k t) ∧
                  (∀ U, level m R U →
                    (possibleOn d R S (fun W => reads d R W (fun F => avoids (forbid d R F) U)) ↔
                      ¬ ro_less Q e o k t)) ∧
                  (possibleOn d R S (produces d m R) ↔ ¬ ro_less Q e o k d) ∧
                  (possibleOn d R S (fun W => produces d m R W ∧ separates d R W) ↔
                    ¬ ro_less Q e o k j) ∧
                  (possibleOn d R S (checksAll d m R) ↔ ¬ ro_less Q e o k z)) ∧
              ∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
                (∀ W, (attainable d R h W ↔ visible d R W ∧ answered d R h W) ∧
                    (attainable d R h W ↔ expresses d R b W) ∧
                    (expresses d R b W ↔ secured d R c W) ∧
                    (attainable d R h W ↔ staged d R p h W) ∧
                    (staged d R p h W ↔ executed d R p h W) ∧
                    (∀ i, rc_count Q e o i →
                      (staged d R i h W ↔ joins d R i (initial d R) W ∧ answered d R h W) ∧
                      (staged d R i h W ↔ formed d R i b W) ∧
                      (formed d R i b W ↔ passed d R i c W))) ∧
                ∀ W, ∀ k S, rc_count Q e o k → indexed k S → ¬ ro_less Q e o k b →
                  (attainable d R h W ↔
                    ∃ Y Z V get, fits d R b Y ∧ visible d R Y ∧ fits d R c Z ∧ visible d R Z ∧
                      carried d R S V ∧ executed d R p h V ∧ decodes d R V W get ∧
                      (∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧
                        equal (cross (across Z F)) (Y F)) ∧
                      ∀ F G, binary d R F → binary d R G →
                        (equal (V F) (V G) ↔ equal (cross (across Z F)) (cross (across Z G)))))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
       let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
       let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, C F → B F ∨ ¬ B F) ∧
         ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
       let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
       let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∀ F, C F → named (W F)) ∧
         ∀ F, C F → ∀ i j, ∃ M, S M ∧
           ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
       let flexible := fun k h C L W =>
         ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
           (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
           (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
           (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → probe D M B →
             P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
             routes D B Y Z V → P j b D S V) → P k h C L W
       let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
       let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → level b Q (W F)
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
         (∀ A, SameViews Q A → root A (lift A)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
         (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
         ∀ A, level m S A → H A ∨ ¬ H A
       let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
       let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
       let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
       let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
         ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
       let shared := fun d R m S V Y =>
         ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
       let solvesAt := fun d R m S k h V =>
         ∃ W, pathAt d R k h W ∧ serves d R m S V W
       let hasCommon := fun d R m S k h V =>
         ∃ Y, pathAt d R k h Y ∧ shared d R m S V Y
       let hasRecord := fun d R m S k h b V =>
         ∃ Y, pathAt d R k h Y ∧ fits d R b Y ∧ shared d R m S V Y
       let hasReturn := fun d R m S k h c V =>
         ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ shared d R m S V (across Z)
       let retains := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
       let completeAt := fun d R k h =>
         ∃ Y, pathAt d R k h Y ∧ retains d R Y
       let coherent := fun get : (X → X → Prop) → X → X → Prop =>
         ∀ A B, equal A B → equal (get A) (get B)
       let recoversHit := fun d R m S V (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∃ get, coherent get ∧ serves d R m S V (fun F => get (Y F))
       let verifies := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
           ∀ F, binary d R F → ∀ T, equal (Y F) T → binary m S (check T) ∧
             ∀ A B, level m S A → equal A B → (check T A ↔ V F B)
       let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
       let checksAt := fun d R m S k h V =>
         ∃ Y, pathAt d R k h Y ∧ verifies d R m S V Y
       let checksGiven := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ A, level m S A → ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => V F A)
       let testRecord := fun d R m S k h c V =>
         ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ verifies d R m S V (across Z)
       let respectsPair := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (cross (Y F)) (Y G) →
           sameOn m S (V F) (V G)
       let overlap := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (cross (Y F)) (Y G) →
           finds m S (V F) → finds m S (V G) → ∃ A, level m S A ∧ V F A ∧ V G A
       let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
       let carried := fun d R S (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → represented S (Y F)
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let exclusions := fun d R F => avoids (forbid d R F)
       let prices := fun n d p m R =>
         checksGiven d R m R e e (exclusions d R) ∧
         solvesAt d R m R p n (exclusions d R) ∧
         (∀ k h, solvesAt d R m R k h (exclusions d R) →
           ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n) ∧
         completeAt d R d d ∧
         ∀ k h, completeAt d R k h → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
       let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
       let withUnit := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal Q A ∨ equal (Y F) A
       let excluding := fun A U => ¬ equal A U
       let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → equal (Y F) (W F)
       let delivers := fun d R k h W => ∃ Y, pathAt d R k h Y ∧ agrees d R Y W
       let before := fun d R k h b W =>
         ∃ Y, pathAt d R k h Y ∧ fits d R b Y ∧ derives d R Y W
       let through := fun d R k h c W =>
         ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ derives d R (across Z) W
       let regular := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → binary m S (V F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
       let tested := fun d R (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) ∨ ¬ equal (Y F) (Y G)
       let preserves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → sameOn m S (V F) (V G)
       let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, binary d R F → C F ∨ ¬ C F) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
       let resolves := fun d R => ∀ C, clear d R C →
         (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
       let definiteHit := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ F, binary d R F → finds m S (V F) ∨ ¬ finds m S (V F)
       let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ R F, SameViews Q R → binary d R F →
           level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
           ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
       let decodes := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) (get : ((X → X → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → ∀ T, equal (Y F) T → equal (W F) (get T)
       let restrictTo := fun m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (F : ((X → X → Prop) → Prop)) A =>
         level m S A ∧ V F A
       let oppositeTest := fun d R (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           equal (cross (Y F)) (Y G) ∨ ¬ equal (cross (Y F)) (Y G)
       let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
         (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
           (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
       let records := fun (C : (((X → X → Prop) → Prop) → Prop)) b (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∀ F, C F → level b Q (Y F)) ∧
         ∀ F G, C F → C G → equal (Y F) (Y G) → equal (W F) (W G)
       let trail := fun k h C L W b =>
         ∃ Y, flexible k h C L Y ∧ records C b Y W
       (∀ k (T : (X → X → Prop) → Prop), indexed k T →
          ∀ A B, represented T A → represented T B → equal A B ∨ ¬ equal A B) ∧
       (∀ d R m S (V : ((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))
            (Y : ((X → X → Prop) → Prop) → X → X → Prop),
          (∃ A, level m S A) →
          (∀ F, binary d R F → SameViews Q (Y F)) →
          (∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → sameOn m S (V F) (V G)) →
          (∀ F, binary d R F → finds m S (V F) ∨ ¬ finds m S (V F)) →
          (∀ F, binary d R F →
            (∃ G, binary d R G ∧ equal (cross (Y F)) (Y G) ∧ finds m S (V G)) ∨
            ¬ (∃ G, binary d R G ∧ equal (cross (Y F)) (Y G) ∧ finds m S (V G))) →
          ((∀ F, binary d R F → ∃ A, level m S A ∧
              ∀ G, binary d R G → equal (across Y F) (across Y G) → finds m S (V G) → V G A) ↔
            ∀ F G, binary d R F → binary d R G → equal (cross (Y F)) (Y G) →
              finds m S (V F) → finds m S (V G) → ∃ A, level m S A ∧ V F A ∧ V G A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ro_less Q e o t d →
          ∀ R, SameViews Q R →
            (∃ A, level d R A) ∧
            (∀ A, level d R A → binary d R (excluding A) ∧ finds d R (excluding A)) ∧
            (∀ A B, level d R A → level d R B →
              (sameOn d R (excluding A) (excluding B) ↔ equal A B)) ∧
            (∀ A B, level d R A → level d R B →
              ∃ U, level d R U ∧ excluding A U ∧ excluding B U) ∧
            (∀ A U, level d R A → level d R U →
              ((∀ B, level d R B → ¬ equal A B → excluding B U) ↔ equal A U)) ∧
            ¬ (∃ U, level d R U ∧ ∀ A, level d R A → excluding A U)) ∧
       (∀ d R m S V, regular d R m S V → ∀ pick, rule m pick → SameViews Q S →
          (∃ A, level m S A) ∧ definiteHit d R m S V ∧ clear d R (fun F => finds m S (V F))) ∧
       (∀ d R, resolves d R → ∀ m S V, regular d R m S V →
          clear d R (fun F => finds m S (V F)) →
          ∀ Y, visible d R Y → tested d R Y →
          ∀ F, binary d R F → binary m S (common d R m S V Y F)) ∧
       (∀ d R Y W, derives d R Y W ↔ ∃ get, coherent get ∧ decodes d R Y W get) ∧
       (∀ d R m S V, regular d R m S V → ∀ Y,
          (recoversHit d R m S V Y ↔ ∃ W, derives d R Y W ∧ serves d R m S V W) ∧
          (recoversHit d R m S V Y → shared d R m S V Y)) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, regular d R m S V → ∀ Y, visible d R Y → tested d R Y →
            (recoversHit d R m S V Y ↔ shared d R m S V Y)) ∧
       (∀ k h C L Y, flexible k h C L Y → ∀ get, coherent get →
          flexible k h C L (fun F => get (Y F))) ∧
       (∀ d R m S V Y, visible d R Y →
          (verifies d R m S V Y ↔ legal d R m S V ∧ preserves d R m S V Y)) ∧
       (∀ d R m S V, (legal d R m S V ↔ regular d R m S (restrictTo m S V)) ∧
          (∀ F, finds m S (V F) ↔ finds m S (restrictTo m S V F)) ∧
          (∀ Y, preserves d R m S V Y ↔ preserves d R m S (restrictTo m S V) Y) ∧
          (∀ Y, shared d R m S V Y ↔ shared d R m S (restrictTo m S V) Y) ∧
          (∀ W, serves d R m S V W ↔ serves d R m S (restrictTo m S V) W) ∧
          (∀ Y, recoversHit d R m S V Y ↔ recoversHit d R m S (restrictTo m S V) Y)) ∧
       (∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R T Y, visible d R Y → (∀ F, binary d R F → level c T (Y F)) →
            (∀ F, binary d R F → SameViews Q (Y F)) ∧
            tested d R Y ∧ oppositeTest d R Y ∧ visible d R (across Y) ∧ tested d R (across Y)) ∧
       (∀ d R, resolves d R → ∀ m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))),
          clear d R (fun F => finds m S (V F)) →
          ∀ Y, visible d R Y → oppositeTest d R Y →
          ∀ F, binary d R F →
            (∃ G, binary d R G ∧ equal (cross (Y F)) (Y G) ∧ finds m S (V G)) ∨
            ¬ (∃ G, binary d R G ∧ equal (cross (Y F)) (Y G) ∧ finds m S (V G))) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ T V Y, visible d R Y → (∀ F, binary d R F → level c T (Y F)) →
          verifies d R m S V Y →
            (verifies d R m S V (across Y) ↔ respectsPair d R m S V Y) ∧
            (recoversHit d R m S V (across Y) ↔ overlap d R m S V Y)) ∧
       (∀ f : (X → X → Prop) → X → X → Prop,
          (∀ A B, SameViews Q A → SameViews Q B → equal A B → equal (f A) (f B)) →
          ∃ get, coherent get ∧ ∀ A, SameViews Q A → equal (get A) (f A)) ∧
       (∀ name, tags name → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ i j a h, rc_count Q e o i → IntrinsicSum Q i e j →
            rc_count Q e o a → IntrinsicSum Q a e h →
          ∀ C (L : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V, L M → probe C M B →
            trail i a (fun F => C F ∧ B F) L Y b →
            trail i a (fun F => C F ∧ ¬ B F) L Z b →
            routes C B Y Z V → trail j h C L V c) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ k h C L W, flexible k h C L W →
          ∀ b, rpow_at Q e o t h b → trail k h C L W b) ∧
       (∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R k h Y, pathAt d R k h Y → fits d R b Y →
            ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ pathAt d R k h (across Z) ∧
              (∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧
                equal (cross (across Z F)) (Y F)) ∧
              ∀ F G, binary d R F → binary d R G →
                (equal (across Z F) (across Z G) ↔ equal (Y F) (Y G))) ∧
       (∀ lift, orients lift → ∀ t h b c, IntrinsicSum Q e e t →
          rpow_at Q e o t h b → IntrinsicSum Q b b c →
          ∀ d R k W,
            (delivers d R k h W ↔ before d R k h b W) ∧
            (before d R k h b W ↔ through d R k h c W) ∧
            (delivers d R k h W ↔ ∃ Y, pathAt d R k h Y ∧ derives d R Y W)) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V Y, visible d R Y → verifies d R m S V Y →
            recoversHit d R m S V Y) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → ∀ Y, visible d R Y →
            (tested d R Y → (recoversHit d R m S V Y ↔ shared d R m S V Y)) ∧
            (∀ k T, indexed k T → carried d R T Y →
              (recoversHit d R m S V Y ↔ shared d R m S V Y))) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ k h V Y, pathAt d R k h Y → verifies d R m S V Y →
            ∃ get, coherent get ∧ pathAt d R k h (fun F => get (Y F)) ∧
              serves d R m S V (fun F => get (Y F))) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ lift, orients lift → ∀ t h b c, IntrinsicSum Q e e t →
            rpow_at Q e o t h b → IntrinsicSum Q b b c → ∀ k V, legal d R m S V →
            (solvesAt d R m S k h V ↔ hasCommon d R m S k h V) ∧
            (hasCommon d R m S k h V ↔ hasRecord d R m S k h b V) ∧
            (hasRecord d R m S k h b V ↔ hasReturn d R m S k h c V)) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ lift, orients lift → ∀ t h b c, IntrinsicSum Q e e t →
            rpow_at Q e o t h b → IntrinsicSum Q b b c → ∀ k V,
            (checksAt d R m S k h V ↔ testRecord d R m S k h c V) ∧
            (checksAt d R m S k h V → solvesAt d R m S k h V ∧ checksGiven d R m S k h V)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d p m, rpow_at Q e o t n d ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
            ∀ R, SameViews Q R → prices n d p m R) ∧
       (∀ d R, completeAt d R d d → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V,
            (legal d R m S V ↔ ∃ k h, checksAt d R m S k h V) ∧
            (legal d R m S V ↔ checksAt d R m S d d V) ∧
            (legal d R m S V → solvesAt d R m S d d V)) ∧
       (∀ n d p m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → prices n d p m R →
            legal d R m R (exclusions d R) ∧
            checksAt d R m R d d (exclusions d R) ∧
            (∀ k h, checksAt d R m R k h (exclusions d R) →
              ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
            (ro_less Q e o e n → checksGiven d R m R e e (exclusions d R) ∧
              ¬ solvesAt d R m R e e (exclusions d R))) ∧
       (∀ d R, completeAt d R d d → ∀ b M, archive d R b M →
          ∃ Y, pathAt d R d d Y ∧ archive d R b Y) ∧
       (∀ d R b, level b Q Q → ∀ Y, fits d R b Y →
          verifies d R b Q (pinned Y) Y ∧ verifies d R b Q (withUnit Y) Y) ∧
       (∀ u b, rc_count Q e o u → rc_count Q e o b → IntrinsicSum Q u u b → ∀ d R Y, archive d R b Y →
            (∃ F G, binary d R F ∧ binary d R G ∧ equal (Y F) Q ∧
              equal (Y G) (cross Q) ∧ equal (across Y F) (across Y G) ∧ ¬ equal (Y F) (Y G)) ∧
            verifies d R b Q (pinned Y) Y ∧ verifies d R b Q (withUnit Y) Y ∧
            ¬ recoversHit d R b Q (pinned Y) (across Y) ∧
            recoversHit d R b Q (withUnit Y) (across Y) ∧
            ¬ verifies d R b Q (withUnit Y) (across Y)) ∧
       (∀ d R, (∀ k h, completeAt d R k h → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) →
          ∀ b Y, pathAt d R d d Y → archive d R b Y →
            solvesAt d R b Q d d (pinned Y) ∧
            ∀ k h, solvesAt d R b Q k h (pinned Y) → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
       (∀ lift, orients lift → ∀ t, IntrinsicSum Q e e t →
          ∀ d R, resolves d R → completeAt d R d d →
            ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ level m Q Q ∧
              ∀ S, SameViews Q S →
                (∀ V,
                  (legal d R m S V ↔ ∃ k h, checksAt d R m S k h V) ∧
                  (legal d R m S V ↔ checksAt d R m S d d V) ∧
                  (legal d R m S V → solvesAt d R m S d d V)) ∧
                (∀ k h V Y, pathAt d R k h Y → verifies d R m S V Y →
                    ∃ get, coherent get ∧ pathAt d R k h (fun F => get (Y F)) ∧
                      serves d R m S V (fun F => get (Y F))) ∧
                (∀ V, legal d R m S V → ∀ Y, visible d R Y →
                  ∀ k P, indexed k P → carried d R P Y →
                    (recoversHit d R m S V Y ↔ shared d R m S V Y)) ∧
                ∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
                  (∀ k V,
                    (checksAt d R m S k h V ↔ testRecord d R m S k h c V) ∧
                    (checksAt d R m S k h V → solvesAt d R m S k h V ∧ checksGiven d R m S k h V)) ∧
                  (∀ k V, legal d R m S V →
                    (solvesAt d R m S k h V ↔ hasCommon d R m S k h V) ∧
                    (hasCommon d R m S k h V ↔ hasRecord d R m S k h b V) ∧
                    (hasRecord d R m S k h b V ↔ hasReturn d R m S k h c V)) ∧
                  ∀ T V Y, visible d R Y → (∀ F, binary d R F → level c T (Y F)) →
                    verifies d R m S V Y →
                    (verifies d R m S V (across Y) ↔ respectsPair d R m S V Y) ∧
                    (recoversHit d R m S V (across Y) ↔ overlap d R m S V Y)) ∧
       (∃ lift t, orients lift ∧ IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          (∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
            ∀ d R k h Y, pathAt d R k h Y → fits d R b Y →
              ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ pathAt d R k h (across Z) ∧
                (∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧
                  equal (cross (across Z F)) (Y F)) ∧
                ∀ F G, binary d R F → binary d R G →
                  (equal (across Z F) (across Z G) ↔ equal (Y F) (Y G))) ∧
          (∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
            ∀ d R k W,
              (delivers d R k h W ↔ before d R k h b W) ∧
              (before d R k h b W ↔ through d R k h c W) ∧
              (delivers d R k h W ↔ ∃ Y, pathAt d R k h Y ∧ derives d R Y W)) ∧
          (∀ h, rc_count Q e o h → ∃ n d m, IntrinsicSum Q h e n ∧
            rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧
            ∀ R, SameViews Q R →
              checksGiven d R m R e e (exclusions d R) ∧
              (∀ k, ¬ solvesAt d R m R k h (exclusions d R)) ∧
              ∃ k, solvesAt d R m R k n (exclusions d R)) ∧
          ∀ n, rc_count Q e o n → ∃ d p m z, rpow_at Q e o t n d ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
            rpow_at Q e o t d z ∧ level d Q Q ∧
            ∀ R, SameViews Q R → prices n d p m R ∧
              (legal d R m R (exclusions d R) ∧
                checksAt d R m R d d (exclusions d R) ∧
                (∀ k h, checksAt d R m R k h (exclusions d R) →
                  ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
                (ro_less Q e o e n → checksGiven d R m R e e (exclusions d R) ∧
                  ¬ solvesAt d R m R e e (exclusions d R))) ∧
              (ro_less Q e o e n →
                (∃ A, level d R A) ∧
                (∀ A, level d R A → binary d R (excluding A) ∧ finds d R (excluding A)) ∧
                (∀ A B, level d R A → level d R B →
                  (sameOn d R (excluding A) (excluding B) ↔ equal A B)) ∧
                (∀ A B, level d R A → level d R B →
                  ∃ U, level d R U ∧ excluding A U ∧ excluding B U) ∧
                (∀ A U, level d R A → level d R U →
                  ((∀ B, level d R B → ¬ equal A B → excluding B U) ↔ equal A U)) ∧
                ¬ (∃ U, level d R U ∧ ∀ A, level d R A → excluding A U)) ∧
              (∃ Y, pathAt d R d d Y ∧ archive d R z Y ∧
                (∃ F G, binary d R F ∧ binary d R G ∧ equal (Y F) Q ∧
                  equal (Y G) (cross Q) ∧ equal (across Y F) (across Y G) ∧ ¬ equal (Y F) (Y G)) ∧
                verifies d R z Q (pinned Y) Y ∧ verifies d R z Q (withUnit Y) Y ∧
                ¬ recoversHit d R z Q (pinned Y) (across Y) ∧
                recoversHit d R z Q (withUnit Y) (across Y) ∧
                ¬ verifies d R z Q (withUnit Y) (across Y) ∧
                solvesAt d R z Q d d (pinned Y) ∧
                ∀ k h, solvesAt d R z Q k h (pinned Y) → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
              ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ level m Q Q ∧
                ∀ S, SameViews Q S →
                  (∀ V,
                    (legal d R m S V ↔ ∃ k h, checksAt d R m S k h V) ∧
                    (legal d R m S V ↔ checksAt d R m S d d V) ∧
                    (legal d R m S V → solvesAt d R m S d d V)) ∧
                  (∀ k h V Y, pathAt d R k h Y → verifies d R m S V Y →
                      ∃ get, coherent get ∧ pathAt d R k h (fun F => get (Y F)) ∧
                        serves d R m S V (fun F => get (Y F))) ∧
                  (∀ V, legal d R m S V → ∀ Y, visible d R Y →
                    ∀ k P, indexed k P → carried d R P Y →
                      (recoversHit d R m S V Y ↔ shared d R m S V Y)) ∧
                  ∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
                    (∀ k V,
                      (checksAt d R m S k h V ↔ testRecord d R m S k h c V) ∧
                      (checksAt d R m S k h V → solvesAt d R m S k h V ∧ checksGiven d R m S k h V)) ∧
                    (∀ k V, legal d R m S V →
                      (solvesAt d R m S k h V ↔ hasCommon d R m S k h V) ∧
                      (hasCommon d R m S k h V ↔ hasRecord d R m S k h b V) ∧
                      (hasRecord d R m S k h b V ↔ hasReturn d R m S k h c V)) ∧
                    ∀ T V Y, visible d R Y → (∀ F, binary d R F → level c T (Y F)) →
                      verifies d R m S V Y →
                      (verifies d R m S V (across Y) ↔ respectsPair d R m S V Y) ∧
                      (recoversHit d R m S V (across Y) ↔ overlap d R m S V Y))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
       let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
       let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, C F → B F ∨ ¬ B F) ∧
         ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
       let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
       let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∀ F, C F → named (W F)) ∧
         ∀ F, C F → ∀ i j, ∃ M, S M ∧
           ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
       let flexible := fun k h C L W =>
         ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
           (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
           (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
           (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → probe D M B →
             P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
             routes D B Y Z V → P j b D S V) → P k h C L W
       let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
         (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
         ∀ A, level m S A → H A ∨ ¬ H A
       let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
       let solvesAt := fun d R m S k h V =>
         ∃ W, pathAt d R k h W ∧ serves d R m S V W
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let hitsWithin := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
         ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧
           (∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
           ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T
       let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
       let checksGiven := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ A, level m S A → ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => V F A)
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let exclusions := fun d R F => avoids (forbid d R F)
       let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → level b Q (W F)
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
       let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
       let matchesAt := fun t d R k h =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
           checksGiven d R m S k h V → solvesAt d R m S k h V
       let matchesQuestions := fun t d R h =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
           (∃ k, rc_count Q e o k ∧ checksGiven d R m S k h V) →
             ∃ k, rc_count Q e o k ∧ solvesAt d R m S k h V
       let oneAnswer := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∃ A, level m S A ∧ ∀ F, binary d R F → finds m S (V F) → V F A
       let coherent := fun get : (X → X → Prop) → X → X → Prop =>
         ∀ A B, equal A B → equal (get A) (get B)
       let listing := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b H =>
         coherent H ∧ (∀ A, level b Q A → level m S (H A)) ∧
         ∀ F, binary d R F → finds m S (V F) → ∃ A, level b Q A ∧ V F (H A)
       let coversAt := fun d R m S V b => ∃ H, listing d R m S V b H
       let localAt := fun d R (B : (((X → X → Prop) → Prop) → Prop)) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → (B F ↔ B G)
       let singleAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ U, level m S U → ∃ A, level d R A ∧ localAt d R (fun F => V F U) A
       let parentTests := fun d R b (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → binary b Q (g F)) ∧
         ∀ T, level b Q T → ∃ A, level d R A ∧ localAt d R (fun F => g F T) A
       let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, binary d R F → C F ∨ ¬ C F) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
       let resolves := fun d R => ∀ C, clear d R C →
         (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
       let atSlot := fun b (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
           (H : (X → X → Prop) → X → X → Prop) (F : ((X → X → Prop) → Prop)) A =>
         level b Q A ∧ V F (H A)
       let regular := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → binary m S (V F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
       let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ R F, SameViews Q R → binary d R F →
           level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
           ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
       let expresses := fun d R b W => ∃ Y, fits d R b Y ∧ visible d R Y ∧ derives d R Y W
       let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
       let covered := fun d R h W =>
         ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧ supports d R H W ∧
           ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H
       let retains := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
       let completeAt := fun d R k h =>
         ∃ Y, pathAt d R k h Y ∧ retains d R Y
       (∀ (g : ((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) k h C L Y,
          flexible k h C L Y →
          ∀ (D : ((X → X → Prop) → Prop) → Prop)
              (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)),
            (∀ F, D F → C (g F)) →
            (∀ M, L M → S (fun F => M (g F))) →
            flexible k h D S (fun F => Y (g F))) ∧
       (∀ d R m S b, resolves d R → (∃ A, level m S A) →
          ∀ Y, visible d R Y → fits d R b Y → ∀ get, coherent get →
            (∀ F, binary d R F → level m S (get (Y F))) →
            ∃ H, coherent H ∧ (∀ T, level b Q T → level m S (H T)) ∧
              ∀ F, binary d R F → equal (H (Y F)) (get (Y F))) ∧
       (∀ d R A, level d R A → ∀ Y, pathAt d R e e Y →
          ∃ U, level d R U ∧ fixedAt d R Y U) ∧
       (∀ d R m S V, legal d R m S V → ∀ b H, listing d R m S V b H →
          regular d R b Q (atSlot b V H) ∧
          ∀ F, binary d R F → (finds b Q (atSlot b V H F) ↔ finds m S (V F))) ∧
       (∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∀ d R, resolves d R → ∀ m S, (∃ A, level m S A) →
            ∀ V, legal d R m S V → ∀ k, solvesAt d R m S k h V → coversAt d R m S V b) ∧
       (∀ d R m S V, legal d R m S V → ∀ b, coversAt d R m S V b →
          ∀ pick, rule b pick → ∃ W, serves d R m S V W ∧ expresses d R b W) ∧
       (∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ m S, (∃ A, level m S A) → ∀ V, legal d R m S V →
          ∀ h b, rpow_at Q e o t h b →
            (coversAt d R m S V b ↔ ∃ k, solvesAt d R m S k h V) ∧
            (coversAt d R m S V b ↔ ∃ k, IntrinsicSum Q h p k ∧ solvesAt d R m S k h V)) ∧
       (∀ d R A, level d R A → ∀ m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))),
          (checksGiven d R m S e e V ↔
            singleAt d R m S V ∧
            ∀ U, level m S U → ∀ F, binary d R F → V F U ∨ ¬ V F U)) ∧
       (∀ d R b g, parentTests d R b g → ∀ k h Y, pathAt b Q k h Y →
          pathAt d R k h (fun F => Y (g F))) ∧
       (∀ d R m S V, legal d R m S V → singleAt d R m S V →
          ∀ b H, listing d R m S V b H → parentTests d R b (atSlot b V H)) ∧
       (∀ b k h Y, pathAt b Q k h Y →
          (∀ F, binary b Q F → level b Q (Y F) ∧ (F (Y F) ↔ finds b Q F)) →
          ∀ d R m S V, legal d R m S V → singleAt d R m S V →
            coversAt d R m S V b → solvesAt d R m S k h V) ∧
       (∀ i a C L W, flexible i a C L W →
          ∀ k h, rc_count Q e o k → rc_count Q e o h →
            ¬ ro_less Q e o k i → ¬ ro_less Q e o h a → flexible k h C L W) ∧
       (∀ k h C L W, flexible k h C L W → SameRow Q k o ∨ SameRow Q h o →
          ∀ F G, C F → C G → equal (W F) (W G)) ∧
       (∀ b m S, rc_count Q e o b → ∀ H, coherent H →
          (∀ A, level b Q A → level m S (H A)) → indexed b (level b Q) →
          ∃ T, binary m S T ∧ (∀ B, T B → level m S B) ∧ (∀ A, level b Q A → T (H A)) ∧
            ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T) ∧
       (∀ b m S, rc_count Q e o b → indexed b (level b Q) → (∃ A, level m S A) →
          ∀ T : (X → X → Prop) → Prop, (∀ B, T B → level m S B) →
          ∀ k, rc_count Q e o k → ¬ ro_less Q e o b k → indexed k T →
          ∃ H, coherent H ∧ (∀ A, level b Q A → level m S (H A)) ∧
            ∀ B, T B → ∃ A, level b Q A ∧ equal B (H A)) ∧
       (∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∀ d R m S, (∃ A, level m S A) → ∀ V, legal d R m S V →
            (hitsWithin d R m S V b ↔ coversAt d R m S V b)) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → ∀ k h, rc_count Q e o k → rc_count Q e o h →
            (SameRow Q k o ∨ SameRow Q h o) →
            (solvesAt d R m S k h V ↔ oneAnswer d R m S V) ∧
            (checksGiven d R m S k h V → oneAnswer d R m S V)) ∧
       (∀ t h b q, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          rc_count Q e o q → IntrinsicSum Q q e b →
          ∀ d R A, level d R A → ∀ m S, (∃ U, level m S U) →
            ∀ V, legal d R m S V → checksGiven d R m S e e V →
              hitsWithin d R m S V b → solvesAt d R m S q h V) ∧
       (∀ t h b q, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          rc_count Q e o q → IntrinsicSum Q q e b →
          ∀ n d p z, rpow_at Q e o t n d → rc_count Q e o p →
            IntrinsicSum Q p e d → rpow_at Q e o t d z →
            ∀ R, SameViews Q R → ∀ m S, (∃ A, level m S A) → ∀ V, legal d R m S V →
              (hitsWithin d R m S V b ↔ ∃ k, solvesAt d R m S k h V) ∧
              (hitsWithin d R m S V b ↔ ∃ k, IntrinsicSum Q h p k ∧ solvesAt d R m S k h V) ∧
              (checksGiven d R m S e e V →
                (hitsWithin d R m S V b ↔ solvesAt d R m S q h V))) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ b, rc_count Q e o b →
            (hitsWithin d R m R (exclusions d R) b ↔ ¬ ro_less Q e o b d)) ∧
       (∀ t i j b, IntrinsicSum Q e e t → rc_count Q e o i → IntrinsicSum Q i e j →
          rpow_at Q e o t j b → ∀ d R A, level d R A →
            ∀ B : ((X → X → Prop) → Prop) → Prop,
              (∀ F, binary d R F → B F ∨ ¬ B F) →
              covered d R j (fun F (_ _ : X) => B F) →
              ∃ Y, pathAt d R j e Y ∧ reads d R Y B) ∧
       (∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ m S V, legal d R m S V →
            checksGiven d R m S d e V) ∧
       (∀ t d R, IntrinsicSum Q e e t → rc_count Q e o d → completeAt d R d d →
          ∀ z, rpow_at Q e o t d z → ∀ V, legal d R z Q V →
            checksGiven d R z Q d e V →
            (∀ k h, solvesAt d R z Q k h V → ¬ ro_less Q e o h d) →
            ∀ h, rc_count Q e o h →
              (matchesQuestions t d R h ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d) ∧
              ∀ k, rc_count Q e o k → ¬ ro_less Q e o k d →
                (matchesAt t d R k h ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d)) ∧
       (∀ t d z, IntrinsicSum Q e e t → rpow_at Q e o t d z →
          ∀ R Y, archive d R z Y → ∀ b, rc_count Q e o b →
            (hitsWithin d R z Q (pinned Y) b ↔ ¬ ro_less Q e o b z)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
          ∀ n, rc_count Q e o n → ∃ d p m z, rpow_at Q e o t n d ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
            rpow_at Q e o t d z ∧ level d Q Q ∧ ∀ R, SameViews Q R →
            (∀ b, rc_count Q e o b →
              (hitsWithin d R m R (exclusions d R) b ↔ ¬ ro_less Q e o b d)) ∧
            (∃ Y, archive d R z Y ∧ legal d R z Q (pinned Y) ∧
              checksGiven d R z Q d e (pinned Y) ∧ solvesAt d R z Q d d (pinned Y) ∧
              (∀ k h, solvesAt d R z Q k h (pinned Y) →
                ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
              ∀ b, rc_count Q e o b →
                (hitsWithin d R z Q (pinned Y) b ↔ ¬ ro_less Q e o b z)) ∧
            (∀ h, rc_count Q e o h →
              (matchesQuestions t d R h ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d) ∧
              ∀ k, rc_count Q e o k → ¬ ro_less Q e o k d →
                (matchesAt t d R k h ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d)) ∧
            ∀ a, rc_count Q e o a → ∃ l, rpow_at Q e o t a l ∧
              ∀ S, SameViews Q S → (∃ A, level l S A) ∧ ∀ V, legal d R l S V →
              checksGiven d R l S d e V ∧
              (∀ k h, rc_count Q e o k → rc_count Q e o h →
                (SameRow Q k o ∨ SameRow Q h o) →
                (solvesAt d R l S k h V ↔ oneAnswer d R l S V) ∧
                (checksGiven d R l S k h V → oneAnswer d R l S V)) ∧
              ∀ h, rc_count Q e o h → ∃ b q, rpow_at Q e o t h b ∧
                rc_count Q e o q ∧ IntrinsicSum Q q e b ∧
                (hitsWithin d R l S V b ↔ ∃ k, solvesAt d R l S k h V) ∧
                (hitsWithin d R l S V b ↔ ∃ k, IntrinsicSum Q h p k ∧ solvesAt d R l S k h V) ∧
                (checksGiven d R l S e e V →
                  (hitsWithin d R l S V b ↔ solvesAt d R l S q h V)))) ∧
      (let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
       let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
       let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
       let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
       let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
       let binary := fun d R (F : (X → X → Prop) → Prop) =>
         stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
       let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
         ∀ U, level d R U → (F U ↔ G U)
       let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
         (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
         ∀ A, level m S A → H A ∨ ¬ H A
       let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
       let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
       let indexed := fun d (F : (X → X → Prop) → Prop) =>
         ∃ I : X → (X → X → Prop) → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
           (∀ U, F U ↔ ∃ i, I i U) ∧
           ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let hitsWithin := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
         ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧
           (∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
           ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T
       let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → level b Q (W F)
       let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
       let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
         ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
       let shared := fun d R m S V Y =>
         ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
       let via := fun d R m S V b =>
         ∃ Y, fits d R b Y ∧ visible d R Y ∧ shared d R m S V Y
       let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
           (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
           equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
       let after := fun d R m S V Y c =>
         ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
       let joint := fun d R m S V b c =>
         ∃ Y, fits d R b Y ∧ visible d R Y ∧ after d R m S V Y c
       let restricted := fun (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
           (Y : (((X → X → Prop) → Prop) → X → X → Prop)) A F U =>
         equal A (Y F) ∧ V F U
       let perValue := fun d R m S V b Y c =>
         ∀ A, level b Q A → hitsWithin d R m S (restricted V Y A) c
       let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
       let serial := fun d R m S V b c =>
         ∃ Y Z, fits d R b Y ∧ visible d R Y ∧ fits d R c Z ∧
           derives d R Y Z ∧ shared d R m S V Z
       let minimum := fun d R m S V l => rc_count Q e o l ∧
         ∀ b, rc_count Q e o b → (hitsWithin d R m S V b ↔ ¬ ro_less Q e o b l)
       let depth := fun t l r => rc_count Q e o r ∧
         ∀ i b, rpow_at Q e o t i b → (¬ ro_less Q e o b l ↔ ¬ ro_less Q e o i r)
       let interfaces := fun t d R m S V r =>
         (∀ i b, rpow_at Q e o t i b →
           (via d R m S V b ↔ ¬ ro_less Q e o i r)) ∧
         ∀ i b j c, rpow_at Q e o t i b → rpow_at Q e o t j c →
           (serial d R m S V b c ↔ ¬ ro_less Q e o i r ∧ ¬ ro_less Q e o j r) ∧
           (∀ Y, fits d R b Y → visible d R Y →
             (after d R m S V Y c ↔ perValue d R m S V b Y c)) ∧
           ∀ h, IntrinsicSum Q i j h →
             (joint d R m S V b c ↔ ¬ ro_less Q e o h r) ∧
             (¬ ro_less Q e o h r ↔
               ∃ Y, fits d R b Y ∧ visible d R Y ∧ perValue d R m S V b Y c)
       let measured := fun t d R m S V l r =>
         minimum d R m S V l ∧ depth t l r ∧ interfaces t d R m S V r ∧
         (∀ k, minimum d R m S V k → SameRow Q l k) ∧
         ∀ h, depth t l h → SameRow Q r h
       let suppliedVia := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
         ∃ W : ((X → X → Prop) → Prop) → (X → X → Prop) → X → X → Prop,
           ∀ F U, binary d R F → level m S U → level b Q (W F U) ∧
             ∀ G T, binary d R G → level m S T →
               (equal (W F U) (W G T) ↔ (V F U ↔ V G T))
       let transfers := fun t d R b =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
           ∀ V, legal d R m S V → suppliedVia d R m S V b → via d R m S V b
       let constantAnswer := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ F U G T, binary d R F → level m S U → binary d R G → level m S T →
           (V F U ↔ V G T)
       let opposite := fun x y => ∃ a b c g,
         ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
         ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
         IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
       let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
       let paired := fun U => ReadThrough Q U (cross U)
       let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
       let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
       let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
         ∃ F, binary d R F ∧ equal (W F) T
       let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
       let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
       let withUnit := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal Q A ∨ equal (Y F) A
       let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
       let target := fun S i j u v =>
         ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
       let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
         level d R (target Q e j) ∧ ¬ F (target Q e j)
       let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
       let exclusions := fun d R F => avoids (forbid d R F)
       let rectangle := fun b c a
           (pack : (X → X → Prop) → (X → X → Prop) → X → X → Prop)
           (left right : (X → X → Prop) → X → X → Prop) =>
         (∀ U V, level b Q U → level c Q V → level a Q (pack U V)) ∧
         (∀ W, level a Q W → level b Q (left W) ∧ level c Q (right W)) ∧
         ∀ U V W, level b Q U → level c Q V → level a Q W →
           (equal (pack U V) W ↔ equal U (left W) ∧ equal V (right W))
       let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
       let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
         (∀ A, SameViews Q A → root A (lift A)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
       let lastBit := fun (lift : ((X → X → Prop) → X → X → Prop)) (U : X → X → Prop) =>
         equal U (lift (ReadThrough Q U U))
       let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
         (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
         ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
           (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
       let mark := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
         lastBit (fun A => name A (Q e e))
       let square := fun A => ReadThrough Q A A
       let loss := fun t d R m S V Y j =>
         ∀ k u, rpow_at Q e o t k u →
           (after d R m S V Y u ↔ ¬ ro_less Q e o k j)
       let optimalCuts := fun t d R m S V r =>
         ∃ a, rpow_at Q e o t r a ∧ via d R m S V a ∧
           (∀ Y, fits d R a Y → visible d R Y → shared d R m S V Y →
             (after d R m S V (across Y) e ↔ SameRow Q r o) ∧
             after d R m S V (across Y) t) ∧
           ∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j r →
             ∃ b c, rpow_at Q e o t i b ∧ rpow_at Q e o t j c ∧
             ∃ pack left right, rectangle b c a pack left right ∧
               (∀ W, level a Q W → level c (left W) W ∧
                 ∀ U, level c U W → equal U (left W)) ∧
               ∀ Y, fits d R a Y → visible d R Y → shared d R m S V Y →
                 together d R m S V (fun F => left (Y F)) (fun F => right (Y F)) ∧
                 loss t d R m S V (fun F => left (Y F)) j
       let coherent := fun get : (X → X → Prop) → X → X → Prop =>
         ∀ A B, equal A B → equal (get A) (get B)
       let listing := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b H =>
         coherent H ∧ (∀ A, level b Q A → level m S (H A)) ∧
         ∀ F, binary d R F → finds m S (V F) → ∃ A, level b Q A ∧ V F (H A)
       let coversAt := fun d R m S V b => ∃ H, listing d R m S V b H
       let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, binary d R F → C F ∨ ¬ C F) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
       let resolves := fun d R => ∀ C, clear d R C →
         (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
       let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ R F, SameViews Q R → binary d R F →
           level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
           ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
       let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
       let hits := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
           (H : (X → X → Prop) → Prop) =>
         ∀ F, binary d R F → finds m S (V F) → ∃ A, level m S A ∧ H A ∧ V F A
       let boundedSet := fun m S (H : (X → X → Prop) → Prop) b =>
         ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k (fun A => level m S A ∧ H A)
       let squareOf := fun (Y : ((X → X → Prop) → Prop) → X → X → Prop) F =>
         ReadThrough Q (Y F) (Y F)
       let remaining := fun t d R m S V Y j =>
         rc_count Q e o j ∧ loss t d R m S V Y j
       let available := fun t d R Y => ∃ i b,
         rpow_at Q e o t i b ∧ fits d R b Y ∧ visible d R Y
       let offsets := fun t d R m S V Y Z i =>
         ∀ k c h a, rpow_at Q e o t k c → IntrinsicSum Q i k h → rpow_at Q e o t h a →
           after d R m S V Z c → after d R m S V Y a
       let replaces := fun t d R Y Z i =>
         ∀ j m, rpow_at Q e o t j m → ∀ S, SameViews Q S →
           ∀ V, legal d R m S V → offsets t d R m S V Y Z i
       let chain := fun (E : (((X → X → Prop) → Prop) → X → X → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → X → Prop) Y Z i =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → X → Prop,
           (∀ A B j, rc_count Q e o j → E A B j → P A B j) →
           (∀ A B C j k h, P A B j → P B C k → IntrinsicSum Q j k h → P A C h) →
             P Y Z i
       let reaches := fun t d R m S V Y E i =>
         ∃ Z, available t d R Z ∧ shared d R m S V Z ∧ chain E Y Z i
       let universalAt := fun t d R Y b =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
           ∀ V, legal d R m S V → suppliedVia d R m S V b → after d R m S V Y b
       let outcome := fun t d R m S V Y j =>
         remaining t d R m S V Y j ∧
         (∀ k, remaining t d R m S V Y k → SameRow Q j k) ∧
         (SameRow Q j o ↔ shared d R m S V Y) ∧
         ∀ i, rc_count Q e o i →
           (reaches t d R m S V Y (offsets t d R m S V) i ↔ ¬ ro_less Q e o i j) ∧
           (reaches t d R m S V Y (replaces t d R) i ↔ ¬ ro_less Q e o i j)
       let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
       let named := fun T => SameViews Q T ∨ blank T
       let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
       let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
         (∀ F, C F → B F ∨ ¬ B F) ∧
         ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
       let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
       let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         (∀ F, C F → named (W F)) ∧
         ∀ F, C F → ∀ i j, ∃ M, S M ∧
           ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
       let flexible := fun k h C L W =>
         ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
           (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
           (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
             rc_count Q e o i → IntrinsicSum Q i e j →
             S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
           (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             rc_count Q e o a → IntrinsicSum Q a e b →
             S M → probe D M B →
             P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
             routes D B Y Z V → P j b D S V) → P k h C L W
       let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → named (W F)
       let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
       let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
       let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
       let solvesAt := fun d R m S k h V =>
         ∃ W, pathAt d R k h W ∧ serves d R m S V W
       let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → equal (Y F) (W F)
       let respects := fun (H : (X → X → Prop) → (X → X → Prop) → X → X → Prop) =>
         ∀ A B U V, equal A B → equal U V → equal (H A U) (H B V)
       let follows := fun d R m S V Y k h =>
         ∃ W, pathAt d R k h W ∧ together d R m S V Y W
       let combined := fun d R m S V Y W p s =>
         ∃ l U get, IntrinsicSum Q s p l ∧ pathAt d R l s U ∧
           derives d R U Y ∧ derives d R U W ∧ coherent get ∧
           serves d R m S V (fun F => get (U F)) ∧ pathAt d R l s (fun F => get (U F))
       let built := fun d R m S V Y k h c v p s =>
         ∃ W Z H, pathAt d R k h W ∧ fits d R c W ∧ visible d R W ∧
           together d R m S V Y W ∧ pathAt d R k h Z ∧ fits d R v Z ∧
           pathAt d R k h (across Z) ∧ agrees d R (fun F => cross (across Z F)) W ∧
           respects H ∧ serves d R m S V (fun F => H (Y F) (W F)) ∧
           serves d R m S V (fun F => H (Y F) (cross (across Z F))) ∧
           (∀ l q T, pathAt d R l q T → agrees d R T Y → ∀ x y,
             IntrinsicSum Q l k x → IntrinsicSum Q q h y → solvesAt d R m S x y V) ∧
           combined d R m S V Y W p s
       let directAnswer := fun d R m S V (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∃ H, respects H ∧ serves d R m S V (fun F => H (Y F) (W F)) ∧
           ∀ k h, pathAt d R k h W → ∀ l q T, pathAt d R l q T → agrees d R T Y →
             ∀ x y, IntrinsicSum Q l k x → IntrinsicSum Q q h y →
               pathAt d R x y (fun F => H (T F) (W F)) ∧
               serves d R m S V (fun F => H (T F) (W F))
       let comparison := fun d R m S V Y j b k h c v p s =>
         ((∃ l, follows d R m S V Y l h) ↔ ¬ ro_less Q e o h j) ∧
         (follows d R m S V Y k h ↔ ¬ ro_less Q e o h j) ∧
         (built d R m S V Y k h c v p s ↔ ¬ ro_less Q e o h j) ∧
         ((∀ A, level b Q A → solvesAt d R m S k h (restricted V Y A)) ↔ ¬ ro_less Q e o h j)
       let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
       let checksGiven := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ A, level m S A → ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => V F A)
       let localAt := fun d R (B : (((X → X → Prop) → Prop) → Prop)) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → (B F ↔ B G)
       let singleAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∀ U, level m S U → ∃ A, level d R A ∧ localAt d R (fun F => V F U) A
       let retains := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
       let completeAt := fun d R k h =>
         ∃ Y, pathAt d R k h Y ∧ retains d R Y
       let prices := fun n d p m R =>
         checksGiven d R m R e e (exclusions d R) ∧
         solvesAt d R m R p n (exclusions d R) ∧
         (∀ k h, solvesAt d R m R k h (exclusions d R) →
           ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n) ∧
         completeAt d R d d ∧
         ∀ k h, completeAt d R k h → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d
       let upAt := fun d R m S
           (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U =>
         level m S U ∧ ∀ F, binary d R F → F A → V F U
       let downAt := fun d R m S
           (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U =>
         level m S U ∧ ∀ F, binary d R F → ¬ F A → V F U
       let side := fun d R m S V A U => upAt d R m S V A U ∨ downAt d R m S V A U
       let doubleAt := fun d R m S V A =>
         level d R A ∧ finds m S (upAt d R m S V A) ∧ finds m S (downAt d R m S V A)
       let chosen := fun d R m S V
           (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) A =>
         pick S (side d R m S V A)
       let covered := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (H : (X → X → Prop) → X → X → Prop) =>
         (∀ A B, level d R A → level d R B → equal A B → equal (H A) (H B)) ∧
         (∀ A, level d R A → level m S (H A)) ∧
         ∀ F, binary d R F → finds m S (V F) → ∃ A, level d R A ∧ V F (H A)
       let room := fun (B : X → X → Prop) i j =>
         ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
           ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
       let checkIn := fun d R m S V (B : X → X → Prop) =>
         ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ checksGiven d R m S k h V
       let solveIn := fun d R m S V (B : X → X → Prop) =>
         ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ solvesAt d R m S k h V
       let fromOne := fun t d R B =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
           checksGiven d R m S e e V → solveIn d R m S V B
       let allAt := fun t d R B =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
           solveIn d R m S V B
       let parentTests := fun d R b (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         (∀ F, binary d R F → binary b Q (g F)) ∧
         ∀ T, level b Q T → ∃ A, level d R A ∧ localAt d R (fun F => g F T) A
       let selects := fun t
           (choose : X → (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ n d, rpow_at Q e o t n d → rule d (choose n)
       let rates := fun t =>
         ∀ n, rc_count Q e o n → ∃ d p m, rpow_at Q e o t n d ∧
           rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
           ∀ R, SameViews Q R → prices n d p m R
       let pattern := fun d R z V =>
         legal d R z Q V ∧ checksGiven d R z Q d e V ∧
         ∀ k h, solvesAt d R z Q k h V → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d
       let accommodates := fun t (B C : X → X → X → Prop) =>
         ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
           checkIn d R m S V (B n) → solveIn d R m S V (C n)
       let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
       let enough := fun t (B : X → X → X → Prop) =>
         ∀ n d, rpow_at Q e o t n d → room (B n) d d
       let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
         ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
           B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
       let generated := fun (L : (X → X → X → Prop) → Prop) B =>
         ∀ P : (X → X → X → Prop) → Prop, P oneBudget → (∀ A, L A → P A) →
           (∀ A C, P A → P C → P (combinedBudget A C)) → P B
       let acrossLevels := fun t L =>
         ∀ B, generated L B → ∃ C, generated L C ∧ accommodates t B C
       let completeScale := fun t L => ∃ B, generated L B ∧ enough t B
       let works := fun t (P : X → X → (X → X → Prop) → X → X → (X → X → Prop) →
           (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → Prop)
           (test : X → (X → X → Prop) → X → (X → X → Prop) →
           (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → (X → X → Prop) → Prop)
           (B : X → X → X → Prop) =>
         ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
           P n d R a m S V → test d R m S V (B n)
       let passesFamilies := fun t L =>
         ∀ P, (∃ B, generated L B ∧ works t P checkIn B) →
           ∃ C, generated L C ∧ works t P solveIn C
       let allFamilies := fun t L =>
         ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d →
           ∀ R, SameViews Q R → allAt t d R (B n)
       let small := fun (_ : X → X → X → Prop) => ¬ Q e e
       let whole := fun t => fun (B : X → X → X → Prop) =>
         ∀ n k h, B n k h ↔ rpow_at Q e o t n k ∧ SameRow Q k h
       let sameFamilies := fun t L =>
         ∀ P, (∃ B, generated L B ∧ works t P solveIn B) ↔
           ∃ C, generated L C ∧ works t P checkIn C
       let injects := fun (T : (X → X → Prop) → Prop) b =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           (∀ A, T A → level b Q (get A)) ∧
           ∀ A B, T A → T B → (equal (get A) (get B) ↔ equal A B)
       let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
       let lossless := fun d R b => ∃ Y, fits d R b Y ∧ reflects d R Y
       let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
         ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
       let parentSize := fun t R n r =>
         ∃ d, rpow_at Q e o t n d ∧ width t (injects (level d R)) r
       let inputSize := fun t R n r =>
         ∃ d, rpow_at Q e o t n d ∧ width t (lossless d R) r
       let laterAt := fun d R k h =>
         ∃ Y, pathAt d R k h Y ∧ ∀ A, level d R A → reads d R Y (fun F => F A)
       let laterEverywhere := fun t L =>
         ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
           ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B n k h ∧ laterAt d R k h
       let tower := fun t i n => ∃ x, rpow_at Q e o t i x ∧ rpow_at Q e o t x n
       let baseBudget := fun (size : X → X → Prop) n k h => size n k ∧ SameRow Q k h
       let productBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
         ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
           B n i j ∧ C n a b ∧ am_mul Q e o i a k ∧ am_mul Q e o j b h
       let underBudget := fun (A C : X → X → X → Prop) =>
         ∀ n k h, rc_count Q e o n → rc_count Q e o k → rc_count Q e o h → C n k h → room (A n) k h
       let computed := fun size B => ∀ P : (X → X → X → Prop) → Prop,
         P oneBudget → P (baseBudget size) →
         (∀ A C, P A → P C → P (combinedBudget A C)) →
         (∀ A C, P A → P C → P (productBudget A C)) →
         (∀ A C, P A → underBudget A C → P C) → P B
       let bounded := fun t (B : X → X → X → Prop) r => rc_count Q e o r ∧
         ∀ i n j y, tower t i n → IntrinsicSum Q i r j → tower t j y →
           ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h → within y k ∧ within y h
       let exclusionFamily := fun (_ : X) d R (_ : X) m S
           (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         IntrinsicSum Q d d m ∧ (∀ A, level m S A ↔ level m R A) ∧
         ∀ F A, binary d R F → level m S A → (V F A ↔ exclusions d R F A)
       let positions := fun d R (I : X → (X → X → Prop) → Prop) =>
         (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
         (∀ U, level d R U ↔ ∃ i, I i U) ∧
         ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
           ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
       let prefixMark := fun (I : X → (X → X → Prop) → Prop) i
           (F : (X → X → Prop) → Prop) a (_ : X) => ro_less Q e o a i ∧ ∃ A, I a A ∧ F A
       let bitTable := fun (B : (((X → X → Prop) → Prop) → Prop)) F (_ _ : X) => B F
       let verdictAt := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => finds m S (V F))
       let verdictIn := fun d R m S V (B : X → X → Prop) =>
         ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ verdictAt d R m S k h V
       let verdictScale := fun t L =>
         ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d → room (B n) d e
       let passesDecisions := fun t L =>
         ∀ P, (∃ B, generated L B ∧ works t P checkIn B) →
           ∃ C, generated L C ∧ works t P verdictIn C
       let singleQuestion := fun t (B : X → X → X → Prop) =>
         ∀ n k h, B n k h ↔ rpow_at Q e o t n k ∧ SameRow Q h e
       let direct := fun d R k W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
           (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
             level d R A → P i Y → P i Z →
             (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
             P j V) → P k W
       let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W, cells d R W ∧ ∀ F, binary d R F →
           SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
       let returnsViaPair := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let top := fun d R i (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∃ A Y Z, level d R A ∧ direct d R i Y ∧ direct d R i Z ∧
           ∀ F, binary d R F → (F A → equal (W F) (Y F)) ∧ (¬ F A → equal (W F) (Z F))
       let unanimous := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
           (C : (((X → X → Prop) → Prop) → Prop)) =>
         ∃ A, level m S A ∧ ∀ F, binary d R F → C F → finds m S (V F) → V F A
       let accepted := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
           (C : (((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F, binary d R F → C F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
       let canGive := fun d R m S V C k => ∃ W, direct d R k W ∧ accepted d R m S V C W
       let yesSide := fun (C : (((X → X → Prop) → Prop) → Prop)) (A : X → X → Prop)
           (F : (X → X → Prop) → Prop) => C F ∧ F A
       let noSide := fun (C : (((X → X → Prop) → Prop) → Prop)) (A : X → X → Prop)
           (F : (X → X → Prop) → Prop) => C F ∧ ¬ F A
       let splitsAt := fun d R m S V C i A =>
         canGive d R m S V (yesSide C A) i ∧ canGive d R m S V (noSide C A) i
       let height := fun d R m S V C j => rc_count Q e o j ∧
         ∀ k, rc_count Q e o k → (canGive d R m S V C k ↔ ¬ ro_less Q e o k j)
       let allInputs := fun (_ : (X → X → Prop) → Prop) => Q e e
       let branchLaw := fun d R m S V
           (J : ((((X → X → Prop) → Prop) → Prop) → X → Prop)) =>
         (∀ C, clear d R C → ∀ k, SameRow Q k o → (J C k ↔ unanimous d R m S V C)) ∧
         ∀ C, clear d R C → ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j →
           (J C j ↔ ∃ A, level d R A ∧ J (yesSide C A) i ∧ J (noSide C A) i)
       let tagTask := fun (U Z : X → X → Prop)
           (B : (((X → X → Prop) → Prop) → Prop)) F A =>
         (B F ∧ equal U A) ∨ (¬ B F ∧ equal Z A)
       let reports := fun d R B k => ∃ Y, direct d R k Y ∧ reads d R Y B
       let threshold := fun (H : X → Prop) i =>
         rc_count Q e o i ∧ ∀ k, rc_count Q e o k → (H k ↔ ¬ ro_less Q e o k i)
       let rangeTest := fun (H : X → Prop) d =>
         (∀ k, rc_count Q e o k → H k ∨ ¬ H k) ∧
         (∀ i j, rc_count Q e o i → rc_count Q e o j → ¬ ro_less Q e o j i → H i → H j) ∧ H d
       let checkedAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) k =>
         ∀ A, level m S A → reports d R (fun F => V F A) k
       let answerable := fun d R m S V => canGive d R m S V allInputs
       let existsAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
         reports d R (fun F => finds m S (V F))
       let leastHeight := fun (H : X → Prop) d i =>
         threshold H i ∧ H i ∧ ¬ ro_less Q e o d i ∧ ∀ j, threshold H j → SameRow Q i j
       let triple := fun d R m S V i j k =>
         leastHeight (checkedAt d R m S V) d i ∧ leastHeight (existsAt d R m S V) d j ∧
         leastHeight (answerable d R m S V) d k
       let byDepth := fun (H : X → (X → X → Prop) → X → (X → X → Prop) →
           (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → X → Prop)
           d R m S V (B : X → X → Prop) =>
         ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ H d R m S V k
       let coversDepth := fun t (B : X → X → X → Prop) =>
         ∀ n d, rpow_at Q e o t n d →
           ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B n k h ∧ ¬ ro_less Q e o k d
       let primitiveScale := fun t L => ∃ B, generated L B ∧ coversDepth t B
       let coversWidth := fun t R L =>
         ∃ B, generated L B ∧ ∀ n, rc_count Q e o n → ∃ d, inputSize t R n d ∧
           ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B n k h ∧ ¬ ro_less Q e o k d
       let primitivePass := fun t L H =>
         ∀ P, (∃ B, generated L B ∧ works t P (byDepth checkedAt) B) →
           ∃ A, generated L A ∧ works t P (byDepth H) A
       let primitiveSame := fun t L =>
         ∀ P, (∃ B, generated L B ∧ works t P (byDepth answerable) B) ↔
           ∃ A, generated L A ∧ works t P (byDepth checkedAt) A
       let off := fun _ : X → X → Prop => ¬ Q e e
       let viaTable := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, binary d R F → B F ∨ ¬ B F) ∧
         ∃ W, supplied d R W ∧ cells d R W ∧
           ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → (B F ↔ B G)
       let scans := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
           (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
             rc_count Q e o i → IntrinsicSum Q i e j →
             viaTable d R B → P i Y → P i Z →
             (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
             P j V) → P h W
       let point := fun A => fun V => equal A V
       let separatesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ A B, level d R A → level d R B → equal (W (point A)) (W (point B)) → equal A B
       let seesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ A, level d R A → ¬ equal (W off) (W (point A))
       let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
           (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
       let sparse := fun d R (F : (X → X → Prop) → Prop) =>
         ∀ A B, level d R A → level d R B → F A → F B → equal A B
       let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
         C off ∧ ∀ A, level d R A → C (point A)
       let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
           ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
       let skip := fun A (F : (X → X → Prop) → Prop) U => F U ∧ ¬ equal A U
       let choosesParent := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, binary d R F → ∀ T, equal (W F) T →
             level d R (get T) ∧ (finds d R F → F (get T))
       let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
       let unpack := fun (T : X → X → Prop) => cross (paired T)
       let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
       let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
       let appears := fun d R (F : (X → X → Prop) → Prop) T =>
         named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
       let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         localCells d R C W ∧ ∀ F, C F → named (W F)
       let answersAny := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F, C F → appears d R F (unpack (W F))
       let saysYes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F G, C F → C G → equal (unpack (W F)) (unpack (W G)) → (finds d R F ↔ finds d R G)
       let reserve := fun (A T : X → X → Prop) i j => T i j ∨ blank T ∧ A i j
       let sendsChild := fun d m R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop)
           (get : (X → X → Prop) → X → X → Prop) =>
         ∀ F, C F → ∀ T, equal (unpack (W F)) T → level m R (get T) ∧
           (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
       let trimmed := fun d R lift A (F : (X → X → Prop) → Prop) => stream d R lift (skip A F)
       let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
       let withReserve := fun d R A F => binary d R F ∧ sparse d R (skip A F)
       let canDecide := fun d R C => ∃ W, takes d R C W ∧ saysYes d R C W
       let canPick := fun d m R C => ∃ W get, takes d R C W ∧ sendsChild d m R C W get
       let agreesThere := fun (C : ((X → X → Prop) → Prop) → Prop)
           (Y Z : ((X → X → Prop) → Prop) → X → X → Prop) => ∀ F, C F → equal (Y F) (Z F)
       let columnInput := fun d R (F : (X → X → Prop) → Prop) =>
         ∃ j, Contact.A Q e j ∧ ∀ A, level d R A → (F A ↔ A e j)
       let unitInput := fun m R (F : (X → X → Prop) → Prop) =>
         ∃ j, Contact.A Q e j ∧ ∀ U, level m R U → (F (square U) ↔ query Q e j U)
       let literalAt := fun m R (F : (X → X → Prop) → Prop) S i j =>
         ∀ U, level m R U → (F (square U) ↔ query S i j U)
       let oneProbe := fun m R F => ∃ S i j, SameViews Q S ∧ literalAt m R F S i j
       let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
       let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
         ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun U => U)) →
           (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
           (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
             P i A → P j (fun U => tie S (A U))) → P h J
       let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
         SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
         ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
       let merged := fun (J : (X → X → Prop) → X → X → Prop) U V =>
         named V ∧ equal (J U) (J V)
       let survives := fun (J : (X → X → Prop) → X → X → Prop)
           (F : (X → X → Prop) → Prop) =>
         ∃ G, stable G ∧ ∀ U, SameViews Q U → (F U ↔ G (J U))
       let passAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop)
           (J : (X → X → Prop) → X → X → Prop) i j =>
         ∀ F, C F → (J (W F) i j ↔ finds d R F)
       let emptyAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop)
           (J : (X → X → Prop) → X → X → Prop) i j =>
         ∀ F, C F → (J (W F) i j ↔ ¬ finds d R F)
       let rowHit := fun (U : X → X → Prop) => ∃ j, Contact.A Q e j ∧ U e j
       let atSomeDepth := fun d R C =>
         ∃ h J W i j, cycles h J ∧ takes d R C W ∧ passAt d R C W J i j
       let getMarked := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ get : (X → X → Prop) → X → X → Prop,
           ∀ F, C F → finds d R F → ∀ T, equal (W F) T → level d R (get T) ∧ F (get T)
       let flip := fun (A : X → X → Prop) i j => A j i
       let diag := fun A => ReadThrough Q A (flip A)
       let pos := fun A => SameViews Q A ∧ ∃ z, A z z
       let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
         ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
       let matchAt := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j F x =>
         move (W F) i x ∧ Y F x j
       let matched := fun (C : ((X → X → Prop) → Prop) → Prop) W Y i j x =>
         ∃ F, C F ∧ matchAt W Y i j F x
       let indexedRows := fun d (H : X → Prop) =>
         ∃ I : X → X → Prop,
           (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ x, I i x) ∧
           (∀ x, H x ↔ ∃ i, I i x) ∧
           ∀ i x, I i x → rc_count Q e o i ∧ ro_less Q e o i d ∧
             ∀ j y, I j y → (SameRow Q i j ↔ SameRow Q x y)
       let recoverAt := fun d R (C : ((X → X → Prop) → Prop) → Prop) W Y i j =>
         ∃ get : X → X → X → Prop, ∀ F, C F → ∀ x, matchAt W Y i j F x →
           ∀ y, SameRow Q x y → level d R (get y) ∧ F (get y)
       let oneProduct := fun d R C =>
         ∃ W Y i j, takes d R C W ∧ takes d R C Y ∧ productAt d R C W Y i j
       let bothOrders := fun d R C j =>
         takes d R C (raw d R) ∧ takes d R C (fun F => flip (raw d R F)) ∧
         productAt d R C (raw d R) (fun F => flip (raw d R F)) e j ∧
         productAt d R C (fun F => flip (raw d R F)) (raw d R) e j
       let directCell := fun d R C =>
         ∃ W i j, takes d R C W ∧ ∀ F, C F → (W F i j ↔ finds d R F)
       let duo := fun A B U => point A U ∨ point B U
       let acrossPair := fun A B (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         SameViews Q (W off) ∧
         equal (ReadThrough Q (W (point A)) (W (point B)))
           (ReadThrough Q (W off) (W (duo A B)))
       let threeLive := fun A B (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         SameViews Q (W (point A)) ∧ SameViews Q (W (point B)) ∧ SameViews Q (W (duo A B))
       let products := fun d R C W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ Z, takes d R C Z → P Z) →
           (∀ Z, P Z → P (fun F => flip (Z F))) →
           (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
       let reportsAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
         ∀ F, C F → (Z F i j ↔ finds d R F)
       let throughTree := fun d R C => ∃ Z i j, products d R C Z ∧ reportsAt d R C Z i j
       let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
       let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
       let walk := fun t n d R M Y H =>
         ∀ P : X → X → (X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → X → X → Prop) →
             (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
           (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
             P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
           (∀ i j k l A S T B C V W J L,
             rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
             SameViews Q A → root A S → root A T → ¬ equal S T →
             P i k S B V J → P i k T C W L →
             P j l A (fun F => ReadThrough Q (B F) (C F))
               (fun F => choose (query Q e e (B F)) (W F) (V F))
               (fun F U => level k S U ∨
                 (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
           P n d R M Y H
       let productLayers := fun d R C h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i Z, SameRow Q i o → takes d R C Z → P i Z) →
           (∀ i Z, P i Z → P i (fun F => flip (Z F))) →
           (∀ i j Z, rc_count Q e o i → IntrinsicSum Q i e j → P i Z → P j Z) →
           (∀ i j U V, rc_count Q e o i → IntrinsicSum Q i e j → P i U → P i V →
             P j (fun F => ReadThrough Q (U F) (V F))) → P h W
       let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
         ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
       let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
       let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
         ∀ F G, binary d R F → binary d R G →
           equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
       let layers := fun d R h W =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i Y, SameRow Q i o → initial d R Y → P i Y) →
           (∀ i j Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
             combines d R Y Z V → P i Y → P i Z → P j V) → P h W
       let shadow := fun d R (W V : ((X → X → Prop) → Prop) → X → X → Prop) =>
         V off e e ∧ ∀ F, binary d R F → V F e e →
           ∀ A, level d R A → F A → equal (W off) (W (point A))
       let signalsEmpty := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (W : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
         ∀ F, C F → (W F i j ↔ ¬ finds d R F)
       let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
         ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
       let readsExistence := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
         ∀ F G, C F → C G → (Z F i j ↔ Z G i j) → (finds d R F ↔ finds d R G)
       let decidesBy := fun d R C h =>
         ∃ k W i j, ¬ ro_less Q e o h k ∧ productLayers d R C k W ∧ readsExistence d R C W i j
       let readsParents := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (J : (((X → X → Prop) → Prop) → Prop) → Prop) =>
         (∀ B, J B → (∀ F, C F → B F ∨ ¬ B F) ∧ ∃ A, level d R A ∧
           ∀ F G, C F → C G → (F A ↔ G A) → (B F ↔ B G)) ∧
         ∀ A, level d R A → ∃ B, J B ∧ ∀ F, C F → (B F ↔ F A)
       let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
           (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
           (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
             (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
             P j W) → P h V
       let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
         ∀ U, equal T U → L F U
       let delivers := fun C J h L => ∃ V, inquiries C J h V ∧ ∀ F, C F → agreeable L F (V F)
       let plan := fun d R (C : ((X → X → Prop) → Prop) → Prop) h L =>
         ∃ H k T, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧
           ¬ ro_less Q e o h k ∧ indexed k H ∧
           (∀ F, C F → (∀ A, H A → ¬ F A) → agreeable L F T) ∧
           ∀ A, H A → ∃ U, ∀ F, C F → F A → agreeable L F U
       let cellTests := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop)
           (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ u v, (∀ F, B F ↔ W F u v) ∨ (∀ F, B F ↔ Y F u v)
       let rowTests := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j
           (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ x, ∀ F, B F ↔ matchAt W Y i j F x
       let markTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ A, level d R A ∧ ∀ F, B F ↔ F A
       let unitRow := fun x (T : X → X → Prop) => ∀ u v, T u v ↔ Q x v
       let returnRow := fun W Y i j F T => ∀ x, matchAt W Y i j F x → unitRow x T
       let returnBit := fun d R F (T : X → X → Prop) => T e e ↔ finds d R F
       let exactRow := fun d R W Y i j F T => returnRow W Y i j F T ∧ (¬ finds d R F → blank T)
       let silentSupport := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           h (V : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧
           ¬ ro_less Q e o h k ∧ indexed k H ∧
           (∀ F, C F → (∀ A, H A → ¬ F A) → equal (V off) (V F)) ∧
           ∀ A, level d R A → ∀ F, C F → F A → equal (V (point A)) (V F)
       let answersAt := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
         ∀ A, level d R A → ∃ T, ∀ F, C F → F A → agreeable L F T
       let misses := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
         ∃ T, ∀ F, C F → ¬ finds d R F → agreeable L F T
       let apartOff := fun d R L =>
         ∀ A, level d R A → ∀ T, agreeable L off T → ¬ agreeable L (point A) T
       let apartPoints := fun d R L =>
         ∀ A B, level d R A → level d R B → ∀ T,
           agreeable L (point A) T → agreeable L (point B) T → equal A B
       let rowLaw := fun d R C W Y i j J p =>
         ∀ h, rc_count Q e o h →
           (delivers C J h (returnRow W Y i j) ↔ ¬ ro_less Q e o h p) ∧
           (delivers C J h (exactRow d R W Y i j) ↔ ¬ ro_less Q e o h d) ∧
           (delivers C J h (returnBit d R) ↔ ¬ ro_less Q e o h d)
       let soluble := fun d R (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
         ∀ F, binary d R F → ∃ T, ∀ G, binary d R G → sameOn d R F G → agreeable L G T
       let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
         U e e ↔ B F
       let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
         level m S T ∧ (finds m S (V F) → V F T)
       let verification := fun C J h m S
           (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
         ∀ T, level m S T → delivers C J h (markedBit (fun F => V F T))
       let construction := fun C J h m S V => delivers C J h (candidate m S V)
       let decision := fun C J h m S V => delivers C J h (markedBit (fun F => finds m S (V F)))
       let tasks := fun t d R
           (P : X → (X → X → Prop) → (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop) =>
         ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V → P m S V
       let identityTask := fun (F : (X → X → Prop) → Prop) => F
       let extraTask := fun d R A F B => equal A B ∨ ¬ finds d R F
       let verificationLaw := fun t d R C J p =>
         ∀ h, rc_count Q e o h →
           (tasks t d R (fun m S V => verification C J h m S V → construction C J h m S V) ↔
              SameRow Q h o ∨ ¬ ro_less Q e o h p) ∧
           (tasks t d R (fun m S V => verification C J h m S V → decision C J h m S V) ↔
              SameRow Q h o ∨ ¬ ro_less Q e o h d)
       let comparisonLaw := fun t d R C J =>
         ∀ h, rc_count Q e o h →
           (tasks t d R (fun m S V => construction C J h m S V → verification C J h m S V) ↔
             ¬ ro_less Q e o h d) ∧
           (tasks t d R (fun m S V => construction C J h m S V ↔ verification C J h m S V) ↔
             ¬ ro_less Q e o h d)
       let inquiryLaw := fun t d R C W Y i j J p =>
         readsParents d R C J ∧ (∀ h, rc_count Q e o h → ∀ L, delivers C J h L ↔ plan d R C h L) ∧
         rowLaw d R C W Y i j J p ∧ verificationLaw t d R C J p ∧ comparisonLaw t d R C J
       let allTests := fun d R B =>
         ∃ W Y i j, takes d R (oneSource d R) W ∧ takes d R (oneSource d R) Y ∧
           productAt d R (oneSource d R) W Y i j ∧ (rowTests W Y i j B ∨ cellTests W Y B)
       let contactCheck := fun d R m S V h => verification (oneSource d R) (allTests d R) h m S V
       let contactMake := fun d R m S V h => construction (oneSource d R) (allTests d R) h m S V
       let contactDecide := fun d R m S V h => decision (oneSource d R) (allTests d R) h m S V
       let contactBase := fun d R =>
         basic d R (oneSource d R) ∧ (∀ F, oneSource d R F → binary d R F) ∧
         (∀ F, oneSource d R F → sparse d R F) ∧ readsParents d R (oneSource d R) (allTests d R)
       let atScale := fun t L P H => ∃ B, generated L B ∧ works t P (byDepth H) B
       let passesTo := fun t L H K => ∀ P, atScale t L P H → atScale t L P K
       let contactSame := fun t L =>
         ∀ P, atScale t L P contactMake ↔ atScale t L P contactCheck
       let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
       let contactSize := fun t R n r =>
         ∃ d, rpow_at Q e o t n d ∧ width t (injects (contactRecords d R)) r
       let exceeds := fun t R (B : X → X → X → Prop) =>
         ∃ n d p j, rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
           IntrinsicSum Q n e j ∧ contactSize t R n j ∧
           legal d R d R identityTask ∧ contactCheck d R d R identityTask e ∧
           ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h →
             ro_less Q e o k p ∧ ¬ contactMake d R d R identityTask k ∧
               ¬ contactDecide d R d R identityTask k
       let productTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
         ∃ W j, Contact.A Q e j ∧ takes d R (oneSource d R) W ∧
           takes d R (oneSource d R) (fun F => flip (W F)) ∧
           ∀ F, oneSource d R F → (diag (W F) e j ↔ B F) ∧ (diag (flip (W F)) e j ↔ B F)
       let productCheck := fun d R m S V h => verification (oneSource d R) (productTests d R) h m S V
       let productMake := fun d R m S V h => construction (oneSource d R) (productTests d R) h m S V
       let productDecide := fun d R m S V h => decision (oneSource d R) (productTests d R) h m S V
       let triangle := fun x y z => Q x y ∧ Q x z ∧ Q y z ∧
         ¬ SameRow Q x y ∧ ¬ SameRow Q x z ∧ ¬ SameRow Q y z
       let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
       let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
         ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
       let observes := fun d R (J : (X → X → Prop) → X → X → Prop) i j
           (B : ((X → X → Prop) → Prop) → Prop) =>
         ∀ F T, appears d R F T → (J T i j ↔ B F)
       let sourceTests := fun t d R B =>
         ∃ h j, rc_count Q e o h ∧ Contact.A Q e j ∧ observes d R (atStage t h) e j B
       let reading := fun t d R i B =>
         ∃ j, Contact.A Q e j ∧ observes d R (atStage t i) e j B
       let downward := fun t d R h V =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
           (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → reading t d R i B →
             P i Y → P i Z →
             (∀ F, oneSource d R F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
             P j W) → P h V
       let returnsFrom := fun t d R h L =>
         ∃ V, downward t d R h V ∧ ∀ F, oneSource d R F → agreeable L F (V F)
       let labelsHere := fun d R L =>
         ∀ F, oneSource d R F → ∃ T, ∀ G, oneSource d R G → sameOn d R F G → agreeable L G T
       let settles := fun d R (J : (X → X → Prop) → X → X → Prop) i j =>
         ∀ U V, named U → named V → (J U i j ↔ J V i j) → (level d R U ↔ level d R V)
       let sourceCheck := fun t d R m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) h =>
         ∀ T, level m S T → returnsFrom t d R h (markedBit (fun F => V F T))
       let sourceMake := fun t d R m S V h => returnsFrom t d R h (candidate m S V)
       let sourceDecide := fun t d R m S V h => returnsFrom t d R h (markedBit (fun F => finds m S (V F)))
       let poolTerm := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           P (raw d R) → (∀ S, named S → P (fun _ => S)) →
           (∀ U, P U → P (fun F => flip (U F))) →
           (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
       let poolImage := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         (∃ lift, (∀ A, level d R A → SameViews Q (lift A)) ∧
           (∀ A B, level d R A → level d R B → equal (lift A) (lift B) → equal A B) ∧
           ∀ F, equal (W F) (stream d R lift F)) ∧
         ∀ i j, ∃ x y, ∀ F, W F i j ↔ raw d R F x y
       let onlySingle := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ F i j, W F i j → sparse d R F ∧ finds d R F
       let fixedLive := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
         ∃ S, SameViews Q S ∧ ∀ F, equal (W F) S
       let poolForm := fun d R W => fixedLive W ∨ poolImage d R W ∨ onlySingle d R W
       let rightRow := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
         ∀ F i j, W F i j → ∃ k, Q i k
       let poolTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ W i j, poolTerm d R W ∧ ∀ F, binary d R F → (W F i j ↔ B F)
       let splits := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         (B off ∨ ¬ B off) ∧
         ((∃ A, level d R A ∧ ∀ F, binary d R F → ¬ F A → (B off ↔ B F)) ∨
           ∀ F, binary d R F → ¬ sparse d R F → (B off ↔ B F))
       let guards := fun d R (C : ((X → X → Prop) → Prop) → Prop) h
           (V : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧ indexed k H ∧
           ((¬ ro_less Q e o h k ∧ ∀ F, C F → (∀ A, H A → ¬ F A) → equal (V off) (V F)) ∨
             (ro_less Q e o k h ∧ ∀ F, C F → (∀ A, H A → ¬ F A) →
               ¬ sparse d R F → equal (V off) (V F)))
       let poolBound := fun d R (C : ((X → X → Prop) → Prop) → Prop) h =>
         ¬ ro_less Q e o h d ∨ ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧
           rc_count Q e o k ∧ indexed k H ∧ ro_less Q e o k h ∧
           ∀ F, C F → (∀ A, H A → ¬ F A) → sparse d R F
       let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
       let bothChildren := fun m R F => raw m R (siblings F)
       let childTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ m W i j, IntrinsicSum Q d d m ∧ poolTerm m R W ∧
           ∀ F, binary d R F → (W (siblings F) i j ↔ B F)
       let parentCheck := fun d R m S V h => verification (oneSource d R) (poolTests d R) h m S V
       let parentMake := fun d R m S V h => construction (oneSource d R) (poolTests d R) h m S V
       let parentDecide := fun d R m S V h => decision (oneSource d R) (poolTests d R) h m S V
       let childCheck := fun d R m S V h => verification (oneSource d R) (childTests d R) h m S V
       let childMake := fun d R m S V h => construction (oneSource d R) (childTests d R) h m S V
       let childDecide := fun d R m S V h => decision (oneSource d R) (childTests d R) h m S V
       let mergedTables := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
       let memberSquare := fun T i j => ∃ U, SameViews Q U ∧ contact U T ∧ square U i j
       let respectsPools := fun H : (X → X → Prop) → X → X → Prop =>
         (∀ U, SameViews Q U → equal (H U) (square U)) ∧
         ∀ F, (∀ U, F U → SameViews Q U) → ∀ T, equal T (mergedTables F) →
           ∀ i j, H T i j ↔ ∃ U, F U ∧ H U i j
       let lowerMarks := fun (F : (X → X → Prop) → Prop) A => ∃ U, root A U ∧ F U
       let invariantMarks := fun m R (F : (X → X → Prop) → Prop) A =>
         ∀ U, level m R U → (F U ↔ F (ReadThrough Q U A))
       let memberSteps := fun (H : (X → X → Prop) → X → X → Prop) n J =>
         ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun T => T)) →
           (∀ i j K, rc_count Q e o i → IntrinsicSum Q i e j → P i K → P j (fun T => K (H T))) →
           P n J
       let sameKind := fun i j => Origin Q i ↔ Origin Q j
       let fixedSide := fun B : X → X → Prop =>
         (∀ i j, SameRow Q i j → ∀ k, B i k ↔ B j k) ∧ (∀ i j, ¬ move B i j) ∧
         ∀ i j k, Origin Q i → sameKind j k → (B i j ↔ B i k)
       let blocked := fun B => fixedSide B ∧ fixedSide (flip B) ∧ ∀ i j, B i j ∨ ¬ B i j
       let flat := fun S : X → X → Prop =>
         (∀ i j k l, sameKind i k → sameKind j l → (S i j ↔ S k l)) ∧ ∀ i j, S i j ∨ ¬ S i j
       let batch := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
         (∀ F, C F → ¬ finds d R F) ∨ (∀ F, C F → finds d R F ∧ ¬ sparse d R F)
       let steady := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
         ∀ C, batch d R C → ∃ S, (blocked S ∨ flat S) ∧ ∀ F, C F → equal (W F) S
       let matchForm := fun d R W => fixedLive W ∨ poolImage d R W ∨ steady d R W
       let kindBit := fun I : X → Prop =>
         (∀ i j, sameKind i j → (I i ↔ I j)) ∧ ∀ i, I i ∨ ¬ I i
       let matchTerm := fun d R W =>
         ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           P (raw d R) → (∀ S, named S → P (fun _ => S)) →
           P (fun _ => SameRow Q) → P (fun _ => Contact.A Q) →
           (∀ U, P U → P (fun F => flip (U F))) →
           (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
       let matchTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ m W i j, IntrinsicSum Q d d m ∧ matchTerm m R W ∧
           ∀ F, binary d R F → (W (siblings F) i j ↔ B F)
       let splitTests := fun d R (C : ((X → X → Prop) → Prop) → Prop)
           (J : (((X → X → Prop) → Prop) → Prop) → Prop) =>
         ∀ B, J B → (∀ F, C F → finds d R F → B F) ∨
           (∀ F, C F → finds d R F → ¬ B F) ∨
           ∃ A, level d R A ∧ ∀ F, C F → finds d R F → (B F ↔ F A)
       let portion := fun b S (F : (X → X → Prop) → Prop) U => level b S U ∧ F U
       let matchCheck := fun d R m S V h => verification (oneSource d R) (matchTests d R) h m S V
       let matchMake := fun d R m S V h => construction (oneSource d R) (matchTests d R) h m S V
       let matchDecide := fun d R m S V h => decision (oneSource d R) (matchTests d R) h m S V
       let unseen := fun d R h L =>
         ∃ H k T, binary d R H ∧ rc_count Q e o k ∧ indexed k H ∧
           (∀ b, ro_less Q e o h b → ro_less Q e o k b) ∧
           ∀ A, level d R A → ¬ H A → agreeable L (point A) T
       let halves := fun d R b S T => ∀ A, (level d R A ↔ level b S A ∨ level b T A) ∧
         ¬ (level b S A ∧ level b T A)
       let twiceNext := fun B => combinedBudget (combinedBudget B oneBudget) (combinedBudget B oneBudget)
       let gate := fun i j => Q i j ∨ Links K i j
       let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
       let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
       let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
         ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
           (∀ i, SameRow Q i o → P i (fun U => U)) →
           (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
             P j (fun U => ReadThrough gate (A U) (A U))) → P h J
       let twinReading := fun d R i (B : ((X → X → Prop) → Prop) → Prop) =>
         ∃ m J x y, IntrinsicSum Q d d m ∧ twinSteps i J ∧
           ∀ F, oneSource d R F → (J (bothChildren m R F) x y ↔ B F)
       let twinTests := fun d R B => ∃ i, twinReading d R i B
       let twinDown := fun d R h V =>
         ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
           (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
           (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → twinReading d R i B →
             P i Y → P i Z →
             (∀ F, oneSource d R F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
             P j W) → P h V
       let twinRoute := fun d R h L =>
         ∃ V, twinDown d R h V ∧ ∀ F, oneSource d R F → agreeable L F (V F)
       let twinCheck := fun d R m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) h =>
         ∀ T, level m S T → twinRoute d R h (markedBit (fun F => V F T))
       let twinMake := fun d R m S V h => twinRoute d R h (candidate m S V)
       let twinDecide := fun d R m S V h => twinRoute d R h (markedBit (fun F => finds m S (V F)))
       let partMark := fun d R b F S => finds d R (portion b S F)
       let localTo := fun d R b A (B : ((X → X → Prop) → Prop) → Prop) =>
         ∀ F, oneSource d R F → B F → finds b A F
       let residue := fun b (H : (X → X → Prop) → Prop) (F : (X → X → Prop) → Prop) =>
         ∀ A, H A → ¬ finds b A F
       let throughStage := fun d R h B => ∃ i, within h i ∧ twinReading d R i B
       let stageCost := fun d R h k L => delivers (oneSource d R) (throughStage d R h) k L
       let stagedCheck := fun h d R m S V k => verification (oneSource d R) (throughStage d R h) k m S V
       let stagedMake := fun h d R m S V k => construction (oneSource d R) (throughStage d R h) k m S V
       let stagedDecide := fun h d R m S V k => decision (oneSource d R) (throughStage d R h) k m S V
       let allowedStage := fun t (C : X → X → Prop) d h =>
         (SameRow Q h o ∨ C d h) ∧ ∀ n, rpow_at Q e o t n d → within n h
       let usingStage := fun t C (H : X → X → (X → X → Prop) → X → (X → X → Prop) →
           (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → X → Prop) d R m S V k =>
         ∃ h, allowedStage t C d h ∧ H h d R m S V k
       let stageRoom := fun t C L =>
         ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d →
           ∃ k u j q h b, rc_count Q e o k ∧ rc_count Q e o u ∧ B n k u ∧
             allowedStage t C d h ∧ rpow_at Q e o t j q ∧ rpow_at Q e o t h b ∧
             IntrinsicSum Q j h n ∧ ¬ ro_less Q e o k q
       let stageSame := fun t C L => ∀ P,
         atScale t L P (usingStage t C stagedCheck) ↔ atScale t L P (usingStage t C stagedMake)
       let unitStage := fun t C (_ d : X) (U : X → X → Prop) (_ m : X) (S : X → X → Prop) V => usingStage t C stagedCheck d U m S V e
       let firstHalf := fun t d h => ∀ n j, rpow_at Q e o t n d → rc_count Q e o j →
         IntrinsicSum Q j h n → ¬ ro_less Q e o j h
       let everyStage := fun (_ _ : X) => Q e e
       let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
       let gateMatch := fun (B : X → X → Prop) i j z => (∀ k, B i k ↔ gate z k) ∧ B z j
       let gateStep := fun i j z => ∃ A B, represents A B ∧ gateMatch B i j z
       let gateWalk := fun h (W : X → X → X → Prop) =>
         ∀ P : X → (X → X → X → Prop) → Prop,
           (∀ k, SameRow Q k o → P k (fun i _ z => SameRow gate i z)) →
           (∀ k l (D : X → X → X → Prop), rc_count Q e o k → IntrinsicSum Q k e l → P k D →
             P l (fun i j z => ∃ x, gateStep i j x ∧ D x j z)) → P h W
       let endRows := fun d R (W : X → X → X → Prop) i j =>
         (∀ z, W i j z → ∃ A, level d R A ∧ atGate A z j) ∧
         (∀ A, level d R A → ∃ z, W i j z ∧ atGate A z j) ∧
         ∀ A U x y, W i j x → W i j y → atGate A x j → atGate U y j →
           (equal A U ↔ SameRow gate x y)
       let indexedGate := fun d (F : X → Prop) =>
         ∃ I : X → X → Prop,
           (∀ u, rc_count Q e o u → ro_less Q e o u d → ∃ x, I u x) ∧
           (∀ x, F x ↔ ∃ u, I u x) ∧
           ∀ u x, I u x → rc_count Q e o u ∧ ro_less Q e o u d ∧
             ∀ v y, I v y → (SameRow Q u v ↔ SameRow gate x y)
       let gateNames := fun (W : X → X → X → Prop) i j (T : X → X → Prop) =>
         ∃ z, W i j z ∧ ∀ x y, T x y ↔ gate z x
       let rawSlots := fun k (H : X → X → X → Prop) =>
         (∀ u, rc_count Q e o u → ro_less Q e o u k → ∃ x y, H u x y) ∧
         ∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
           ∀ A, atGate A x y → atGate A z l
       let rawHit := fun k (H : X → X → X → Prop) (B : X → X → Prop) =>
         ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y
       let quietAt := fun k H (J : (X → X → Prop) → X → X → Prop) i j =>
         ∀ A B, represents A B → ¬ rawHit k H B → ¬ J B i j
       let rawAgreement := fun k (H : X → X → X → Prop) (B T : X → X → Prop) =>
         ∀ u x y, rc_count Q e o u → ro_less Q e o u k → H u x y → (B x y ↔ T x y)
       let fixesCell := fun k H (J : (X → X → Prop) → X → X → Prop) i j B =>
         ∀ S T, represents S T → rawAgreement k H B T → (J B i j ↔ J T i j)
       let repBlank := fun (_ _ : X) => ¬ Q e e
       (∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          (∀ U, level c Q U → level b Q (ReadThrough Q U U) ∧
            (lastBit lift U ∨ ¬ lastBit lift U)) ∧
          ∀ U V, level c Q U → level c Q V →
            (equal U V ↔ equal (ReadThrough Q U U) (ReadThrough Q V V) ∧
              (lastBit lift U ↔ lastBit lift V))) ∧
       (∀ d, rc_count Q e o d → ∀ S, indexed d S →
          (∀ A U, S A → S U → equal A U ∨ ¬ equal A U) →
          ∀ B : (X → X → Prop) → ((X → X → Prop) → X → X → Prop) → Prop,
            (∀ A, S A → ∃ H, B A H) →
            (∀ A U H, S A → S U → equal A U → B A H → B U H) →
            (∀ A H (J : (X → X → Prop) → X → X → Prop), S A → B A H →
              (∀ T, equal (H T) (J T)) → B A J) →
            ∃ get : (X → X → Prop) → (X → X → Prop) → X → X → Prop,
              (∀ A, S A → B A (get A)) ∧
              ∀ A U, S A → S U → equal A U → ∀ T, equal (get A T) (get U T)) ∧
       (∀ name, tags name → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
          (∀ U, level c Q U → level b Q (ReadThrough Q U U) ∧
            (mark name U ∨ ¬ mark name U)) ∧
          ∀ A, level b Q A → ∀ p : Prop, (p ∨ ¬ p) →
            level c Q (name A p) ∧ ∀ U, level c Q U →
              (equal (name A p) U ↔ equal A (ReadThrough Q U U) ∧ (p ↔ mark name U))) ∧
       (∀ name, tags name → ∀ b c a v z, rc_count Q e o c → IntrinsicSum Q c c v →
          rc_count Q e o a → IntrinsicSum Q a a z →
          ∀ pack left right, rectangle b c a pack left right →
            rectangle b v z (fun U V => name (pack U (square V)) (mark name V))
              (fun W => left (square W)) (fun W => name (right (square W)) (mark name W))) ∧
       (∀ t i b j c h a, IntrinsicSum Q e e t → rpow_at Q e o t i b → rpow_at Q e o t j c →
          IntrinsicSum Q i j h → rpow_at Q e o t h a →
            am_mul Q e o b c a ∧ ∃ pack left right, rectangle b c a pack left right ∧
              ∀ W, level a Q W → level c (left W) W) ∧
       (∀ b c a pack left right, rectangle b c a pack left right →
          (∀ U V A B, level b Q U → level c Q V → level b Q A → level c Q B →
            (equal (pack U V) (pack A B) ↔ equal U A ∧ equal V B)) ∧
          ∀ W Z, level a Q W → level a Q Z →
            (equal W Z ↔ equal (left W) (left Z) ∧ equal (right W) (right Z))) ∧
       (∀ d R m S V, legal d R m S V →
          ∀ b Y, fits d R b Y → visible d R Y → ∀ A, level b Q A →
            legal d R m S (restricted V Y A) ∧
            ∀ F, binary d R F →
              (finds m S (restricted V Y A F) ↔ equal A (Y F) ∧ finds m S (V F))) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → (∃ U, level m S U) →
          ∀ pick, rule m pick → ∀ V, legal d R m S V →
            ∀ t i b, IntrinsicSum Q e e t → rpow_at Q e o t i b →
              (hitsWithin d R m S V b ↔ via d R m S V b)) ∧
       (∀ d R, resolves d R → ∀ m S, (∃ U, level m S U) →
          ∀ b c Y Z, fits d R b Y → visible d R Y → fits d R c Z → visible d R Z →
          ∀ V, together d R m S V Y Z → ∀ A, level b Q A →
            shared d R m S (restricted V Y A) Z) ∧
       (∀ t i b, IntrinsicSum Q e e t → rpow_at Q e o t i b →
          ∀ d R m S V, legal d R m S V →
          ∀ (Y : (((X → X → Prop) → Prop) → X → X → Prop)) c,
            (∀ A, level b Q A → coversAt d R m S (restricted V Y A) c) →
            ∃ H : (X → X → Prop) → (X → X → Prop) → X → X → Prop,
              (∀ A, level b Q A → listing d R m S (restricted V Y A) c (H A)) ∧
              ∀ A U, level b Q A → level b Q U → equal A U → ∀ T, equal (H A T) (H U T)) ∧
       (∀ t i b, IntrinsicSum Q e e t → rpow_at Q e o t i b →
          ∀ d R m S V, legal d R m S V →
            ∀ Y, fits d R b Y → visible d R Y →
            ∀ c pick, rule c pick →
              (∀ A, level b Q A → coversAt d R m S (restricted V Y A) c) →
                after d R m S V Y c) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → (∃ U, level m S U) →
          ∀ pick, rule m pick → ∀ V, legal d R m S V →
            ∀ t i b j c, IntrinsicSum Q e e t → rpow_at Q e o t i b → rpow_at Q e o t j c →
              ∀ Y, fits d R b Y → visible d R Y →
                (after d R m S V Y c ↔ perValue d R m S V b Y c)) ∧
       (∀ b c a pack left right, rectangle b c a pack left right →
          ∀ d R m S V, joint d R m S V b c ↔ via d R m S V a) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → (∃ U, level m S U) →
          ∀ pick, rule m pick → ∀ V, legal d R m S V →
          ∀ t i b j c h a, IntrinsicSum Q e e t → rpow_at Q e o t i b → rpow_at Q e o t j c →
          IntrinsicSum Q i j h → rpow_at Q e o t h a →
              (joint d R m S V b c ↔ hitsWithin d R m S V a) ∧
              (hitsWithin d R m S V a ↔
                ∃ Y, fits d R b Y ∧ visible d R Y ∧ perValue d R m S V b Y c)) ∧
       (∀ b c, rc_count Q e o b → rc_count Q e o c → ¬ ro_less Q e o c b →
          indexed b (level b Q) → indexed c (level c Q) →
          ∀ d R Y, fits d R b Y →
            ∃ Z, fits d R c Z ∧ derives d R Y Z ∧ derives d R Z Y) ∧
       (∀ B : X → Prop, (∀ k, rc_count Q e o k → B k ∨ ¬ B k) →
          (∀ k h, rc_count Q e o k → rc_count Q e o h → ¬ ro_less Q e o h k → B k → B h) →
          ∀ m, rc_count Q e o m → B m →
            ∃ l, rc_count Q e o l ∧ ¬ ro_less Q e o m l ∧
              (∀ k, rc_count Q e o k → (B k ↔ ¬ ro_less Q e o k l)) ∧
              ∀ r, rc_count Q e o r → (∀ k, rc_count Q e o k → (B k ↔ ¬ ro_less Q e o k r)) →
                SameRow Q l r) ∧
       (∀ m S, rc_count Q e o m → indexed m (level m S) → ∀ H, binary m S H →
          ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o m k ∧
            indexed k (fun A => level m S A ∧ H A)) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → clear m S (hits d R m S V)) ∧
       (∀ t i b j c, IntrinsicSum Q e e t → rpow_at Q e o t i b → rpow_at Q e o t j c →
          ∀ d R m S V, serial d R m S V b c ↔ via d R m S V b ∧ via d R m S V c) ∧
       (∀ m S k, rc_count Q e o k → ∀ T, indexed k T → (∀ A, T A → level m S A) →
          binary m S (represented T) ∧ indexed k (fun A => level m S A ∧ represented T A)) ∧
       (∀ m S, rc_count Q e o m → indexed m (level m S) → ∀ b, rc_count Q e o b →
          clear m S (fun H => boundedSet m S H b)) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → rc_count Q e o m →
          indexed m (level m S) → resolves m S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
            ∀ b, rc_count Q e o b →
              (hitsWithin d R m S V b ↔ ∃ H, binary m S H ∧ hits d R m S V H ∧ boundedSet m S H b) ∧
              (hitsWithin d R m S V b ∨ ¬ hitsWithin d R m S V b)) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → rc_count Q e o m →
          indexed m (level m S) → resolves m S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
            ∃ l, minimum d R m S V l ∧ ¬ ro_less Q e o m l ∧
              (∃ T, (∀ A, T A → level m S A) ∧ indexed l T ∧
                ∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
              ∀ r, minimum d R m S V r → SameRow Q l r) ∧
       (∀ t l d z, IntrinsicSum Q e e t → rc_count Q e o l → rpow_at Q e o t d z →
          ¬ ro_less Q e o z l →
          ∃ r, depth t l r ∧ ¬ ro_less Q e o d r ∧ ∀ q, depth t l q → SameRow Q r q) ∧
       (∀ d R m S V Y, after d R m S V Y e ↔ shared d R m S V Y) ∧
       (∀ t b c, IntrinsicSum Q e e t → rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R Y, fits d R c Y → visible d R Y →
            ∃ Z, fits d R t Z ∧ visible d R Z ∧
              (∀ F G, binary d R F → binary d R G →
                (equal (Y F) (Y G) ↔ equal (across Y F) (across Y G) ∧ equal (Z F) (Z G))) ∧
              ∀ m S V, shared d R m S V Y → together d R m S V (across Y) Z) ∧
       (∀ t b z, IntrinsicSum Q e e t → rc_count Q e o b → IntrinsicSum Q b b z →
          ∀ d R Y, archive d R z Y →
            ¬ after d R z Q (pinned Y) (across Y) e ∧
            after d R z Q (pinned Y) (across Y) t ∧
            after d R z Q (withUnit Y) (across Y) e) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → (∃ U, level m S U) →
          ∀ pick, rule m pick → ∀ V, legal d R m S V →
            ∀ t l r, IntrinsicSum Q e e t → minimum d R m S V l → depth t l r →
              interfaces t d R m S V r) ∧
       (∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
          ∀ R, SameViews Q R → ∃ Y, archive d R b Y) ∧
       (∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
            (∃ A, level m S A) ∧ ∀ V, legal d R m S V →
              ∃ l r, measured t d R m S V l r ∧
                ¬ ro_less Q e o m l ∧ ¬ ro_less Q e o z l ∧
                ¬ ro_less Q e o a r ∧ ¬ ro_less Q e o d r ∧
                ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧ indexed l T ∧
                  ∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
       (∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
            ∀ V, legal d R m S V → ∀ h l, rpow_at Q e o t h l → minimum d R m S V l →
              interfaces t d R m S V h) ∧
       (∀ t n d m z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → rpow_at Q e o t d z → ∀ R, SameViews Q R →
            legal d R m R (exclusions d R) ∧ minimum d R m R (exclusions d R) d ∧
              interfaces t d R m R (exclusions d R) n) ∧
       (∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∀ d R m S V, legal d R m S V →
            (suppliedVia d R m S V b ↔ ¬ SameRow Q h o ∨ constantAnswer d R m S V)) ∧
       (∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ V, legal d R z Q V → interfaces t d R z Q V d →
            ∀ h b, rpow_at Q e o t h b →
              (transfers t d R b ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧ rc_count Q e o e ∧
          (∀ i j, rc_count Q e o i → rc_count Q e o j → ∃ b c h a,
            rpow_at Q e o t i b ∧ rpow_at Q e o t j c ∧
            IntrinsicSum Q i j h ∧ rpow_at Q e o t h a ∧ am_mul Q e o b c a ∧
            ∃ pack left right, rectangle b c a pack left right ∧
              ∀ W, level a Q W → level c (left W) W) ∧
          ∀ n, rc_count Q e o n → ∃ d m z, rpow_at Q e o t n d ∧
            IntrinsicSum Q d d m ∧ rpow_at Q e o t d z ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (legal d R m R (exclusions d R) ∧ suppliedVia d R m R (exclusions d R) t ∧
                minimum d R m R (exclusions d R) d ∧ interfaces t d R m R (exclusions d R) n) ∧
              (∃ Y, archive d R z Y ∧ legal d R z Q (pinned Y) ∧
                suppliedVia d R z Q (pinned Y) t ∧ minimum d R z Q (pinned Y) z ∧
                interfaces t d R z Q (pinned Y) d ∧
                ¬ after d R z Q (pinned Y) (across Y) e ∧
                after d R z Q (pinned Y) (across Y) t ∧
                after d R z Q (withUnit Y) (across Y) e) ∧
              (∀ h, rc_count Q e o h → ∃ b, rpow_at Q e o t h b ∧
                (transfers t d R b ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d)) ∧
              ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ ∀ S, SameViews Q S →
              (∃ A, level m S A) ∧ ∀ V, legal d R m S V →
                (∀ h b, rpow_at Q e o t h b →
                  (suppliedVia d R m S V b ↔ ¬ SameRow Q h o ∨ constantAnswer d R m S V)) ∧
                ∃ l r, measured t d R m S V l r ∧
                  ¬ ro_less Q e o m l ∧ ¬ ro_less Q e o z l ∧
                  ¬ ro_less Q e o a r ∧ ¬ ro_less Q e o d r ∧
                  ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧ indexed l T ∧
                    ∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
       (∀ i j k r s, rc_count Q e o i → rc_count Q e o j → rc_count Q e o k →
          IntrinsicSum Q i j r → IntrinsicSum Q i k s →
          (ro_less Q e o k j ↔ ro_less Q e o s r)) ∧
       (∀ b c a pack left right, rectangle b c a pack left right →
          ∀ d R m S V Y, fits d R a Y → visible d R Y → shared d R m S V Y →
            (fits d R b (fun F => left (Y F)) ∧ visible d R (fun F => left (Y F))) ∧
            (fits d R c (fun F => right (Y F)) ∧ visible d R (fun F => right (Y F))) ∧
            together d R m S V (fun F => left (Y F)) (fun F => right (Y F))) ∧
       (∀ t i b j c r, IntrinsicSum Q e e t → rpow_at Q e o t i b →
          rpow_at Q e o t j c → IntrinsicSum Q i j r →
          ∀ d R m S V, interfaces t d R m S V r → ∀ Y, fits d R b Y → visible d R Y →
            after d R m S V Y c → loss t d R m S V Y j) ∧
       (∀ t r a, IntrinsicSum Q e e t → rpow_at Q e o t r a →
          ∀ d R m S V, interfaces t d R m S V r → ∀ Y,
            fits d R a Y → visible d R Y → shared d R m S V Y →
              (after d R m S V (across Y) e ↔ SameRow Q r o) ∧
              after d R m S V (across Y) t) ∧
       (∀ t d R m S V r, IntrinsicSum Q e e t → rc_count Q e o r →
          interfaces t d R m S V r → optimalCuts t d R m S V r) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ n, rc_count Q e o n →
          ∃ d m z, rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧ rpow_at Q e o t d z ∧
            level d Q Q ∧ ∀ R, SameViews Q R →
              (legal d R m R (exclusions d R) ∧ optimalCuts t d R m R (exclusions d R) n) ∧
              (∃ Y, archive d R z Y ∧ legal d R z Q (pinned Y) ∧
                optimalCuts t d R z Q (pinned Y) d) ∧
              ∀ a, rc_count Q e o a → ∃ u, rpow_at Q e o t a u ∧ ∀ S, SameViews Q S →
                (∃ A, level u S A) ∧ ∀ V, legal d R u S V →
                  ∃ l r, measured t d R u S V l r ∧ optimalCuts t d R u S V r) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → rc_count Q e o m →
          indexed m (level m S) → resolves m S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → ∀ b,
          ∀ choose, rule b choose → ∀ Y, fits d R b Y → visible d R Y →
          ∀ c, rc_count Q e o c →
            (perValue d R m S V b Y c ∨ ¬ perValue d R m S V b Y c)) ∧
       (∀ b c a pack left right, rectangle b c a pack left right →
          ∀ d R m S V l Y Z, fits d R l Z → after d R l Q (pinned Z) Y b →
            after d R m S V Z c → after d R m S V Y a) ∧
       (∀ t b c, IntrinsicSum Q e e t → rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R Y, fits d R c Y → visible d R Y →
            fits d R b (squareOf Y) ∧ visible d R (squareOf Y) ∧
            after d R c Q (pinned Y) (squareOf Y) t ∧
            ∀ m S V a, (after d R m S V (across Y) a ↔ after d R m S V (squareOf Y) a) ∧
              (after d R m S V (squareOf Y) a → after d R m S V Y a)) ∧
       (∀ t d R m S V r, IntrinsicSum Q e e t → rc_count Q e o r →
          interfaces t d R m S V r → ∀ i b, rpow_at Q e o t i b →
          ∀ Y, fits d R b Y → visible d R Y →
          (∀ c, rc_count Q e o c → perValue d R m S V b Y c ∨ ¬ perValue d R m S V b Y c) →
            ∃ j, remaining t d R m S V Y j ∧ ¬ ro_less Q e o r j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ R, SameViews Q R →
          ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
            ∃ l r, measured t d R m S V l r ∧ ∀ Y, available t d R Y →
              ∃ j, remaining t d R m S V Y j ∧ ¬ ro_less Q e o r j) ∧
       (∀ t j m, IntrinsicSum Q e e t → rpow_at Q e o t j m →
          ∀ d R Z, fits d R m Z → visible d R Z →
            legal d R m Q (pinned Z) ∧ after d R m Q (pinned Z) Z e) ∧
       (∀ t i b, IntrinsicSum Q e e t → rpow_at Q e o t i b →
          ∀ d R Y j m, rpow_at Q e o t j m → ∀ Z, fits d R m Z → visible d R Z →
            (replaces t d R Y Z i ↔ after d R m Q (pinned Z) Y b)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R m S V Y Z W i j h,
          rc_count Q e o j → IntrinsicSum Q i j h →
          offsets t d R m S V Y Z i → offsets t d R m S V Z W j →
            offsets t d R m S V Y W h) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R Y Z i,
          (chain (replaces t d R) Y Z i ↔ rc_count Q e o i ∧ replaces t d R Y Z i) ∧
          ∀ m S V, (chain (offsets t d R m S V) Y Z i ↔
            rc_count Q e o i ∧ offsets t d R m S V Y Z i)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R m S V Y, available t d R Y →
          ∀ i b, rpow_at Q e o t i b → after d R m S V Y b →
            reaches t d R m S V Y (replaces t d R) i) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R m S V Y, available t d R Y →
          ∀ a, rpow_at Q e o t a m → SameViews Q S → legal d R m S V →
          ∀ i b, rpow_at Q e o t i b →
            (reaches t d R m S V Y (offsets t d R m S V) i ↔ after d R m S V Y b) ∧
            (reaches t d R m S V Y (replaces t d R) i ↔ after d R m S V Y b)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R m S V Y, available t d R Y →
          ∀ a, rpow_at Q e o t a m → SameViews Q S → legal d R m S V →
          ∀ j, remaining t d R m S V Y j → outcome t d R m S V Y j) ∧
       (∀ t b c, IntrinsicSum Q e e t → rc_count Q e o b → IntrinsicSum Q b b c →
          ∀ d R Y, fits d R c Y → visible d R Y → ∀ m S V i j,
            remaining t d R m S V Y i → remaining t d R m S V (squareOf Y) j →
              remaining t d R m S V (across Y) j ∧
                (SameRow Q i j ∨ IntrinsicSum Q i e j)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R m S V r, rc_count Q e o r →
          interfaces t d R m S V r →
            available t d R (fun _ => Q) ∧ remaining t d R m S V (fun _ => Q) r) ∧
       (∀ t d z, IntrinsicSum Q e e t → rpow_at Q e o t d z →
          ∀ R M, archive d R z M → ∀ Y j, remaining t d R z Q (pinned M) Y j →
          ∀ i b, rpow_at Q e o t i b →
            (universalAt t d R Y b ↔ SameRow Q i o ∨ ¬ ro_less Q e o i j)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ n, rc_count Q e o n →
          ∃ d z, rpow_at Q e o t n d ∧ rpow_at Q e o t d z ∧ level d Q Q ∧
            ∀ R, SameViews Q R →
              (∃ M, archive d R z M ∧ legal d R z Q (pinned M) ∧
                outcome t d R z Q (pinned M) (fun _ => Q) d ∧
                ∀ Y, available t d R Y → ∃ j, outcome t d R z Q (pinned M) Y j ∧
                  ∀ i b, rpow_at Q e o t i b →
                    (universalAt t d R Y b ↔ SameRow Q i o ∨ ¬ ro_less Q e o i j)) ∧
              ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ ∀ S, SameViews Q S →
                (∃ U, level m S U) ∧ ∀ V, legal d R m S V → ∃ l r,
                  measured t d R m S V l r ∧ outcome t d R m S V (fun _ => Q) r ∧
                  (∀ Y, available t d R Y → ∃ j,
                    outcome t d R m S V Y j ∧ ¬ ro_less Q e o r j) ∧
                  ∀ k, rc_count Q e o k → ∃ b c, rpow_at Q e o t k b ∧ IntrinsicSum Q b b c ∧
                    ∀ Y, fits d R c Y → visible d R Y → ∃ i j,
                      outcome t d R m S V Y i ∧ outcome t d R m S V (squareOf Y) j ∧
                      remaining t d R m S V (across Y) j ∧
                        (SameRow Q i j ∨ IntrinsicSum Q i e j)) ∧
       (∀ k h C L Y, flexible k h C L Y →
          ∀ (D : ((X → X → Prop) → Prop) → Prop)
              (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)),
            (∀ F, D F → C F) → (∀ A, L A → S A) → flexible k h D S Y) ∧
       (∀ k h C L Y, flexible k h C L Y →
          ∀ l j W, flexible l j C L W →
          ∀ get : (X → X → Prop) → (X → X → Prop) → X → X → Prop,
            (∀ A B U V, equal A B → equal U V → equal (get A U) (get B V)) →
            ∀ x y, IntrinsicSum Q k l x → IntrinsicSum Q h j y →
              flexible x y C L (fun F => get (Y F) (W F))) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ h b, rpow_at Q e o t h b →
          ∀ W, fits d R b W → visible d R W →
            ∃ k Y, IntrinsicSum Q h p k ∧ pathAt d R k h Y ∧ agrees d R Y W) ∧
       (∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
          ∀ d R m S V Y k W, pathAt d R k h W → together d R m S V Y W →
            ∃ Z, pathAt d R k h Z ∧ fits d R b Z ∧ visible d R Z ∧ together d R m S V Y Z) ∧
       (∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ m S, (∃ A, level m S A) → ∀ V, legal d R m S V →
            ∀ b Y, fits d R b Y → visible d R Y →
              ∀ h c k, rpow_at Q e o t h c → IntrinsicSum Q h p k →
                (perValue d R m S V b Y c ↔
                  ∀ A, level b Q A → solvesAt d R m S k h (restricted V Y A))) ∧
       (∀ b c a pack left right, rectangle b c a pack left right →
          ∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → ∀ Y Z, fits d R b Y → visible d R Y →
            fits d R c Z → visible d R Z → together d R m S V Y Z →
            ∃ get, coherent get ∧ serves d R m S V (fun F => get (pack (Y F) (Z F)))) ∧
       (∀ b c a pack left right, rectangle b c a pack left right →
          ∀ get, coherent get → ∃ H, respects H ∧
            ∀ A B, level b Q A → level c Q B → equal (H A B) (get (pack A B))) ∧
       (∀ d R m S V, legal d R m S V → ∀ W U, serves d R m S V W →
          agrees d R W U → serves d R m S V U) ∧
       (∀ d R m S V, legal d R m S V → ∀ Y k h W, pathAt d R k h W →
          ∀ H, respects H → serves d R m S V (fun F => H (Y F) (W F)) →
          ∀ l q T, pathAt d R l q T → agrees d R T Y → ∀ x y,
            IntrinsicSum Q l k x → IntrinsicSum Q q h y → solvesAt d R m S x y V) ∧
       (∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
          ∀ V, legal d R m S V → ∀ i b Y, rpow_at Q e o t i b → fits d R b Y → visible d R Y →
          ∀ h c W, rpow_at Q e o t h c → fits d R c W → visible d R W →
            (together d R m S V Y W ↔ directAnswer d R m S V Y W)) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ m S V, legal d R m S V →
          ∀ b c s u, rpow_at Q e o t s u → ∀ pack left right,
            rectangle b c u pack left right → ∀ Y W, fits d R b Y → visible d R Y →
              fits d R c W → visible d R W → ∀ get, coherent get →
                serves d R m S V (fun F => get (pack (Y F) (W F))) →
                combined d R m S V Y W p s) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
          ∀ V, legal d R m S V → ∀ i b Y, rpow_at Q e o t i b → fits d R b Y → visible d R Y →
          ∀ k h c v s, rpow_at Q e o t h c → IntrinsicSum Q c c v → IntrinsicSum Q i h s →
            (follows d R m S V Y k h ↔ built d R m S V Y k h c v p s)) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ m S V Y h c k, rpow_at Q e o t h c → IntrinsicSum Q h p k →
            (after d R m S V Y c ↔ follows d R m S V Y k h) ∧
            ((∃ l, follows d R m S V Y l h) ↔ after d R m S V Y c)) ∧
       (∀ lift, orients lift → ∀ t n d p z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
          (∃ A, level m S A) → ∀ V, legal d R m S V → ∀ r, interfaces t d R m S V r →
          ∀ i b Y j, rpow_at Q e o t i b → fits d R b Y → visible d R Y →
            remaining t d R m S V Y j → ∀ k h c v s, rpow_at Q e o t h c →
              IntrinsicSum Q h p k → IntrinsicSum Q c c v → IntrinsicSum Q i h s →
              comparison d R m S V Y j b k h c v p s) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ n, rc_count Q e o n →
          ∃ d p z, rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            rpow_at Q e o t d z ∧ ∀ R, SameViews Q R →
              ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ ∀ S, SameViews Q S →
                (∃ U, level m S U) ∧ ∀ V, legal d R m S V → ∃ l r,
                  measured t d R m S V l r ∧ remaining t d R m S V (fun _ => Q) r ∧
                  ∀ i, rc_count Q e o i → ∃ b, rpow_at Q e o t i b ∧
                    ∀ Y, fits d R b Y → visible d R Y →
                      (∃ q T, IntrinsicSum Q i p q ∧ pathAt d R q i T ∧ agrees d R T Y) ∧
                      (∀ h c W, rpow_at Q e o t h c → fits d R c W → visible d R W →
                        (together d R m S V Y W ↔ directAnswer d R m S V Y W)) ∧
                      ∃ j, remaining t d R m S V Y j ∧ ¬ ro_less Q e o r j ∧
                        (∀ h, rc_count Q e o h → ∃ k c v s, rpow_at Q e o t h c ∧
                          IntrinsicSum Q h p k ∧ IntrinsicSum Q c c v ∧ IntrinsicSum Q i h s ∧
                          comparison d R m S V Y j b k h c v p s) ∧
                        ∃ k c v s x, rpow_at Q e o t j c ∧ IntrinsicSum Q j p k ∧
                          IntrinsicSum Q c c v ∧ IntrinsicSum Q i j s ∧ IntrinsicSum Q s p x ∧
                          built d R m S V Y k j c v p s ∧ ¬ ro_less Q e o s r ∧
                          solvesAt d R m S x s V) ∧
       (∀ t, IntrinsicSum Q e e t →
          ∃ choose : X → (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop,
            ∀ n d, rpow_at Q e o t n d → rule d (choose n)) ∧
       (∀ b m S, rc_count Q e o b → ∀ D, indexed b D →
          ∀ H : (X → X → Prop) → X → X → Prop,
            (∀ A B, D A → D B → equal A B → equal (H A) (H B)) →
            (∀ A, D A → level m S (H A)) →
            ∃ T, binary m S T ∧ (∀ B, T B → level m S B) ∧ (∀ A, D A → T (H A)) ∧
              ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T) ∧
       (∀ d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U B,
          legal d R m S V → level d R A → level m S U → level m S B →
          (∀ F, binary d R F → F A → V F U) →
          (∀ F, binary d R F → ¬ F A → V F B) →
          solvesAt d R m S e e V) ∧
       (∀ d R m S V, singleAt d R m S V → ∀ A, level d R A → ∀ U, level m S U →
          (upAt d R m S V A U ↔ V (fun _ => Q e e) U ∧ V (equal A) U) ∧
          (downAt d R m S V A U ↔ V (fun _ => ¬ Q e e) U ∧ V (fun B => ¬ equal A B) U)) ∧
       (∀ d R m S V, legal d R m S V → singleAt d R m S V → ∀ A, level d R A →
          binary m S (upAt d R m S V A) ∧ binary m S (downAt d R m S V A) ∧
            binary m S (side d R m S V A)) ∧
       (∀ d R m S V A B, equal A B →
            (∀ U, upAt d R m S V A U ↔ upAt d R m S V B U) ∧
            (∀ U, downAt d R m S V A U ↔ downAt d R m S V B U) ∧
            (∀ U, side d R m S V A U ↔ side d R m S V B U) ∧
            (doubleAt d R m S V A ↔ doubleAt d R m S V B)) ∧
       (∀ d R, SameViews Q R → ∀ take, rule d take → ∀ m S, SameViews Q S →
          ∀ pick, rule m pick → ∀ V, legal d R m S V → singleAt d R m S V →
            binary d R (doubleAt d R m S V) ∧
            (doubleAt d R m S V (take R (doubleAt d R m S V)) ∨ ¬ finds d R (doubleAt d R m S V))) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → singleAt d R m S V → ¬ finds d R (doubleAt d R m S V) →
          let H := chosen d R m S V pick
          (∀ A B, level d R A → level d R B → equal A B → equal (H A) (H B)) ∧
          (∀ A, level d R A → level m S (H A)) ∧
          ∀ F, binary d R F → finds m S (V F) → ∃ A, level d R A ∧ V F (H A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ take, rule d take → ∀ m S, SameViews Q S →
            ∀ pick, rule m pick → ∀ V, legal d R m S V → checksGiven d R m S e e V →
              (doubleAt d R m S V (take R (doubleAt d R m S V)) ∧ solvesAt d R m S e e V) ∨
              (¬ finds d R (doubleAt d R m S V) ∧ covered d R m S V (chosen d R m S V pick) ∧
                hitsWithin d R m S V d)) ∧
       (∀ d R m S V i j B,
            (room B i j → checksGiven d R m S i j V → checkIn d R m S V B) ∧
            (room B i j → solvesAt d R m S i j V → solveIn d R m S V B) ∧
            ((∀ k h, solvesAt d R m S k h V → ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j) →
              solveIn d R m S V B → room B i j)) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → ¬ SameRow Q n o →
          ∀ R, SameViews Q R → ∀ take, rule d take → ∀ m S, SameViews Q S →
            ∀ pick, rule m pick → ∀ V, legal d R m S V → checksGiven d R m S e e V →
              solvesAt d R m S p n V) ∧
       (∀ lift, orients lift → ∀ b d, rc_count Q e o b → IntrinsicSum Q b b d →
          ∃ g h, parentTests d Q b g ∧ parentTests b Q d h ∧
            ∀ F, binary b Q F → sameOn b Q (g (h F)) F) ∧
       (∀ b d g h, parentTests d Q b g → parentTests b Q d h →
          (∀ F, binary b Q F → sameOn b Q (g (h F)) F) →
          ∀ m S V, legal b Q m S V →
            let W := fun F => V (g F)
            legal d Q m S W ∧
            (∀ k q, checksGiven b Q m S k q V → checksGiven d Q m S k q W) ∧
            ∀ k q, solvesAt d Q m S k q W → solvesAt b Q m S k q V) ∧
       (∀ t n d p m z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → prices n d p m R → ∃ V, pattern d R z V) ∧
       (∀ lift, orients lift → ∀ b d, rc_count Q e o b → IntrinsicSum Q b b d →
          ∀ z V, pattern b Q z V →
            ∃ W, legal d Q z Q W ∧ checksGiven d Q z Q b e W ∧
              ∀ k h, solvesAt d Q z Q k h W → ¬ ro_less Q e o k b ∧ ¬ ro_less Q e o h b) ∧
       (∀ b d, SameRow Q b d → ∀ R k h,
          completeAt b R k h → completeAt d R k h) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R → ∀ B,
            (allAt t d R B ↔ room B d d)) ∧
       (∀ t n d p m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → prices n d p m R → ∀ choose, selects t choose →
          ∀ B, (fromOne t d R B → room B p n) ∧
            (¬ SameRow Q n o → room B p n → fromOne t d R B)) ∧
       (∀ (B : X → X → X → Prop) n b d, rc_count Q e o b → IntrinsicSum Q b b d →
          room (B n) b b → room (combinedBudget B B n) d d) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ B, accommodates t oneBudget B →
            (∀ n d, rpow_at Q e o t n d → fromOne t d Q (B n)) ∧
            (∀ n d p m, rpow_at Q e o t n d → rc_count Q e o p → IntrinsicSum Q p e d →
              IntrinsicSum Q d d m → prices n d p m Q → room (B n) p n) ∧
            ∀ n, rc_count Q e o n → room (B n) e e) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ B C, accommodates t oneBudget B → accommodates t B C →
            enough t (combinedBudget C C)) ∧
       (∀ t L, passesFamilies t L ↔ acrossLevels t L) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose → ∀ L,
          (passesFamilies t L ↔ completeScale t L) ∧
          (completeScale t L ↔ allFamilies t L) ∧
          (passesFamilies t L ↔ ∃ B C, generated L B ∧ generated L C ∧
            accommodates t oneBudget B ∧ accommodates t B C)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          (∀ B, generated small B → ∃ c, rc_count Q e o c ∧
            (∀ n k h, B n k h → SameRow Q h c) ∧
            ∃ n d p m, IntrinsicSum Q c e n ∧ rpow_at Q e o t n d ∧
              rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
              legal d Q m Q (exclusions d Q) ∧ checksGiven d Q m Q e e (exclusions d Q) ∧
              ¬ solveIn d Q m Q (exclusions d Q) (B n)) ∧ ¬ passesFamilies t small) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose → ∀ L,
          (completeScale t L → ∃ B, generated L B ∧
            ∀ P, works t P solveIn B ∧ works t P checkIn B) ∧
          (sameFamilies t L ↔ passesFamilies t L) ∧ (sameFamilies t L ↔ completeScale t L)) ∧
       (∃ t choose, IntrinsicSum Q e e t ∧ selects t choose ∧ rates t ∧
          (∀ n, rc_count Q e o n → ∃ d p m, rpow_at Q e o t n d ∧
            rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
            ∀ R, SameViews Q R → prices n d p m R ∧
              (∀ B, ¬ SameRow Q n o → (fromOne t d R B ↔ room B p n)) ∧
              (∀ B, allAt t d R B ↔ room B d d) ∧
              ∀ a l, rpow_at Q e o t a l → ∀ S, SameViews Q S → ∀ V, legal d R l S V →
                checksGiven d R l S e e V →
                  (doubleAt d R l S V (choose n R (doubleAt d R l S V)) ∧ solvesAt d R l S e e V) ∨
                  (¬ finds d R (doubleAt d R l S V) ∧ covered d R l S V (chosen d R l S V (choose a)) ∧
                    hitsWithin d R l S V d)) ∧
          (∀ L, (passesFamilies t L ↔ completeScale t L) ∧
            (completeScale t L ↔ allFamilies t L) ∧
            (passesFamilies t L ↔ ∃ B C, generated L B ∧ generated L C ∧
              accommodates t oneBudget B ∧ accommodates t B C)) ∧
          (∀ L, (sameFamilies t L ↔ completeScale t L) ∧
            (sameFamilies t L → ∃ B, generated L B ∧ ∀ P, works t P solveIn B ∧ works t P checkIn B)) ∧
          ¬ sameFamilies t small ∧ sameFamilies t (whole t)) ∧
       (∀ t n d h b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t h b →
          ∀ T, indexed d T → (injects T b ↔ ¬ ro_less Q e o h n)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t →
          ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
            ∀ k h, rc_count Q e o k → rc_count Q e o h →
              (completeAt d R k h ↔ ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ro_less Q e o n d) ∧
       (∀ d m i j k, rc_count Q e o d → ¬ SameRow Q d o → am_mul Q e o d d m →
          within d i → within d j → am_mul Q e o i j k → rc_count Q e o k →
          ¬ ro_less Q e o m k) ∧
       (∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
          ∀ R, SameViews Q R → ∀ h b, rpow_at Q e o t h b →
            (lossless d R b ↔ injects (level z Q) b) ∧
            (lossless d R b ↔ ¬ ro_less Q e o h d)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ test i, width t test i →
          ∀ j, width t test j ↔ SameRow Q j i) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ r,
            (parentSize t R n r ↔ SameRow Q r n) ∧ (inputSize t R n r ↔ SameRow Q r d)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n j, rc_count Q e o n → IntrinsicSum Q n e j →
          ∀ R, SameViews Q R → ∀ a b i l,
            parentSize t R n a → parentSize t R j b → inputSize t R n i → inputSize t R j l →
              IntrinsicSum Q a e b ∧ IntrinsicSum Q i i l) ∧
       (∀ t, IntrinsicSum Q e e t → rates t →
          (∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
            ∀ k h, rc_count Q e o k → rc_count Q e o h →
              (laterAt d R k h ↔ completeAt d R k h) ∧
              (laterAt d R k h ↔ ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d)) ∧
          ∀ L, laterEverywhere t L ↔ completeScale t L) ∧
       (∀ t, IntrinsicSum Q e e t →
          (∀ i, rc_count Q e o i → ∃ n, tower t i n) ∧
          ∀ i n j m, tower t i n → tower t j m →
            (ro_less Q e o i j ↔ ro_less Q e o n m)) ∧
       (∀ t i x j y, IntrinsicSum Q e e t → tower t i x → tower t j y → IntrinsicSum Q i e j →
          am_mul Q e o x x y ∧ ∃ u, IntrinsicSum Q x x u ∧ ¬ ro_less Q e o y u) ∧
       (∀ a b c, within b a → rc_count Q e o b → ¬ ro_less Q e o c b → within c a) ∧
       (∀ t i x j y, IntrinsicSum Q e e t → tower t i x → tower t j y → IntrinsicSum Q i e j →
          ∀ a b k, within x a → within x b → rc_count Q e o k →
            (IntrinsicSum Q a b k → within y k) ∧ (am_mul Q e o a b k → within y k)) ∧
       (∀ t B r s, IntrinsicSum Q e e t → bounded t B r → rc_count Q e o s →
          ¬ ro_less Q e o s r → bounded t B s) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          bounded t oneBudget o ∧ bounded t (baseBudget (parentSize t R)) o) ∧
       (∀ t B C r s, IntrinsicSum Q e e t → bounded t B r → bounded t C s →
          ∃ p, bounded t (combinedBudget B C) p ∧ bounded t (productBudget B C) p) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          ∀ B, generated (computed (parentSize t R)) B → ∃ r, bounded t B r) ∧
       (∀ t B r, IntrinsicSum Q e e t → bounded t B r →
          ∃ n, rc_count Q e o n ∧ ∀ d p, rpow_at Q e o t n d →
            rc_count Q e o p → IntrinsicSum Q p e d →
            ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h →
              ro_less Q e o k p ∧ ro_less Q e o h p) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → works t exclusionFamily checkIn oneBudget) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ R, SameViews Q R →
          works t exclusionFamily checkIn oneBudget ∧
          (¬ ∃ B, generated (computed (parentSize t R)) B ∧ works t exclusionFamily solveIn B) ∧
          ¬ sameFamilies t (computed (parentSize t R))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          completeScale t (computed (inputSize t R))) ∧
       (∃ t, IntrinsicSum Q e e t ∧
          (∀ L, sameFamilies t L ↔ laterEverywhere t L) ∧
          ∀ R, SameViews Q R →
            (∀ n d, rpow_at Q e o t n d → ∀ r,
              (parentSize t R n r ↔ SameRow Q r n) ∧ (inputSize t R n r ↔ SameRow Q r d)) ∧
            (∀ n j, rc_count Q e o n → IntrinsicSum Q n e j → ∀ a b i l,
              parentSize t R n a → parentSize t R j b → inputSize t R n i → inputSize t R j l →
                IntrinsicSum Q a e b ∧ IntrinsicSum Q i i l) ∧
            (∀ n d, rpow_at Q e o t n d → ∀ k h, rc_count Q e o k → rc_count Q e o h →
              (laterAt d R k h ↔ completeAt d R k h) ∧
              (laterAt d R k h ↔ ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d)) ∧
            works t exclusionFamily checkIn oneBudget ∧
            (¬ ∃ B, generated (computed (parentSize t R)) B ∧ works t exclusionFamily solveIn B) ∧
            ¬ sameFamilies t (computed (parentSize t R)) ∧
            sameFamilies t (computed (inputSize t R)) ∧
            ∃ B, generated (computed (inputSize t R)) B ∧ ∀ P, works t P solveIn B ∧ works t P checkIn B) ∧
       (∀ d R I, positions d R I → ∀ i,
          (∀ F G, binary d R F → binary d R G → (equal (prefixMark I i F) (prefixMark I i G) ↔
            ∀ a A, I a A → ro_less Q e o a i → (F A ↔ G A))) ∧
          (rc_count Q e o i → ∀ j, IntrinsicSum Q i e j → ∀ U, I i U →
            mix (binary d R) (prefixMark I i) (fun F _ _ => F U) (prefixMark I j))) ∧
       (∀ d R I, positions d R I → ∀ B, clear d R B →
          ∀ l, rc_count Q e o l → ∀ i j, rc_count Q e o i →
            IntrinsicSum Q i l d → IntrinsicSum Q l e j →
            ∀ S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop),
              (∀ W, offers d R W → S W) → S (prefixMark I i) →
              flexible j e (binary d R) S (bitTable B)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ R, SameViews Q R →
          ∀ B, clear d R B → pathAt d R d e (bitTable B)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ R, SameViews Q R →
          ∀ m S, SameViews Q S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
          ∀ k h, rc_count Q e o k → rc_count Q e o h → ¬ ro_less Q e o k d → ¬ ro_less Q e o h e →
            verdictAt d R m S k h V) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ B, works t exclusionFamily verdictIn B →
          ∀ n d, rpow_at Q e o t n d → room (B n) d e) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ L, (passesDecisions t L ↔ verdictScale t L) ∧
            ((∃ B, generated L B ∧ works t exclusionFamily verdictIn B) ↔ verdictScale t L) ∧
            (verdictScale t L → ∃ B, generated L B ∧ ∀ P, works t P verdictIn B)) ∧
       (∀ t, IntrinsicSum Q e e t →
          verdictScale t (singleQuestion t) ∧ ¬ completeScale t (singleQuestion t)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          ¬ verdictScale t (computed (parentSize t R)) ∧
          verdictScale t (computed (inputSize t R))) ∧
       (∃ t, IntrinsicSum Q e e t ∧
          (∀ L, (passesDecisions t L ↔ verdictScale t L) ∧
            ((∃ B, generated L B ∧ works t exclusionFamily verdictIn B) ↔ verdictScale t L) ∧
            (verdictScale t L → ∃ B, generated L B ∧ ∀ P, works t P verdictIn B) ∧
            (passesFamilies t L ↔ completeScale t L) ∧
            (sameFamilies t L ↔ laterEverywhere t L)) ∧
          passesDecisions t (singleQuestion t) ∧ ¬ passesFamilies t (singleQuestion t) ∧
          ¬ laterEverywhere t (singleQuestion t) ∧
          ∀ R, SameViews Q R →
            works t exclusionFamily checkIn oneBudget ∧
            (¬ ∃ B, generated (computed (parentSize t R)) B ∧ works t exclusionFamily verdictIn B) ∧
            ¬ passesDecisions t (computed (parentSize t R)) ∧
            ¬ passesFamilies t (computed (parentSize t R)) ∧
            passesDecisions t (computed (inputSize t R)) ∧
            passesFamilies t (computed (inputSize t R))) ∧
       (∀ d R A, level d R A → ∀ k W, direct d R k W →
          (SameRow Q k o → ∃ T, ∀ F, binary d R F → equal (W F) T) ∧
          ∀ i, rc_count Q e o i → IntrinsicSum Q i e k → top d R i W) ∧
       (∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
          ∀ V, legal d R m S V → ∀ C, clear d R C →
            unanimous d R m S V C ∨ ¬ unanimous d R m S V C) ∧
       (∀ t, IntrinsicSum Q e e t → ∃ U V, level t Q U ∧ level t Q V ∧ ¬ equal U V) ∧
       (∀ d R A, level d R A → resolves d R → ∀ m S, (∃ U, level m S U) →
          ∀ V, legal d R m S V → ∀ C, clear d R C → ∀ k, SameRow Q k o →
            (canGive d R m S V C k ↔ unanimous d R m S V C)) ∧
       (∀ d R U, level d R U → ∀ m S V, legal d R m S V →
          ∀ C i j, rc_count Q e o i → IntrinsicSum Q i e j →
            (canGive d R m S V C j ↔ finds d R (splitsAt d R m S V C i))) ∧
       (∀ d R C, clear d R C →
          (∀ A, level d R A → clear d R (yesSide C A) ∧ clear d R (noSide C A)) ∧
          ∀ m S V i, stable (splitsAt d R m S V C i)) ∧
       (∀ d R, SameViews Q R → resolves d R → ∀ take, rule d take →
          ∀ m S, SameViews Q S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
          ∀ k, rc_count Q e o k → ∀ C, clear d R C →
            canGive d R m S V C k ∨ ¬ canGive d R m S V C k) ∧
       (∀ d R A, level d R A → resolves d R → ∀ m S, (∃ U, level m S U) → ∀ V, legal d R m S V →
          branchLaw d R m S V (canGive d R m S V) ∧
          ∀ J, branchLaw d R m S V J → ∀ C, clear d R C → ∀ k, rc_count Q e o k →
            (J C k ↔ canGive d R m S V C k)) ∧
       (∀ d R A, level d R A → ∀ k W,
          (direct d R k W ↔ returnsViaPair d R k W) ∧
          (direct d R k W ↔ pathAt d R k k W) ∧
          (direct d R k W ↔ ∃ h, pathAt d R k h W)) ∧
       (∀ d R A, level d R A → ∀ m S V C k,
          (canGive d R m S V C k ↔ ∃ W, returnsViaPair d R k W ∧ accepted d R m S V C W) ∧
          (canGive d R m S V C k ↔ ∃ h W, pathAt d R k h W ∧ accepted d R m S V C W) ∧
          (∀ j, rc_count Q e o j → ¬ ro_less Q e o j k → canGive d R m S V C k → canGive d R m S V C j)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
          ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
          ∀ C, clear d R C → ∃ j, height d R m S V C j ∧ ¬ ro_less Q e o d j ∧
            (∀ i, height d R m S V C i → SameRow Q j i) ∧
            (∃ W, returnsViaPair d R j W ∧ accepted d R m S V C W) ∧
            ∀ k h W, pathAt d R k h W → accepted d R m S V C W → ¬ ro_less Q e o k j) ∧
       (∀ d R m S V C i j, height d R m S V C i → height d R m S V C j → SameRow Q i j) ∧
       (∀ d R U, level d R U → ∀ m S V, legal d R m S V → ∀ C i j, rc_count Q e o i →
          IntrinsicSum Q i e j → height d R m S V C j →
          ∀ k, rc_count Q e o k → (finds d R (splitsAt d R m S V C k) ↔ ¬ ro_less Q e o k i)) ∧
       (∀ d R U, level d R U → ∀ m S V, legal d R m S V → ∀ C i j, rc_count Q e o i →
          IntrinsicSum Q i e j → height d R m S V C j →
          (∀ A, level d R A → ∀ a b, height d R m S V (yesSide C A) a →
            height d R m S V (noSide C A) b → ¬ ro_less Q e o a i ∨ ¬ ro_less Q e o b i) ∧
          ∃ A, level d R A ∧ ∀ a b, height d R m S V (yesSide C A) a →
            height d R m S V (noSide C A) b →
              ¬ ro_less Q e o i a ∧ ¬ ro_less Q e o i b ∧ (SameRow Q a i ∨ SameRow Q b i)) ∧
       (∀ t U Z, level t Q U → level t Q Z → ¬ equal U Z →
          ∀ d R B, clear d R B →
            legal d R t Q (tagTask U Z B) ∧
            ∀ F, binary d R F → finds t Q (tagTask U Z B F) ∧
              ∀ A, tagTask U Z B F A → (B F ↔ equal U A)) ∧
       (∀ t U Z, level t Q U → level t Q Z → ¬ equal U Z →
          ∀ d R A, level d R A → ∀ B, clear d R B → ∀ k,
            (reports d R B k ↔ canGive d R t Q (tagTask U Z B) allInputs k) ∧
            (reports d R B k ↔ ∃ Y, pathAt d R k k Y ∧ reads d R Y B)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R → ∀ B, clear d R B →
            rangeTest (reports d R B) d) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
          clear d R (fun F => finds m S (V F)) ∧
          ∀ A, level m S A → clear d R (fun F => V F A)) ∧
       (∀ d R m S, SameViews Q S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
          (∀ A, level m S A → rangeTest (reports d R (fun F => V F A)) d) →
            rangeTest (checkedAt d R m S V) d) ∧
       (∀ H d, rc_count Q e o d → rangeTest H d →
          ∃ i, threshold H i ∧ H i ∧ ¬ ro_less Q e o d i ∧ ∀ j, threshold H j → SameRow Q i j) ∧
       (∀ d R A, level d R A → ∀ m S V k,
          (checkedAt d R m S V k ↔ checksGiven d R m S k k V) ∧
          (existsAt d R m S V k ↔ verdictAt d R m S k k V) ∧
          (answerable d R m S V k ↔ solvesAt d R m S k k V) ∧
          ∀ h, (checksGiven d R m S k h V → checkedAt d R m S V k) ∧
            (verdictAt d R m S k h V → existsAt d R m S V k) ∧
            (solvesAt d R m S k h V → answerable d R m S V k)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
          ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
            ∃ i j k, triple d R m S V i j k) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R → ∀ L,
          (primitiveScale t L ↔ coversWidth t R L) ∧
          (primitiveScale t L ↔ verdictScale t L)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ B, coversDepth t B → ∀ P,
            works t P (byDepth checkedAt) B ∧ works t P (byDepth existsAt) B ∧
            works t P (byDepth answerable) B) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          works t exclusionFamily (byDepth checkedAt) oneBudget ∧
          ∀ B, (works t exclusionFamily (byDepth existsAt) B → coversDepth t B) ∧
            (works t exclusionFamily (byDepth answerable) B → coversDepth t (combinedBudget B oneBudget))) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ L, (primitiveSame t L ↔ primitiveScale t L) ∧
            (primitivePass t L answerable ↔ primitiveScale t L) ∧
            (primitivePass t L existsAt ↔ primitiveScale t L) ∧
            ((∃ B, generated L B ∧ works t exclusionFamily (byDepth answerable) B) ↔ primitiveScale t L) ∧
            ((∃ B, generated L B ∧ works t exclusionFamily (byDepth existsAt) B) ↔ primitiveScale t L) ∧
            (primitiveScale t L → ∃ B, generated L B ∧ ∀ P,
              works t P (byDepth checkedAt) B ∧ works t P (byDepth existsAt) B ∧
              works t P (byDepth answerable) B)) ∧
       (∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
          ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
          ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
            (∃ i j k, triple d R m S V i j k) ∧
            branchLaw d R m S V (canGive d R m S V) ∧
            (∀ J, branchLaw d R m S V J → ∀ C, clear d R C → ∀ k, rc_count Q e o k →
              (J C k ↔ canGive d R m S V C k)) ∧
            clear d R allInputs ∧
            ∀ C, clear d R C → ∃ j, height d R m S V C j ∧
              (∀ k, height d R m S V C k → SameRow Q j k) ∧
              (∃ W, returnsViaPair d R j W ∧ accepted d R m S V C W) ∧
              (∀ k h W, pathAt d R k h W → accepted d R m S V C W → ¬ ro_less Q e o k j) ∧
              (SameRow Q j o ↔ unanimous d R m S V C) ∧
              ∀ i, rc_count Q e o i → IntrinsicSum Q i e j →
                (∀ A, level d R A → ∃ b c, height d R m S V (yesSide C A) b ∧
                  height d R m S V (noSide C A) c ∧ (¬ ro_less Q e o b i ∨ ¬ ro_less Q e o c i)) ∧
                ∃ A b c, level d R A ∧ height d R m S V (yesSide C A) b ∧
                  height d R m S V (noSide C A) c ∧ ¬ ro_less Q e o i b ∧ ¬ ro_less Q e o i c ∧
                    (SameRow Q b i ∨ SameRow Q c i)) ∧
       (∃ t, IntrinsicSum Q e e t ∧
          (∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
            ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
              (∃ i j k, triple d R m S V i j k) ∧
              branchLaw d R m S V (canGive d R m S V) ∧
              (∀ J, branchLaw d R m S V J → ∀ C, clear d R C → ∀ k, rc_count Q e o k →
                (J C k ↔ canGive d R m S V C k)) ∧
              ∀ C, clear d R C → ∃ j, height d R m S V C j ∧
                (∃ W, returnsViaPair d R j W ∧ accepted d R m S V C W) ∧
                (∀ k h W, pathAt d R k h W → accepted d R m S V C W → ¬ ro_less Q e o k j) ∧
                (SameRow Q j o ↔ unanimous d R m S V C)) ∧
          (∀ R, SameViews Q R → ∀ L,
            (primitiveSame t L ↔ coversWidth t R L) ∧
            (primitivePass t L answerable ↔ coversWidth t R L) ∧
            (primitivePass t L existsAt ↔ coversWidth t R L) ∧
            (primitiveSame t L ↔ passesDecisions t L)) ∧
          primitiveSame t (singleQuestion t) ∧ ¬ sameFamilies t (singleQuestion t) ∧
          ∀ R, SameViews Q R →
            ¬ primitiveSame t (computed (parentSize t R)) ∧ primitiveSame t (computed (inputSize t R))) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R → ∀ h W, scans d R h W →
            (separatesPoints d R W → ¬ ro_less Q e o h p) ∧
            (seesPoints d R W → ¬ ro_less Q e o h d)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R lift, orients lift → ∀ i j F, stable F →
            (stream d R lift F i j ↔ level m R (target Q i j) ∧
              lift (square (target Q i j)) i j ∧ F (square (target Q i j)))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ lift, orients lift →
            (∀ i j, ∃ A, level d R A ∧ ∀ F G, binary d R F → binary d R G →
              (F A ↔ G A) → (stream d R lift F i j ↔ stream d R lift G i j)) ∧
            cells d R (stream d R lift)) ∧
       (∀ d R C W, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → named (W F)) → localCells d R C W → seesPoints d R W →
          ∀ F, C F → sparse d R F) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W, basic d R C → (∀ F, C F → binary d R F) →
            (∀ F, C F → named (W F)) → localCells d R C W → separatesPoints d R W →
            ∃ A, level d R A ∧ ∀ F, C F → sparse d R (skip A F)) ∧
       (∀ d R lift, orients lift → ∀ F i j, paired (stream d R lift F) i j →
          sparse d R F ∧ finds d R F) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R →
            (∃ W, scans d R p W ∧ choosesParent d R W ∧ separatesPoints d R W) ∧
            (∃ W, scans d R d W ∧ choosesParent d R W ∧ detects d R W ∧
              seesPoints d R W ∧ separatesPoints d R W) ∧
            ∀ h W, direct d R h W →
              (separatesPoints d R W → ¬ ro_less Q e o h p) ∧
              (seesPoints d R W → ¬ ro_less Q e o h d)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F, binary d R F →
            (sparse d R F ↔ ∃ T, appears d R F T) ∧
            (sparse d R F ↔ appears d R F (raw d R F)) ∧
            (blank (raw d R F) ↔ ¬ finds d R F) ∧
            ∀ A, level d R A → F A → sparse d R F → equal (raw d R F) A) ∧
       (∀ d R lift, orients lift → ∀ F,
          (∀ A, level d R A → F A → sparse d R F →
            equal (stream d R lift F) (lift A) ∧ equal (unpack (stream d R lift F)) A) ∧
          ∀ i j, unpack (stream d R lift F) i j ↔ sparse d R F ∧ raw d R F i j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ lift, orients lift → ∀ F, binary d R F →
            (named (stream d R lift F) ↔ sparse d R F) ∧
            (sparse d R F → equal (unpack (stream d R lift F)) (raw d R F) ∧
              appears d R F (unpack (stream d R lift F))) ∧
            (¬ sparse d R F → blank (paired (stream d R lift F))) ∧
            (∀ i j, unpack (stream d R lift F) i j ↔ sparse d R F ∧
              level d R (target Q i j) ∧ F (target Q i j))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            ((∃ W, takes d R C W ∧ saysYes d R C W) ↔ ∀ F, C F → sparse d R F) ∧
            ((∃ W, takes d R C W ∧ answersAny d R C W) ↔ ∀ F, C F → sparse d R F) ∧
            ((∀ F, C F → sparse d R F) →
              ∀ lift, orients lift → takes d R C (stream d R lift) ∧
                answersAny d R C (stream d R lift) ∧ saysYes d R C (stream d R lift))) ∧
       (∀ d R A, level d R A →
          (∀ F, binary d R F → binary d R (skip A F)) ∧
          ∀ W, cells d R W → cells d R (fun F => W (skip A F))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ A, level d R A → ∀ F, binary d R F →
            sparse d R (skip A F) → ∀ T, equal (raw d R (skip A F)) T →
              level d R (reserve A T) ∧ (finds d R F → F (reserve A T))) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ C, (∀ F, C F → binary d R F) →
            ∀ A, level d R A → (∀ F, C F → sparse d R (skip A F)) →
            ∀ lift, orients lift → takes d R C (trimmed d R lift A) ∧
              sendsChild d m R C (trimmed d R lift A) (fun T => lift (reserve A T))) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            ((∃ W get, takes d R C W ∧ sendsChild d m R C W get) ↔
              ∃ A, level d R A ∧ ∀ F, C F → sparse d R (skip A F)) ∧
            ∀ W get, takes d R C W → sendsChild d m R C W get → separatesPoints d R W) ∧
       (∀ k H, rc_count Q e o k → indexed k H →
          ((∀ A B, H A → H B → equal A B) ↔ ¬ ro_less Q e o e k)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            basic d R (binary d R) ∧ basic d R (oneSource d R) ∧
            (∀ F, oneSource d R F → sparse d R F) ∧
            (∀ A, level d R A → basic d R (withReserve d R A) ∧
              (∀ F, oneSource d R F → withReserve d R A F) ∧
              ∀ B, level d R B → withReserve d R A (fun U => point A U ∨ point B U)) ∧
            ∃ A, level d R A) ∧
       (∀ t n d m p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ R, SameViews Q R →
            (canDecide d R (binary d R) ↔ ¬ ro_less Q e o e d) ∧
            (canPick d m R (binary d R) ↔ ¬ ro_less Q e o e p) ∧
            ∀ A, level d R A → canPick d m R (withReserve d R A) ∧
              (canDecide d R (withReserve d R A) ↔ ¬ ro_less Q e o e d)) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q d d m → ∀ R, SameViews Q R → ∀ lift, orients lift →
            takes d R (oneSource d R) (stream d R lift) ∧
            answersAny d R (oneSource d R) (stream d R lift) ∧
            saysYes d R (oneSource d R) (stream d R lift) ∧
            ∀ A, level d R A →
              sendsChild d m R (oneSource d R) (stream d R lift) (fun T => lift (reserve A T))) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → ∀ R, SameViews Q R →
          ∀ lift, orients lift → ∀ h W, direct d R h W →
            (agreesThere (oneSource d R) W (fun F => unpack (stream d R lift F)) →
               ¬ ro_less Q e o h d) ∧
            (∀ A, level d R A →
              agreesThere (oneSource d R) W (fun F => reserve A (unpack (stream d R lift F))) →
                ¬ ro_less Q e o h p)) ∧
       (∃ t lift, IntrinsicSum Q e e t ∧ orients lift ∧
          ∀ n d, rpow_at Q e o t n d → ∃ p m, rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            IntrinsicSum Q d d m ∧ ∀ R, SameViews Q R →
              (∃ A, level d R A ∧ takes d R (oneSource d R) (stream d R lift) ∧
                answersAny d R (oneSource d R) (stream d R lift) ∧
                saysYes d R (oneSource d R) (stream d R lift) ∧
                sendsChild d m R (oneSource d R) (stream d R lift) (fun T => lift (reserve A T))) ∧
              (∀ C, basic d R C → (∀ F, C F → binary d R F) →
                (canDecide d R C ↔ ∀ F, C F → oneSource d R F) ∧
                (canPick d m R C ↔ ∃ A, level d R A ∧ ∀ F, C F → withReserve d R A F)) ∧
              (∀ A, level d R A → canPick d m R (withReserve d R A) ∧
                (canDecide d R (withReserve d R A) ↔ ¬ ro_less Q e o e d)) ∧
              (canDecide d R (binary d R) ↔ ¬ ro_less Q e o e d) ∧
              (canPick d m R (binary d R) ↔ ¬ ro_less Q e o e p) ∧
              ∀ h W, direct d R h W →
                (agreesThere (oneSource d R) W (fun F => unpack (stream d R lift F)) →
                  ¬ ro_less Q e o h d) ∧
                (∀ A, level d R A →
                  agreesThere (oneSource d R) W (fun F => reserve A (unpack (stream d R lift F))) →
                    ¬ ro_less Q e o h p)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ lift, orients lift → ∀ F, binary d R F →
            ∀ S, SameViews Q S → ∀ i j, literalAt m R F S i j →
              oneSource d R F ∧
              (∀ A, level d R A → (F A ↔ equal (target S i j) A)) ∧
              (finds d R F ↔ level d R (target S i j)) ∧
              (level d R (target S i j) →
                equal (stream d R lift F) (lift (target S i j)) ∧
                equal (unpack (stream d R lift F)) (target S i j)) ∧
              (¬ level d R (target S i j) → blank (unpack (stream d R lift F)))) ∧
       (∀ d R F, oneSource d R F → columnInput d R F) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ F, binary d R F →
            (oneSource d R F ↔ columnInput d R F) ∧
            (oneSource d R F ↔ unitInput m R F) ∧
            (oneSource d R F ↔ oneProbe m R F) ∧
            ∀ j, (∀ A, level d R A → (F A ↔ A e j)) ↔
              ∀ U, level m R U → (F (square U) ↔ query Q e j U)) ∧
       (∀ d, rc_count Q e o d → ∀ R, SameViews Q R → ∀ lift, orients lift →
          ∀ j F, (∀ A, level d R A → (F A ↔ A e j)) →
            (level d R (target Q e j) ∨ ¬ level d R (target Q e j)) ∧
            (finds d R F ↔ level d R (target Q e j)) ∧
            (level d R (target Q e j) →
              equal (stream d R lift F) (lift (target Q e j)) ∧
              equal (unpack (stream d R lift F)) (target Q e j)) ∧
            (¬ level d R (target Q e j) →
              blank (stream d R lift F) ∧ blank (unpack (stream d R lift F)))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ S, SameViews Q S → ∀ i j,
            binary d R (point (target S i j)) ∧ literalAt m R (point (target S i j)) S i j) ∧
       (∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            (canDecide d R C ↔ ∀ F, C F → unitInput m R F) ∧
            (canDecide d R C ↔ ∀ F, C F → oneProbe m R F) ∧
            (canPick d m R C ↔ ∃ A, level d R A ∧ ∀ F, C F → unitInput m R (skip A F))) ∧
       (∃ t lift, IntrinsicSum Q e e t ∧ orients lift ∧
          ∀ n d, rpow_at Q e o t n d → ∃ m, IntrinsicSum Q d d m ∧
            ∀ R, SameViews Q R →
              (∀ S, SameViews Q S → ∀ i j,
                oneSource d R (point (target S i j)) ∧ unitInput m R (point (target S i j)) ∧
                literalAt m R (point (target S i j)) S i j ∧
                (finds d R (point (target S i j)) ↔ level d R (target S i j)) ∧
                (level d R (target S i j) →
                  equal (unpack (stream d R lift (point (target S i j)))) (target S i j)) ∧
                (¬ level d R (target S i j) →
                  blank (unpack (stream d R lift (point (target S i j)))))) ∧
              (∀ j, Contact.A Q e j → oneSource d R (fun A => A e j) ∧
                unitInput m R (fun A => A e j) ∧
                (finds d R (fun A => A e j) ↔ level d R (target Q e j))) ∧
              (∀ C, basic d R C → (∀ F, C F → binary d R F) →
                (canDecide d R C ↔ ∀ F, C F → unitInput m R F) ∧
                (canDecide d R C ↔ ∀ F, C F → oneProbe m R F) ∧
                (canPick d m R C ↔ ∃ A, level d R A ∧ ∀ F, C F → unitInput m R (skip A F))) ∧
              takes d R (oneSource d R) (stream d R lift) ∧
              answersAny d R (oneSource d R) (stream d R lift) ∧
              saysYes d R (oneSource d R) (stream d R lift) ∧
              ∀ A, level d R A →
                sendsChild d m R (oneSource d R) (stream d R lift) (fun T => lift (reserve A T))) ∧
       (∀ d R C W, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → seesPoints d R W → separatesPoints d R W) ∧
       (∀ t n d h m, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t h m →
          ∀ R, SameViews Q R → ∀ W, separatesPoints d R W → ∀ S, SameViews Q S →
            (∀ A, level d R A → level m S (W (point A))) → ¬ ro_less Q e o h n) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          (∀ R U, level d R U → level m (square R) U) ∧
          ∀ S T U V, SameViews Q S → SameViews Q T → SameViews Q U → SameViews Q V →
            equal (ReadThrough Q (ReadThrough Q S T) (ReadThrough Q U V))
              (ReadThrough Q (ReadThrough Q S U) (ReadThrough Q T V))) ∧
       (∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧ R e j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → seesPoints d R W → SameViews Q (W off) → ¬ ro_less Q e o e d) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C : ((X → X → Prop) → Prop) → Prop,
            (∀ F, C F → binary d R F) → (∀ F, C F → sparse d R F) →
              takes d R C (raw d R) ∧ ∀ lift, orients lift → ∀ F, C F →
                equal (unpack (stream d R lift F)) (raw d R F)) ∧
       (∀ m b, rc_count Q e o m → IntrinsicSum Q m m b →
          ∀ S, SameViews Q S → ∀ K J, normalized m K J →
            normalized b (ReadThrough Q S (square K)) (fun U => tie S (J U))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ h J, cycles h J →
          rc_count Q e o h ∧ ∀ m, rpow_at Q e o t h m → ∃ K, normalized m K J) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∃ J, cycles n J ∧ normalized d Q J) ∧
       (∀ m K J, normalized m K J →
          (∀ U, named U → named (J U)) ∧
          (∀ U, named U → ∀ i j, J U i j → SameViews Q U ∧ SameViews Q (J U)) ∧
          (∀ U V, named U → equal U V → equal (J U) (J V)) ∧
          ∀ S U, level m S U → equal (J U) (ReadThrough Q K S)) ∧
       (∀ m K J, normalized m K J → ∀ W, named W → ∀ i j, J W i j →
          ∃ S, level m S W ∧ ∀ U, named U →
            (J U i j ↔ level m S U) ∧ (J U i j ↔ equal (J W) (J U))) ∧
       (∀ S, SameViews Q S → ∀ U, named U →
          equal (tie S U) (ReadThrough Q S (unpack U))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ J, cycles n J → ∀ U, SameViews Q U → indexed d (merged J U)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ n h J G, cycles n J → cycles h G →
          ∀ U, SameViews Q U → (∀ V, merged J U V ↔ merged G U V) → SameRow Q n h) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, cycles n J →
          ∀ F, survives J F ↔ ∀ S U V, level d S U → level d S V → (F U ↔ F V)) ∧
       (∀ m K J, normalized m K J → ∀ d R C W, basic d R C → takes d R C W →
          ∀ i j, passAt d R C W J i j →
            seesPoints d R W ∧
            ∀ F G, C F → C G → finds d R F → finds d R G → equal (J (W F)) (J (W G))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → ∀ h J, cycles h J → ∀ i j, emptyAt d R C W J i j →
              ¬ ro_less Q e o e d) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → ∀ h J, cycles h J → ∀ i j, passAt d R C W J i j →
              (∀ F, C F → sparse d R F) ∧ ¬ ro_less Q e o h n ∧
              (separatesPoints d R (fun F => J (W F)) → ¬ ro_less Q e o e d)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F, oneSource d R F →
            (rowHit (raw d R F) ↔ finds d R F) ∧
            ∀ h J, cycles h J → (rowHit (J (raw d R F)) ↔ finds d R F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ J, normalized d Q J → ∀ R, SameViews Q R → ∀ F, oneSource d R F →
            ∀ i j, J (raw d R F) i j ↔ finds d R F ∧ R i j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ J, cycles n J → normalized d Q J → ∀ R, SameViews Q R →
            ∃ j, Contact.A Q e j ∧ R e j ∧
              ∀ C, basic d R C → (∀ F, C F → binary d R F) →
                (atSomeDepth d R C ↔ ∀ F, C F → oneSource d R F) ∧
                ((∀ F, C F → oneSource d R F) →
                  takes d R C (raw d R) ∧ passAt d R C (raw d R) J e j) ∧
                ∀ h G W i k, cycles h G → takes d R C W → passAt d R C W G i k →
                  ¬ ro_less Q e o h n) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            getMarked d R (oneSource d R) (raw d R) ∧
            ∀ C W, basic d R C → (∀ F, C F → binary d R F) → takes d R C W →
              ∀ h J, cycles h J → ∀ i j, passAt d R C W J i j →
                (getMarked d R C (fun F => J (W F)) ↔ ¬ ro_less Q e o e d)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ n d, rpow_at Q e o t n d →
          ∃ J, cycles n J ∧ normalized d Q J ∧
            (∀ U, SameViews Q U → indexed d (merged J U)) ∧
            (∀ F, survives J F ↔ ∀ S U V, level d S U → level d S V → (F U ↔ F V)) ∧
            ∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧ R e j ∧
              takes d R (oneSource d R) (raw d R) ∧
              getMarked d R (oneSource d R) (raw d R) ∧
              (∀ F, oneSource d R F → (rowHit (raw d R F) ↔ finds d R F) ∧
                ∀ i k, J (raw d R F) i k ↔ finds d R F ∧ R i k) ∧
              passAt d R (oneSource d R) (raw d R) J e j ∧
              (getMarked d R (oneSource d R) (fun F => J (raw d R F)) ↔ ¬ ro_less Q e o e d) ∧
              (∀ lift, orients lift → ∀ F, oneSource d R F →
                equal (unpack (stream d R lift F)) (raw d R F)) ∧
              ∀ h G W i k, cycles h G → takes d R (oneSource d R) W →
                (passAt d R (oneSource d R) W G i k → ¬ ro_less Q e o h n) ∧
                (emptyAt d R (oneSource d R) W G i k → ¬ ro_less Q e o e d)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ H j, pos H ∧ Contact.A Q e j ∧ H e j ∧
            (∀ A, level d R A → equal (diag A) H ∧ equal (diag (flip A)) H) ∧
            (equal H Q ↔ equal (diag R) Q)) ∧
       (∀ d R C W, basic d R C → (∀ F, C F → binary d R F) → takes d R C W →
          ∀ A, level d R A → SameViews Q (W (point A)) →
            equal (W (point A)) (W off) ∨
            ∀ F, C F → F A → equal (W (point A)) (W F)) ∧
       (∀ d R C W Y, takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
          ∀ F G, C F → C G → finds d R F → finds d R G →
            SameViews Q (W F) ∧ SameViews Q (Y F) ∧
            equal (ReadThrough Q (W F) (Y F)) (ReadThrough Q (W G) (Y G)) ∧
            (equal (W F) (W G) ↔ equal (Y F) (Y G))) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            ∀ F A, C F → level d R A → F A →
              equal (W (point A)) (W F) ∧ equal (Y (point A)) (Y F)) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            separatesPoints d R W ∧ separatesPoints d R Y) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            ∀ F, C F → sparse d R F) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            ∀ F G A B x y, C F → C G → level d R A → level d R B → F A → G B →
              matchAt W Y i j F x → matchAt W Y i j G y → (SameRow Q x y ↔ equal A B)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W Y, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
              indexedRows d (matched C W Y i j)) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            recoverAt d R C W Y i j) ∧
       (∀ d R C W, takes d R C W →
          takes d R C (fun F => flip (W F))) ∧
       (∀ A B, SameViews Q A → SameViews Q B →
          equal (flip (ReadThrough Q A B)) (ReadThrough Q (flip B) (flip A))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ H, (∀ A, level d R A →
            equal (diag A) H ∧ equal (diag (flip A)) H) →
            ∀ F, oneSource d R F → ∀ i j,
              (diag (raw d R F) i j ↔ finds d R F ∧ H i j) ∧
              (diag (flip (raw d R F)) i j ↔ finds d R F ∧ H i j)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ H j, pos H ∧ Contact.A Q e j ∧ H e j ∧
            (equal H Q ↔ equal (diag R) Q) ∧
            (∀ F, oneSource d R F → ∀ i k,
              (diag (raw d R F) i k ↔ finds d R F ∧ H i k) ∧
              (diag (flip (raw d R F)) i k ↔ finds d R F ∧ H i k)) ∧
            ∀ C, basic d R C → (∀ F, C F → binary d R F) →
              (oneProduct d R C ↔ ∀ F, C F → oneSource d R F) ∧
              ((∀ F, C F → oneSource d R F) → bothOrders d R C j)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W Y, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
              indexedRows d (matched C W Y i j) ∧ recoverAt d R C W Y i j ∧
              (getMarked d R C (fun F => ReadThrough Q (W F) (Y F)) ↔ ¬ ro_less Q e o e d)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            (directCell d R C ↔ ¬ ro_less Q e o e d)) ∧
       (∀ d R C W, basic d R C → (∀ F, C F → binary d R F) → takes d R C W →
          ∀ A B, level d R A → level d R B → ¬ equal A B →
            SameViews Q (W (point A)) → equal (W (point A)) (W (point B)) →
              equal (W (point A)) (W off)) ∧
       (∀ d R C W, basic d R C → (∀ F, C F → binary d R F) → takes d R C W →
          ∀ A B, level d R A → level d R B → ¬ equal A B → C (duo A B) →
            SameViews Q (W (point A)) → SameViews Q (W (point B)) →
            SameViews Q (W (duo A B)) → acrossPair A B W) ∧
       (∀ U V, named U → named V →
          named (ReadThrough Q U V) ∧
          (SameViews Q (ReadThrough Q U V) ↔ SameViews Q U ∧ SameViews Q V) ∧
          named (flip U) ∧ (SameViews Q (flip U) ↔ SameViews Q U)) ∧
       (∀ A B W, threeLive A B W → acrossPair A B W →
          acrossPair A B (fun F => flip (W F)) ∧
          ∀ Y, threeLive A B Y → acrossPair A B Y →
            acrossPair A B (fun F => ReadThrough Q (W F) (Y F))) ∧
       (∀ d R C, basic d R C → (∀ F, C F → binary d R F) →
          ∀ A B, level d R A → level d R B → ¬ equal A B → C (duo A B) →
            ∀ Z, products d R C Z →
              (∀ F, C F → named (Z F)) ∧ (threeLive A B Z → acrossPair A B Z)) ∧
       (∀ d R C, basic d R C → (∀ F, C F → binary d R F) → throughTree d R C →
          ∀ A B, level d R A → level d R B → C (duo A B) → equal A B) ∧
       (∀ t n d R M Y H, walk t n d R M Y H →
          ∀ C, (∀ F, C F → binary d R F) → productLayers d R C n M) ∧
       (∀ d R C W, products d R C W ↔ ∃ h, rc_count Q e o h ∧ productLayers d R C h W) ∧
       (∀ d R C, basic d R C →
          ∀ h W, productLayers d R C h W → named (W off) ∧
            (SameViews Q (W off) → ∃ V, layers d R h V ∧ shadow d R W V)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, basic d R C →
            ∀ h W, productLayers d R C h W → SameViews Q (W off) → seesPoints d R W →
              ¬ ro_less Q e o h n) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ M Y H, walk t n d R M Y H ∧ chooses d R Y ∧
            ∀ C, (∀ F, C F → binary d R F) →
              productLayers d R C n M ∧ signalsEmpty d R C M e e ∧
              (∀ F, C F → (¬ M F e e ↔ finds d R F)) ∧ readsExistence d R C M e e) ∧
       (∀ d R C Z, products d R C Z → ∀ F, C F →
          named (Z F) ∧ ∀ i j, Z F i j ∨ ¬ Z F i j) ∧
       (∀ d R C, basic d R C → (∃ A, level d R A) →
          ∀ W, products d R C W → ∀ i j, readsExistence d R C W i j →
            reportsAt d R C W i j ∨ signalsEmpty d R C W i j) ∧
       (∀ d R C, basic d R C → (∀ F, C F → binary d R F) →
          ∀ W, products d R C W → (∀ A, level d R A → SameViews Q (W (point A))) →
            SameViews Q (W off) ∨ ∀ F, C F → sparse d R F) ∧
       (∀ d R C h W, productLayers d R C h W →
          rc_count Q e o h ∧ (SameRow Q h o → takes d R C W)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            ∀ h W, productLayers d R C h W → ∀ i j, readsExistence d R C W i j →
              ro_less Q e o h n →
                reportsAt d R C W i j ∧ (∀ F, C F → oneSource d R F) ∧ ¬ ro_less Q e o h e) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            ∀ h, rc_count Q e o h →
              (decidesBy d R C h ↔ ¬ ro_less Q e o h n ∨
                (¬ ro_less Q e o h e ∧ ∀ F, C F → oneSource d R F))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (throughTree d R (binary d R) ↔ ¬ ro_less Q e o e d) ∧
            ∀ h, rc_count Q e o h →
              (decidesBy d R (binary d R) h ↔ ¬ ro_less Q e o h n)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (productAt d R (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e e ↔
              equal (diag R) Q) ∧
            (equal (diag R) Q → bothOrders d R (oneSource d R) e)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ n d, rpow_at Q e o t n d →
          bothOrders d Q (oneSource d Q) e ∧
          ∀ R, SameViews Q R →
            (throughTree d R (binary d R) ↔ ¬ ro_less Q e o e d) ∧
            (∀ h, rc_count Q e o h → (decidesBy d R (binary d R) h ↔ ¬ ro_less Q e o h n)) ∧
            (∃ M Y H, walk t n d R M Y H ∧ chooses d R Y ∧
              ∀ C, (∀ F, C F → binary d R F) →
                productLayers d R C n M ∧ signalsEmpty d R C M e e ∧
                (∀ F, C F → (¬ M F e e ↔ finds d R F)) ∧ readsExistence d R C M e e) ∧
            ∃ j, Contact.A Q e j ∧ bothOrders d R (oneSource d R) j ∧
              indexedRows d (matched (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e j) ∧
              recoverAt d R (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e j ∧
              (getMarked d R (oneSource d R) (fun F => diag (raw d R F)) ↔ ¬ ro_less Q e o e d) ∧
              ∀ C, basic d R C → (∀ F, C F → binary d R F) →
                (directCell d R C ↔ ¬ ro_less Q e o e d) ∧
                (oneProduct d R C ↔ ∀ F, C F → oneSource d R F) ∧
                (∀ h, rc_count Q e o h → (decidesBy d R C h ↔ ¬ ro_less Q e o h n ∨
                  (¬ ro_less Q e o h e ∧ ∀ F, C F → oneSource d R F))) ∧
                ∀ W Y i k, takes d R C W → takes d R C Y → productAt d R C W Y i k →
                  indexedRows d (matched C W Y i k) ∧ recoverAt d R C W Y i k) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            ∀ x, ∃ A, level d R A ∧ ∀ F, C F → matchAt W Y i j F x → F A) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            ∀ x, ∃ A, level d R A ∧ ((∀ F, C F → ¬ matchAt W Y i j F x) ∨
              ∀ F, C F → (matchAt W Y i j F x ↔ F A))) ∧
       (∀ d R C, (∀ F, C F → binary d R F) → readsParents d R C (markTests d R)) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            readsParents d R C (rowTests W Y i j)) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            readsParents d R C (cellTests W Y)) ∧
       (∀ d R C J, (∀ F, C F → binary d R F) → readsParents d R C J →
          ∀ h, rc_count Q e o h → ∀ L, plan d R C h L → delivers C J h L) ∧
       (∀ d R C J, readsParents d R C J → ∀ h V, inquiries C J h V →
          ∀ F G, C F → C G → sameOn d R F G → equal (V F) (V G)) ∧
       (∀ d R C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J →
          ∀ h V, inquiries C J h V → silentSupport d R C h V) ∧
       (∀ d R C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J →
          ∀ h, rc_count Q e o h → ∀ L, delivers C J h L ↔ plan d R C h L) ∧
       (∀ d R, binary d R (level d R) ∧ ∀ A, level d R A →
          binary d R (fun B => level d R B ∧ ¬ equal A B)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C h L, answersAt d R C L → misses d R C L →
            ¬ ro_less Q e o h d → plan d R C h L) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          IntrinsicSum Q p e d → ∀ R C, (∀ F, C F → binary d R F) →
          ∀ h L, answersAt d R C L → ¬ ro_less Q e o h p →
            ∀ A T, level d R A → (∀ F, C F → F A → agreeable L F T) →
            (∀ F, C F → ¬ finds d R F → agreeable L F T) → plan d R C h L) ∧
       (∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          rc_count Q e o p → IntrinsicSum Q p e d → ∀ R, SameViews Q R →
          ∀ C, basic d R C → ∀ h L, rc_count Q e o h → plan d R C h L →
            (apartOff d R L → ¬ ro_less Q e o h d) ∧
            (apartPoints d R L → ¬ ro_less Q e o h p)) ∧
       (∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
          takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
            answersAt d R C (exactRow d R W Y i j) ∧ misses d R C (exactRow d R W Y i j) ∧
            apartOff d R (exactRow d R W Y i j) ∧ apartPoints d R (returnRow W Y i j)) ∧
       (∀ d R C, answersAt d R C (returnBit d R) ∧ misses d R C (returnBit d R) ∧
          apartOff d R (returnBit d R)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W Y, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
              ∀ p, rc_count Q e o p → IntrinsicSum Q p e d →
              ∀ J, readsParents d R C J → rowLaw d R C W Y i j J p) ∧
       (∀ d R C, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → ∀ L, soluble d R L →
            answersAt d R C L ∧ misses d R C L) ∧
       (∀ t a m, IntrinsicSum Q e e t → rpow_at Q e o t a m →
          ∀ S, SameViews Q S → ∀ d R V, legal d R m S V →
            soluble d R (candidate m S V) ∧
            soluble d R (markedBit (fun F => finds m S (V F))) ∧
            ∀ T, level m S T → soluble d R (markedBit (fun F => V F T))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J →
            ∀ h, rc_count Q e o h → ¬ ro_less Q e o h d →
              tasks t d R (fun m S V => verification C J h m S V ∧
                construction C J h m S V ∧ decision C J h m S V)) ∧
       (∀ d R C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J → ∀ h, rc_count Q e o h →
          ∀ m S V, legal d R m S V → verification C J h m S V →
            answersAt d R C (candidate m S V) → finds m S (V off) → construction C J h m S V) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J →
            ∀ p, IntrinsicSum Q p e d → ∀ h, rc_count Q e o h → ¬ ro_less Q e o h p →
              tasks t d R (fun m S V => verification C J h m S V → construction C J h m S V)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R C J, basic d R C → (∀ F, C F → binary d R F) →
          ∀ h, SameRow Q h o → tasks t d R (fun m S V => verification C J h m S V →
            construction C J h m S V ∧ decision C J h m S V)) ∧
       (∀ d R C J, (∀ F, C F → binary d R F) → readsParents d R C J →
          legal d R d R identityTask ∧
          (∀ h, rc_count Q e o h → ¬ SameRow Q h o → verification C J h d R identityTask) ∧
          apartPoints d R (candidate d R identityTask) ∧
          apartOff d R (markedBit (fun F => finds d R (identityTask F)))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ A B, level t Q A ∧ level t Q B ∧ ¬ equal A B ∧
            legal d R t Q (extraTask d R A) ∧
            (∀ C J h, rc_count Q e o h → construction C J h t Q (extraTask d R A)) ∧
            apartOff d R (markedBit (fun F => extraTask d R A F B))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J →
            ∀ p, rc_count Q e o p → IntrinsicSum Q p e d → verificationLaw t d R C J p) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C J, basic d R C → (∀ F, C F → binary d R F) →
          (∀ F, C F → sparse d R F) → readsParents d R C J →
            ∀ p, rc_count Q e o p → IntrinsicSum Q p e d → comparisonLaw t d R C J) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C W Y, basic d R C → (∀ F, C F → binary d R F) →
            takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
              ∀ p, rc_count Q e o p → IntrinsicSum Q p e d →
                inquiryLaw t d R C W Y i j (cellTests W Y) p ∧
                inquiryLaw t d R C W Y i j (rowTests W Y i j) p ∧
                inquiryLaw t d R C W Y i j (markTests d R) p) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → contactBase d R) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e d) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ B, coversDepth t B → ∀ P,
          works t P (byDepth contactCheck) B ∧ works t P (byDepth contactMake) B ∧
            works t P (byDepth contactDecide) B) ∧
       (∀ t L H K, passesTo t L H K →
          ∃ B, generated L B ∧ works t (fun _ d R _ m S V => H d R m S V e) (byDepth K) B) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ L,
          (passesTo t L contactCheck contactMake → primitiveScale t L) ∧
          (passesTo t L contactCheck contactDecide → primitiveScale t L) ∧
          (passesTo t L contactMake contactCheck → primitiveScale t L)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ L,
          (passesTo t L contactCheck contactMake ↔ primitiveScale t L) ∧
          (passesTo t L contactCheck contactDecide ↔ primitiveScale t L) ∧
          (passesTo t L contactMake contactCheck ↔ primitiveScale t L) ∧
          (contactSame t L ↔ primitiveScale t L)) ∧
       (∃ t, IntrinsicSum Q e e t ∧
          (∀ n d, rpow_at Q e o t n d → ∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            ∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧ bothOrders d R (oneSource d R) j ∧
              inquiryLaw t d R (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e j (allTests d R) p ∧
              inquiryLaw t d R (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e j
                (rowTests (raw d R) (fun F => flip (raw d R F)) e j) p) ∧
          (∀ R, SameViews Q R → ∀ L,
            (contactSame t L ↔ coversWidth t R L) ∧
            (passesTo t L contactCheck contactMake ↔ coversWidth t R L) ∧
            (passesTo t L contactMake contactCheck ↔ coversWidth t R L) ∧
            (passesTo t L contactCheck contactDecide ↔ coversWidth t R L) ∧
            (contactSame t L ↔ primitiveSame t L)) ∧
          ∀ R, SameViews Q R → ¬ contactSame t (computed (parentSize t R)) ∧
            contactSame t (computed (inputSize t R))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (∀ F G, oneSource d R F → oneSource d R G →
              (equal (raw d R F) (raw d R G) ↔ sameOn d R F G)) ∧
            (∀ T, contactRecords d R T ↔ ∃ F, oneSource d R F ∧ equal (raw d R F) T) ∧
            ∀ m, IntrinsicSum Q d e m → indexed m (contactRecords d R)) ∧
       (∀ a b c, rc_count Q e o a → IntrinsicSum Q a e b → rc_count Q e o c →
          (¬ ro_less Q e o c b ↔ ro_less Q e o a c)) ∧
       (∀ t n d j, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q n e j →
          ∀ R, SameViews Q R → ∀ r, contactSize t R n r ↔ SameRow Q r j) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R → ∀ B,
          generated (computed (contactSize t R)) B → generated (computed (parentSize t R)) B) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R → ∀ B,
          generated (computed (contactSize t R)) B → exceeds t R B) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          ∃ P, atScale t (computed (contactSize t R)) P contactCheck ∧
            ¬ atScale t (computed (contactSize t R)) P contactMake ∧
            ¬ atScale t (computed (contactSize t R)) P contactDecide) ∧
       (∃ t, IntrinsicSum Q e e t ∧
          ∀ R, SameViews Q R →
            (∀ n d, rpow_at Q e o t n d → ∃ j m, IntrinsicSum Q n e j ∧ IntrinsicSum Q d e m ∧
              indexed m (contactRecords d R) ∧
              (∀ F G, oneSource d R F → oneSource d R G →
                (equal (raw d R F) (raw d R G) ↔ sameOn d R F G)) ∧
              (∀ T, contactRecords d R T ↔ ∃ F, oneSource d R F ∧ equal (raw d R F) T) ∧
              ∀ k, (parentSize t R n k ↔ SameRow Q k n) ∧ (contactSize t R n k ↔ SameRow Q k j)) ∧
            (∀ B, generated (computed (contactSize t R)) B → exceeds t R B) ∧
            (∃ P, atScale t (computed (contactSize t R)) P contactCheck ∧
              ¬ atScale t (computed (contactSize t R)) P contactMake ∧
              ¬ atScale t (computed (contactSize t R)) P contactDecide) ∧
            ¬ contactSame t (computed (contactSize t R))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ H, binary d R H → productTests d R (fun F => ∃ A, level d R A ∧ H A ∧ F A)) ∧
       (∀ d R l A k S T, binary d R (level l A) →
          (∀ U, (level l A U ↔ level k S U ∨ level k T U) ∧
            (level k S U → ¬ level k T U)) →
          binary d R (level k S) ∧ binary d R (level k T)) ∧
       (∀ d R i j B (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop), rc_count Q e o i → IntrinsicSum Q i e j → productTests d R B →
          delivers (oneSource d R) (productTests d R) i (fun F T => B F → L F T) →
          delivers (oneSource d R) (productTests d R) i (fun F T => ¬ B F → L F T) →
          delivers (oneSource d R) (productTests d R) j L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ L, answersAt d R (oneSource d R) L →
            ∀ i b, rpow_at Q e o t i b → ∀ S, SameViews Q S →
              (∀ U, level b S U → level d R U) → binary d R (level b S) →
              delivers (oneSource d R) (productTests d R) i (fun F T => finds b S F → L F T)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j → ∀ L, soluble d R L →
              delivers (oneSource d R) (productTests d R) j L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j →
              tasks t d R (fun m S V => productCheck d R m S V j ∧
                productMake d R m S V j ∧ productDecide d R m S V j)) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ R, SameViews Q R →
          (∃ P, atScale t (computed (contactSize t R)) P contactCheck ∧
            ¬ atScale t (computed (contactSize t R)) P contactMake ∧
            ¬ atScale t (computed (contactSize t R)) P contactDecide) ∧
          (∀ P, works t P (byDepth productCheck) (baseBudget (contactSize t R)) ∧
            works t P (byDepth productMake) (baseBudget (contactSize t R)) ∧
            works t P (byDepth productDecide) (baseBudget (contactSize t R))) ∧
          ∀ P, atScale t (computed (contactSize t R)) P productCheck ∧
            atScale t (computed (contactSize t R)) P productMake ∧
            atScale t (computed (contactSize t R)) P productDecide) ∧
       (∀ x, IntrinsicSum Q e e x → ∃ y z, triangle x y z) ∧
       (∃ x, IntrinsicSum Q e e x ∧ (∃ y z, triangle x y z) ∧
          ∀ a b c, triangle a b c →
            (¬ ∃ u, Q a u ∧ Q b u ∧ Q c u) ∧
            ∀ B : X → Prop, ¬ ((B a ↔ ¬ B b) ∧ (B b ↔ ¬ B c) ∧ (B c ↔ ¬ B a))) ∧
       (∀ d R T, named T → oneSource d R (fun A => contact A T) ∧
          ∀ A, level d R A → (contact A T ↔ equal A T)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ J, normalized d Q J → ∀ U, named U → equal (J U) (atStage t n U)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          normalized d Q (atStage t n) ∧
          ∃ J, cycles n J ∧ ∀ U, named U → equal (J U) (atStage t n U)) ∧
       (∀ t, IntrinsicSum Q e e t →
          (∀ U, named U → equal (atStage t o U) U) ∧
          ∀ h, rc_count Q e o h → (∀ U, named U → named (atStage t h U)) ∧
            ∀ j, IntrinsicSum Q h e j → ∀ U, named U →
              equal (atStage t j U) (tie Q (atStage t h U))) ∧
       (∀ S, SameViews Q S → ∃ j, Contact.A Q e j ∧ S e j ∧
          ∀ t h b, rpow_at Q e o t h b →
            ∀ U, atStage t h U e j ↔ level b S U) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ J, cycles n J → ∀ i j, (∀ U, named U → ¬ J U i j) ∨
            ∃ S, SameViews Q S ∧ ∀ U, named U → (J U i j ↔ level d S U)) ∧
       (∀ d R b S, (∀ A, level b S A → level d R A) →
          ∀ F T, appears d R F T → (level b S T ↔ ∃ A, level d R A ∧ level b S A ∧ F A)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R J, (∀ B, J B → respectsMarks d R B) →
          ∀ h V, inquiries (oneSource d R) J h V →
          ∀ b, rpow_at Q e o t h b → ∀ S, SameViews Q S →
            ∃ code : ((X → X → Prop) → Prop) → X → X → Prop,
              (∀ F, oneSource d R F → level b S (code F)) ∧
              ∀ F G, oneSource d R F → oneSource d R G →
                (sameOn d R F G → equal (code F) (code G)) ∧
                (equal (code F) (code G) → equal (V F) (V G))) ∧
       (∀ d R J i j B, (∀ U, named U → named (J U)) → observes d R J i j B → respectsMarks d R B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (∀ T, named T → level d R T ∨ ¬ level d R T) ∧
            ∀ B, sourceTests t d R B → respectsMarks d R B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ J i j B, (∀ U, blank U → blank (J U)) → observes d R J i j B →
             ∀ T, named T → J T i j → level d R T) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ h b, rpow_at Q e o t h b → ∀ J, cycles h J → ∀ i j B,
            observes d R J i j B →
              (∀ F, oneSource d R F → ¬ B F) ∨
              ∃ S, SameViews Q S ∧ (∀ A, level b S A → level d R A) ∧
                ¬ ro_less Q e o n h ∧
                (∀ F, oneSource d R F → (B F ↔ ∃ A, level d R A ∧ level b S A ∧ F A)) ∧
                ∃ z, Contact.A Q e z ∧ observes d R (atStage t h) e z B) ∧
       (∀ d R S, SameViews Q S → ∃ j, Contact.A Q e j ∧
          ∀ t h b, rpow_at Q e o t h b → (∀ A, level b S A → level d R A) →
            observes d R (atStage t h) e j (fun F => ∃ A, level d R A ∧ level b S A ∧ F A)) ∧
       (∀ t d R h L, returnsFrom t d R h L → delivers (oneSource d R) (sourceTests t d R) h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ i j B (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop), rc_count Q e o i → IntrinsicSum Q i e j → reading t d R i B →
              returnsFrom t d R i (fun F T => B F → L F T) →
              returnsFrom t d R i (fun F T => ¬ B F → L F T) → returnsFrom t d R j L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ L, answersAt d R (oneSource d R) L →
            ∀ i b, rpow_at Q e o t i b → ∀ S, SameViews Q S →
              (∀ U, level b S U → level d R U) →
              returnsFrom t d R i (fun F T => finds b S F → L F T)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ L, labelsHere d R L → answersAt d R (oneSource d R) L ∧ misses d R (oneSource d R) L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j → ∀ L, labelsHere d R L → returnsFrom t d R j L) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ d R J, (∀ B, J B → respectsMarks d R B) →
          ∀ h L, rc_count Q e o h → delivers (oneSource d R) J h L → labelsHere d R L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j → ∀ L,
              (labelsHere d R L ↔ returnsFrom t d R j L) ∧
              (returnsFrom t d R j L ↔
                ∃ J h, (∀ B, J B → respectsMarks d R B) ∧ rc_count Q e o h ∧ delivers (oneSource d R) J h L)) ∧
       (∀ d R, (∀ U, contactRecords d R U → named U) ∧
          ∀ U V, contactRecords d R U → contactRecords d R V →
            (sameOn d R (fun A => contact A U) (fun A => contact A V) ↔ equal U V)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j → ∀ J, (∀ B, J B → respectsMarks d R B) →
              ∀ h, rc_count Q e o h → delivers (oneSource d R) J h (appears d R) →
                ¬ ro_less Q e o h j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j →
              returnsFrom t d R j (appears d R) ∧
              ∀ J, (∀ B, J B → respectsMarks d R B) →
                ∀ h, rc_count Q e o h → delivers (oneSource d R) J h (appears d R) →
                  ¬ ro_less Q e o h j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ h J, cycles h J → ∀ i j, settles d R J i j ↔
              ∀ U, named U → (J U i j ↔ level d R U)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (∃ j, Contact.A Q e j ∧ observes d R (atStage t n) e j (finds d R)) ∧
            ∀ h, (∃ J i j, cycles h J ∧ settles d R J i j) ↔ SameRow Q h n) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ u R B, (∃ J i j, cycles n J ∧ observes u R J i j B) ↔ reading t u R n B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j, IntrinsicSum Q n e j → tasks t d R (fun m S V =>
              sourceCheck t d R m S V j ∧ sourceMake t d R m S V j ∧ sourceDecide t d R m S V j)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          (∀ P, works t P (byDepth (sourceCheck t)) (baseBudget (contactSize t R)) ∧
            works t P (byDepth (sourceMake t)) (baseBudget (contactSize t R)) ∧
            works t P (byDepth (sourceDecide t)) (baseBudget (contactSize t R))) ∧
          ∀ P, atScale t (computed (contactSize t R)) P (sourceCheck t) ∧
            atScale t (computed (contactSize t R)) P (sourceMake t) ∧
            atScale t (computed (contactSize t R)) P (sourceDecide t)) ∧
       (∃ t, IntrinsicSum Q e e t ∧
          (∀ U, named U → equal (atStage t o U) U) ∧
          (∀ h, rc_count Q e o h → (∀ U, named U → named (atStage t h U)) ∧
            ∀ j, IntrinsicSum Q h e j → ∀ U, named U →
              equal (atStage t j U) (tie Q (atStage t h U))) ∧
          ∀ R, SameViews Q R →
            (∀ n d, rpow_at Q e o t n d →
              (∃ x, Contact.A Q e x ∧ observes d R (atStage t n) e x (finds d R)) ∧
              (∀ h, (∃ J i j, cycles h J ∧ settles d R J i j) ↔ SameRow Q h n) ∧
              ∃ j, IntrinsicSum Q n e j ∧ contactSize t R n j ∧
                returnsFrom t d R j (appears d R) ∧
                (∀ J, (∀ B, J B → respectsMarks d R B) →
                  ∀ h, rc_count Q e o h → delivers (oneSource d R) J h (appears d R) →
                    ¬ ro_less Q e o h j) ∧
                ∀ L, returnsFrom t d R j L ↔
                  ∃ J h, (∀ B, J B → respectsMarks d R B) ∧ rc_count Q e o h ∧
                    delivers (oneSource d R) J h L) ∧
            (∃ P, atScale t (computed (contactSize t R)) P contactCheck ∧
              ¬ atScale t (computed (contactSize t R)) P contactMake ∧
              ¬ atScale t (computed (contactSize t R)) P contactDecide) ∧
            ∀ P, atScale t (computed (contactSize t R)) P (sourceCheck t) ∧
              atScale t (computed (contactSize t R)) P (sourceMake t) ∧
              atScale t (computed (contactSize t R)) P (sourceDecide t)) ∧
       (∀ d, rc_count Q e o d → ∀ R, SameViews Q R → ∀ i j,
            (∀ F, ¬ raw d R F i j) ∨ ∃ A, level d R A ∧ ∀ F, stable F → (raw d R F i j ↔ F A)) ∧
       (∀ d R U V, fixedLive U → poolImage d R V →
          poolImage d R (fun F => ReadThrough Q (U F) (V F))) ∧
       (∀ d R W, poolForm d R W → poolForm d R (fun F => flip (W F))) ∧
       (∀ d R W, fixedLive W ∨ poolImage d R W → rightRow W) ∧
       (∀ d R U V, poolImage d R U → rightRow V →
          onlySingle d R (fun F => ReadThrough Q (U F) (V F))) ∧
       (∀ d R U V, poolForm d R U → poolForm d R V →
          poolForm d R (fun F => ReadThrough Q (U F) (V F))) ∧
       (∀ d R W, poolTerm d R W → poolForm d R W) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ F, binary d R F →
            (finds d R F ∨ ¬ finds d R F) ∧ (sparse d R F ∨ ¬ sparse d R F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧
            ∀ F, binary d R F → (diag (raw d R F) e j ↔ sparse d R F ∧ finds d R F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            (∀ B, markTests d R B → poolTests d R B) ∧
            poolTests d R (fun F => sparse d R F ∧ finds d R F) ∧
            ∀ F, binary d R F →
              (sparse d R F ∧ finds d R F) ∨ ¬ (sparse d R F ∧ finds d R F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ B, poolTests d R B → splits d R B) ∧
       (∀ d R C J, C off → (∀ F, C F → binary d R F) → (∀ B, J B → splits d R B) →
          ∀ h V, inquiries C J h V → guards d R C h V) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h →
            (poolBound d R (binary d R) h ↔ ¬ ro_less Q e o h d)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            ∀ h, rc_count Q e o h → delivers C (poolTests d R) h (returnBit d R) → poolBound d R C h) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C h L,
            delivers C (markTests d R) h L → delivers C (poolTests d R) h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, (∀ F, C F → binary d R F) →
            ∀ h, rc_count Q e o h → poolBound d R C h → delivers C (poolTests d R) h (returnBit d R)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h →
            (∀ C, basic d R C → (∀ F, C F → binary d R F) →
              (delivers C (poolTests d R) h (returnBit d R) ↔ poolBound d R C h)) ∧
            (delivers (binary d R) (poolTests d R) h (returnBit d R) ↔ ¬ ro_less Q e o h d) ∧
            inputSize t R n d) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R,
          (∀ A, level d R A → ∃ U V, level m R U ∧ level m R V ∧ root A U ∧ root A V ∧
            ¬ equal U V ∧ ∀ W, root A W → equal U W ∨ equal V W) ∧
          ∀ F, binary d R F → binary m R (siblings F) ∧
            (finds m R (siblings F) ↔ finds d R F) ∧
            (sparse m R (siblings F) ↔ ¬ finds d R F)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R A, level d R A →
          (∃ j, Contact.A Q e j ∧ ∀ F, binary d R F → (raw d R F e j ↔ F A)) ∧
          ∀ U, root A U → ∃ j, Contact.A Q e j ∧
            ∀ F, binary d R F → (bothChildren m R F e j ↔ F A)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R F G, binary d R F → binary d R G →
          (equal (bothChildren m R F) (bothChildren m R G) ↔ sameOn d R F G) ∧
          (equal (raw d R F) (raw d R G) ↔ sameOn d R F G)) ∧
       (∀ d, rc_count Q e o d → ∀ R, SameViews Q R → ∀ B, childTests d R B →
          (∀ F, binary d R F → B F) ∨ (∀ F, binary d R F → ¬ B F) ∨
          ∃ A, level d R A ∧ ∀ F, binary d R F → (B F ↔ F A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ C, (∀ F, C F → binary d R F) →
            readsParents d R C (childTests d R)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R, SameViews Q R →
          (∀ i j, (∀ F, binary d R F → ¬ raw d R F i j) ∨
            ∃ k, Contact.A Q e k ∧ ∀ F, binary d R F → (raw d R F i j ↔ bothChildren m R F e k)) ∧
          (∀ i j, (∀ F, binary d R F → ¬ bothChildren m R F i j) ∨
            ∃ k, Contact.A Q e k ∧ ∀ F, binary d R F → (bothChildren m R F i j ↔ raw d R F e k))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R W, poolTerm m R W →
          (fixedLive W ∨ ∀ F, binary d R F → ¬ SameViews Q (W (siblings F))) ∧
          ∀ F G, binary d R F → binary d R G → named (W (siblings F)) → named (W (siblings G)) →
            equal (W (siblings F)) (W (siblings G))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ m, IntrinsicSum Q d d m →
            ¬ ∃ W, poolTerm m R W ∧ ∀ F, oneSource d R F →
              equal (W (siblings F)) (raw d R F)) ∧
       (∀ h J, cycles h J → ∀ d R, poolTerm d R (fun F => J (raw d R F))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h → ∀ B, reading t d R h B →
            ∃ E, poolTests d R E ∧ ∀ F, oneSource d R F → (E F ↔ B F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h L,
            returnsFrom t d R h L → delivers (oneSource d R) (poolTests d R) h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h → ∀ L,
            delivers (oneSource d R) (childTests d R) h L ↔
            delivers (oneSource d R) (allTests d R) h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j, IntrinsicSum Q n e j →
            tasks t d R (fun m S V =>
              (parentCheck d R m S V j ∧ parentMake d R m S V j ∧ parentDecide d R m S V j) ∧
              ∀ h, rc_count Q e o h →
                (childCheck d R m S V h ↔ contactCheck d R m S V h) ∧
                (childMake d R m S V h ↔ contactMake d R m S V h) ∧
                (childDecide d R m S V h ↔ contactDecide d R m S V h))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          (∀ P, atScale t (computed (contactSize t R)) P parentCheck ∧
            atScale t (computed (contactSize t R)) P parentMake ∧
            atScale t (computed (contactSize t R)) P parentDecide) ∧
          ∃ P, atScale t (computed (contactSize t R)) P childCheck ∧
            ¬ atScale t (computed (contactSize t R)) P childMake ∧
            ¬ atScale t (computed (contactSize t R)) P childDecide) ∧
       (∃ t, IntrinsicSum Q e e t ∧ ∀ R, SameViews Q R →
          (∀ n d, rpow_at Q e o t n d →
            (∀ h, rc_count Q e o h →
              (∀ C, basic d R C → (∀ F, C F → binary d R F) →
                (delivers C (poolTests d R) h (returnBit d R) ↔ poolBound d R C h)) ∧
              (delivers (binary d R) (poolTests d R) h (returnBit d R) ↔ ¬ ro_less Q e o h d) ∧
              inputSize t R n d) ∧
            ∃ m j, IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧ contactSize t R n j ∧
              (∀ F G, binary d R F → binary d R G →
                (equal (bothChildren m R F) (bothChildren m R G) ↔ equal (raw d R F) (raw d R G))) ∧
              (∀ i k, (∀ F, binary d R F → ¬ raw d R F i k) ∨
                ∃ x, Contact.A Q e x ∧ ∀ F, binary d R F → (raw d R F i k ↔ bothChildren m R F e x)) ∧
              (∀ i k, (∀ F, binary d R F → ¬ bothChildren m R F i k) ∨
                ∃ x, Contact.A Q e x ∧ ∀ F, binary d R F → (bothChildren m R F i k ↔ raw d R F e x)) ∧
              (¬ ∃ W, poolTerm m R W ∧ ∀ F, oneSource d R F → equal (W (siblings F)) (raw d R F)) ∧
              (∀ B, childTests d R B →
                (∀ F, binary d R F → B F) ∨ (∀ F, binary d R F → ¬ B F) ∨
                ∃ A, level d R A ∧ ∀ F, binary d R F → (B F ↔ F A)) ∧
              tasks t d R (fun b S V =>
                parentCheck d R b S V j ∧ parentMake d R b S V j ∧ parentDecide d R b S V j)) ∧
          (∀ P, atScale t (computed (contactSize t R)) P parentCheck ∧
            atScale t (computed (contactSize t R)) P parentMake ∧
            atScale t (computed (contactSize t R)) P parentDecide) ∧
          ∃ P, atScale t (computed (contactSize t R)) P childCheck ∧
            ¬ atScale t (computed (contactSize t R)) P childMake ∧
            ¬ atScale t (computed (contactSize t R)) P childDecide) ∧
       ((∀ U, SameViews Q U → equal (memberSquare U) (square U)) ∧
        (∀ F T, equal T (mergedTables F) → ∀ i j,
          memberSquare T i j ↔ ∃ U, F U ∧ memberSquare U i j) ∧
        respectsPools memberSquare ∧
        ∀ H, respectsPools H → ∀ F, (∀ U, F U → SameViews Q U) →
          ∀ T, equal T (mergedTables F) → equal (H T) (memberSquare T)) ∧
       (∀ H, respectsPools H → ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R F T, equal T (raw m R F) → equal (H T) (raw d R (lowerMarks F))) ∧
       (∀ H, respectsPools H → ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R F, stable F → equal (H (bothChildren m R F)) (raw d R F)) ∧
       (∀ H, respectsPools H → ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R F, binary m R F →
            equal (H (raw m R F)) (raw d R (lowerMarks F)) ∧
            (equal (bothChildren m R (lowerMarks F)) (raw m R F) ↔ invariantMarks m R F (Links K))) ∧
       (∀ H, respectsPools H → ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
          ∀ R A, level d R A → ∃ i j k, Contact.A Q e i ∧ Contact.A Q e j ∧ Contact.A Q e k ∧
            ∀ F, stable F →
              (H (raw m R F) e i ↔ lowerMarks F A) ∧
              (lowerMarks F A ↔ raw m R F e j ∨ raw m R F e k)) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R A, level d R A →
          ¬ poolTests m R (fun F => lowerMarks F A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ H, respectsPools H → ∃ J, memberSteps H n J ∧
            ∀ R, SameViews Q R → ∀ F T, equal T (raw d R F) →
              ∀ i j, J T i j ↔ finds d R F ∧ R i j) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ H, respectsPools H → ∀ h J, memberSteps H h J →
          ∃ b, rpow_at Q e o t h b ∧ ∀ U, SameViews Q U → level b (J U) U) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ H, respectsPools H → ∀ h J, memberSteps H h J →
            ∀ i j, (∀ A, level d R A → J (raw d R (point A)) i j) → ¬ ro_less Q e o h n) ∧
       (∃ H, respectsPools H ∧
          (∀ G, respectsPools G → ∀ F, (∀ U, F U → SameViews Q U) →
            ∀ T, equal T (mergedTables F) → equal (G T) (H T)) ∧
          (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
            ∃ J, memberSteps H n J ∧ ∀ R, SameViews Q R →
              (∀ F T, equal T (raw d R F) → ∀ i j, J T i j ↔ finds d R F ∧ R i j) ∧
              (∃ j, Contact.A Q e j ∧ ∀ F, J (raw d R F) e j ↔ finds d R F) ∧
              ∀ G, respectsPools G → ∀ h V, memberSteps G h V →
                ∀ i j, (∀ A, level d R A → V (raw d R (point A)) i j) → ¬ ro_less Q e o h n) ∧
          ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R,
            (∀ F, stable F → equal (H (bothChildren m R F)) (raw d R F)) ∧
            (∀ F, binary m R F →
              (equal (bothChildren m R (lowerMarks F)) (raw m R F) ↔ invariantMarks m R F (Links K))) ∧
            ∀ A, level d R A →
              (∃ i j k, Contact.A Q e i ∧ Contact.A Q e j ∧ Contact.A Q e k ∧
                ∀ F, stable F →
                  (H (raw m R F) e i ↔ lowerMarks F A) ∧
                  (lowerMarks F A ↔ raw m R F e j ∨ raw m R F e k)) ∧
              ¬ poolTests m R (fun F => lowerMarks F A)) ∧
       (∀ A, SameViews Q A → ∀ i j, move A i j → sameKind i j) ∧
       (∀ S, flat S → (∀ i j, move S i j → Origin Q j) ∧
          ∀ i, (∀ j, ¬ S i j) ∨ (∃ j, S i j)) ∧
       ((blocked (SameRow Q) ∧ blocked (Contact.A Q))) ∧
       (∀ A B, SameViews Q A → blocked B → blocked (ReadThrough Q A B)) ∧
       (∀ A B, SameViews Q A → flat B → equal (ReadThrough Q A B) B) ∧
       (∀ d R W, matchForm d R W → matchForm d R (fun F => flip (W F))) ∧
       (∀ d R W, poolImage d R W → ∀ F,
          (¬ finds d R F → ∀ i z, move (W F) i z ↔ Origin Q z) ∧
          (finds d R F → ¬ sparse d R F →
            ∀ i z, move (W F) i z ↔ Origin Q i ∧ Origin Q z)) ∧
       (∀ d R W, poolImage d R W ∨ steady d R W →
          ∀ C, batch d R C → ∃ I, kindBit I ∧
          ∀ F, C F → ∀ i z, move (W F) i z ↔ I i ∧ Origin Q z) ∧
       (∀ d R W, matchForm d R W →
          ∀ C, batch d R C → ∃ I, kindBit I ∧
          ∀ F, C F → ∀ z, Origin Q z → ∀ j, W F z j ↔ I j) ∧
       (∀ d R U V, matchForm d R U → matchForm d R V →
          matchForm d R (fun F => ReadThrough Q (U F) (V F))) ∧
       (∀ d R W, matchTerm d R W → matchForm d R W) ∧
       (∀ T i,
          (∀ z, ReadThrough Q T (SameRow Q) i z ↔ move T i z) ∧
          (∀ S j, ReadThrough Q T S i j ↔ ∃ z, ReadThrough Q T (SameRow Q) i z ∧ S z j) ∧
          (ReadThrough Q T (SameRow Q) i o ↔ ∀ k, ¬ T i k) ∧
          (ReadThrough Q (ReadThrough Q T (SameRow Q)) (SameRow Q) i o ↔ ¬ ∃ z, move T i z)) ∧
       (∀ d R F,
          (ReadThrough Q (raw d R F) (SameRow Q) e o ↔ ¬ finds d R F) ∧
          (ReadThrough Q (ReadThrough Q (raw d R F) (SameRow Q)) (SameRow Q) e o ↔ ¬ sparse d R F)) ∧
       (∀ d, rc_count Q e o d → ∀ R, SameViews Q R →
          ∀ C, (∀ F, C F → binary d R F) → splitTests d R C (matchTests d R)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            matchTests d R (fun F => ¬ finds d R F) ∧ matchTests d R (finds d R)) ∧
       (∀ d R C h L, delivers C (childTests d R) h L → delivers C (matchTests d R) h L) ∧
       (∀ d R C J, basic d R C → (∀ F, C F → binary d R F) →
          splitTests d R C J → ∀ h V, inquiries C J h V →
            ∃ H k T, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧
              ¬ ro_less Q e o h k ∧ indexed k H ∧
              ∀ F, C F → finds d R F → (∀ A, H A → ¬ F A) → equal T (V F)) ∧
       (∀ d R b S, rc_count Q e o b → SameViews Q S →
          (∀ A, level b S A → level d R A) → legal d R d R (portion b S) ∧
          ∀ A, level d R A → level b S A ∨ ¬ level b S A) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ¬ SameRow Q n o → ∀ R, SameViews Q R → ∃ b j S T,
            rpow_at Q e o t j b ∧ IntrinsicSum Q b b d ∧ SameViews Q S ∧ SameViews Q T ∧
            ∀ A, (level d R A ↔ level b S A ∨ level b T A) ∧ ¬ (level b S A ∧ level b T A)) ∧
       (∀ d, rc_count Q e o d → ∀ R b S, (∀ A, level b S A → level d R A) →
          ∀ B, markTests b S B → matchTests d R B) ∧
       (∀ C J B, J B → delivers C J e (markedBit B)) ∧
       (∀ d, rc_count Q e o d → ∀ R b S, rc_count Q e o b → SameViews Q S →
          (∀ A, level b S A → level d R A) → legal d R d R (portion b S) ∧
          matchCheck d R d R (portion b S) e) ∧
       (∀ d, rc_count Q e o d → ∀ R b S, (∀ A, level b S A → level d R A) →
          ∀ h, rc_count Q e o h → ∀ L, plan b S (oneSource d R) h L →
            delivers (oneSource d R) (matchTests d R) h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j b, rpow_at Q e o t j b → ∀ S, SameViews Q S →
              (∀ A, level b S A → level d R A) → ∀ h, rc_count Q e o h →
              (¬ ro_less Q e o h b → matchDecide d R d R (portion b S) h) ∧
              ∀ p, IntrinsicSum Q p e b → ¬ ro_less Q e o h p →
                matchMake d R d R (portion b S) h) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ h, rc_count Q e o h → ∀ L, delivers (oneSource d R) (matchTests d R) h L →
              unseen d R h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j b, rpow_at Q e o t j b → ∀ S, SameViews Q S →
              (∀ A, level b S A → level d R A) →
              ∀ p, rc_count Q e o p → IntrinsicSum Q p e b →
              ∀ h, rc_count Q e o h →
                (matchMake d R d R (portion b S) h ↔ ¬ ro_less Q e o h p)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            ∀ j b, rpow_at Q e o t j b → ∀ S T, SameViews Q S → SameViews Q T →
            halves d R b S T → ∀ h, rc_count Q e o h →
              (matchDecide d R d R (portion b S) h ↔ ¬ ro_less Q e o h b)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R →
            matchDecide d R d R identityTask e ∧
            (¬ SameRow Q n o → ∃ b j p S T, rpow_at Q e o t j b ∧ IntrinsicSum Q b b d ∧
              rc_count Q e o p ∧ IntrinsicSum Q p e b ∧ SameViews Q S ∧ SameViews Q T ∧
              halves d R b S T ∧ legal d R d R (portion b S) ∧ matchCheck d R d R (portion b S) e ∧
              ∀ h, rc_count Q e o h →
                (matchDecide d R d R (portion b S) h ↔ ¬ ro_less Q e o h b) ∧
                (matchMake d R d R (portion b S) h ↔ ¬ ro_less Q e o h p))) ∧
       (∀ k a m p b d, rc_count Q e o k → IntrinsicSum Q k e a → IntrinsicSum Q a a m →
          rc_count Q e o p → IntrinsicSum Q p e b → IntrinsicSum Q b b d →
          ro_less Q e o m d → ro_less Q e o k p) ∧
       (∀ L B, generated L B →
          generated L (twiceNext B) ∧
          ∀ n k h, rc_count Q e o k → rc_count Q e o h → B n k h →
            ∃ a m z, IntrinsicSum Q k e a ∧ IntrinsicSum Q a a m ∧
              rc_count Q e o m ∧ rc_count Q e o z ∧ twiceNext B n m z) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R → ∀ B,
          generated (computed (contactSize t R)) B →
          ∃ n d V, rpow_at Q e o t n d ∧ legal d R d R V ∧ matchCheck d R d R V e ∧
            ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h →
              ¬ matchMake d R d R V k ∧ ¬ matchDecide d R d R V k) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          ∃ P, atScale t (computed (contactSize t R)) P matchCheck ∧
            ¬ atScale t (computed (contactSize t R)) P matchMake ∧
            ¬ atScale t (computed (contactSize t R)) P matchDecide) ∧
       (∀ B, ((∀ T i z, ReadThrough Q T B i z ↔ move T i z) ↔
          equal (ReadThrough Q Q B) (SameRow Q)) ∧
          ((∀ i j, SameRow Q i j → ∀ z, B i z ↔ B j z) →
            ((∀ T i z, ReadThrough Q T B i z ↔ move T i z) ↔ equal B (SameRow Q)))) ∧
       (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R F, binary d R F →
          (∀ z, move (bothChildren m R F) e z ↔ ¬ finds d R F ∧ Origin Q z) ∧
          ∀ B j, ReadThrough Q (bothChildren m R F) B e j ↔
            ¬ finds d R F ∧ ∃ z, Origin Q z ∧ B z j) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          (∀ n d, rpow_at Q e o t n d →
            matchTests d R (fun F => ¬ finds d R F) ∧ matchTests d R (finds d R) ∧
            splitTests d R (binary d R) (matchTests d R) ∧
            matchDecide d R d R identityTask e ∧
            (¬ SameRow Q n o → ∃ b j p S T, rpow_at Q e o t j b ∧ IntrinsicSum Q b b d ∧
              rc_count Q e o p ∧ IntrinsicSum Q p e b ∧ SameViews Q S ∧ SameViews Q T ∧
              halves d R b S T ∧ legal d R d R (portion b S) ∧ matchCheck d R d R (portion b S) e ∧
              ∀ h, rc_count Q e o h →
                (matchDecide d R d R (portion b S) h ↔ ¬ ro_less Q e o h b) ∧
                (matchMake d R d R (portion b S) h ↔ ¬ ro_less Q e o h p))) ∧
          ∃ P, atScale t (computed (contactSize t R)) P parentCheck ∧
            atScale t (computed (contactSize t R)) P parentMake ∧
            atScale t (computed (contactSize t R)) P parentDecide ∧
            atScale t (computed (contactSize t R)) P matchCheck ∧
            ¬ atScale t (computed (contactSize t R)) P matchMake ∧
            ¬ atScale t (computed (contactSize t R)) P matchDecide) ∧
       (∀ x t, Q x t → ∃ u v, Q x u ∧ Q x v ∧
          ¬ SameRow Q t u ∧ ¬ SameRow Q t v ∧ ¬ SameRow Q u v) ∧
       (∀ x y t u v, Q x t → Q x u → Q x v → gate y t → gate y u → gate y v →
          ¬ SameRow Q t u → ¬ SameRow Q t v → ¬ SameRow Q u v →
          SameRow Q x y ∨ IntrinsicSum Q x y o) ∧
       (∀ x y, (∃ t, Q x t) → (∀ i, Q x i → gate y i) →
          SameRow Q x y ∨ IntrinsicSum Q x y o) ∧
       (∀ x y, SameRow gate x y ↔ SameRow Q x y ∨ IntrinsicSum Q x y o) ∧
       (∀ x y, Contact.A gate x y ↔ Contact.A Q x y) ∧
       (∀ i j, (gate i j → gate j i) ∧ (twin Q i j ↔ gate i j)) ∧
       (∀ i j, Q i j → ¬ Links K i j) ∧
       (∀ i j, gate i j → ∃ z, SameRow gate j z ∧ Q i z) ∧
       (∀ x y t u v, gate x t → gate x u → gate x v → gate y t → gate y u → gate y v →
          ¬ SameRow gate t u → ¬ SameRow gate t v → ¬ SameRow gate u v → SameRow gate x y) ∧
       (∀ x t u, gate x t → gate x u → ¬ SameRow gate t u →
          ∃ y, gate y t ∧ gate y u ∧ ¬ SameRow gate x y) ∧
       (∀ x, (∃ j, gate x j) →
          ∃ t u v, gate x t ∧ gate x u ∧ gate x v ∧ ¬ SameRow gate t u ∧
            ¬ SameRow gate t v ∧ ¬ SameRow gate u v ∧
            ∃ y, gate y t ∧ gate y u ∧ ¬ SameRow gate x y) ∧
       (∀ A B, (SameViews gate A ∨ blank A) → (SameViews gate B ∨ blank B) →
          ∀ i j, ReadThrough gate A B i j ↔
            ∃ z t u v, A i t ∧ A i u ∧ A i v ∧ gate z t ∧ gate z u ∧ gate z v ∧
              ¬ SameRow gate t u ∧ ¬ SameRow gate t v ∧ ¬ SameRow gate u v ∧ B z j) ∧
       (∀ U i x, move U i x → ∀ j, twin U i j ↔ gate x j) ∧
       (∀ U, SameViews Q U → SameViews gate (twin U)) ∧
       (∀ U, SameViews Q U → ∀ B,
          ((∀ i j, Q i j → B i j) ∧ SameViews B (twin U) ↔ equal B gate)) ∧
       (∀ U V, SameViews Q U → SameViews Q V →
          equal (ReadThrough gate (twin U) (twin V)) (twin (ReadThrough Q U V))) ∧
       (∀ A B C E, represents A B → represents C E →
          represents (ReadThrough Q A C) (ReadThrough gate B E)) ∧
       (∀ A B, represents A B → represents (flip A) (flip B)) ∧
       (∀ A B, represents A B ↔
          named A ∧ ∀ i j, B i j ↔ ∃ U, root A U ∧ U i j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ m, IntrinsicSum Q d d m →
            ∀ F, oneSource d R F → represents (raw d R F) (bothChildren m R F)) ∧
       (∀ U, SameViews Q U → ∀ i j, U i j → ∀ A B, represents A B →
          (B i j ↔ equal (ReadThrough Q U U) A)) ∧
       (∀ i j,
          (∃ x y, ∀ A B, represents A B → (A i j ↔ B x y)) ∧
          (∃ x y, ∀ A B, represents A B → (B i j ↔ A x y))) ∧
       (∀ h, rc_count Q e o h ↔ ∃ J, twinSteps h J) ∧
       (∀ A B C, represents A B → equal A C → represents C B) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ h J, twinSteps h J →
          ∀ A B, represents A B → represents (atStage t h A) (J B)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h → ∀ B, reading t d R h B →
            twinReading d R h B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h L, returnsFrom t d R h L → twinRoute d R h L) ∧
       (∀ A, named A ↔ ∃ B, represents A B ∧
          ∀ C E, represents C E → (equal A C ↔ equal B E)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h,
            (∃ J i j, twinSteps h J ∧ ∀ A B, represents A B → (J B i j ↔ level d R A)) ↔
              SameRow Q h n) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ B, twinTests d R B → respectsMarks d R B) ∧
       (∀ d R h L, twinRoute d R h L → delivers (oneSource d R) (twinTests d R) h L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j, IntrinsicSum Q n e j →
            (∀ L, labelsHere d R L ↔ twinRoute d R j L) ∧
            twinRoute d R j (appears d R) ∧
            ∀ h, rc_count Q e o h → delivers (oneSource d R) (twinTests d R) h (appears d R) →
              ¬ ro_less Q e o h j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j b, rpow_at Q e o t j b → ∀ S, SameViews Q S →
            (∀ A, level b S A → level d R A) →
            twinReading d R j (fun F => finds d R (portion b S F))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ¬ SameRow Q n o → ∃ b j p S T, rpow_at Q e o t j b ∧
            IntrinsicSum Q b b d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e b ∧
            SameViews Q S ∧ SameViews Q T ∧ halves d R b S T ∧ legal d R d R (portion b S) ∧
            matchCheck d R d R (portion b S) e ∧
            (∀ h, rc_count Q e o h →
              (matchDecide d R d R (portion b S) h ↔ ¬ ro_less Q e o h b) ∧
              (matchMake d R d R (portion b S) h ↔ ¬ ro_less Q e o h p)) ∧
            twinReading d R j (fun F => finds d R (portion b S F)) ∧
            decision (oneSource d R) (twinTests d R) e d R (portion b S)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j, IntrinsicSum Q n e j → tasks t d R (fun m S V =>
            twinCheck d R m S V j ∧ twinMake d R m S V j ∧ twinDecide d R m S V j)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          (∀ P, works t P (byDepth twinCheck) (baseBudget (contactSize t R)) ∧
            works t P (byDepth twinMake) (baseBudget (contactSize t R)) ∧
            works t P (byDepth twinDecide) (baseBudget (contactSize t R))) ∧
          ∀ P, atScale t (computed (contactSize t R)) P twinCheck ∧
            atScale t (computed (contactSize t R)) P twinMake ∧
            atScale t (computed (contactSize t R)) P twinDecide) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          (∀ n d, rpow_at Q e o t n d → ∀ m, IntrinsicSum Q d d m →
            (∀ F, oneSource d R F →
              (blank (bothChildren m R F) ↔ ¬ finds d R F) ∧
              (finds d R F → ∀ H, ((∀ i j, Q i j → H i j) ∧
                SameViews H (bothChildren m R F) ↔ equal H gate))) ∧
            ∀ j, IntrinsicSum Q n e j → contactSize t R n j ∧
              twinRoute d R j (appears d R) ∧
              (∀ h, rc_count Q e o h → delivers (oneSource d R) (twinTests d R) h (appears d R) →
                ¬ ro_less Q e o h j) ∧
              tasks t d R (fun b S V =>
                twinCheck d R b S V j ∧ twinMake d R b S V j ∧ twinDecide d R b S V j)) ∧
          ∃ P, atScale t (computed (contactSize t R)) P matchCheck ∧
            ¬ atScale t (computed (contactSize t R)) P matchMake ∧
            ¬ atScale t (computed (contactSize t R)) P matchDecide ∧
            works t P (byDepth twinCheck) (baseBudget (contactSize t R)) ∧
            works t P (byDepth twinMake) (baseBudget (contactSize t R)) ∧
            works t P (byDepth twinDecide) (baseBudget (contactSize t R))) ∧
       (∀ C J i j, rc_count Q e o i → rc_count Q e o j → ¬ ro_less Q e o j i →
          ∀ V, inquiries C J i V → inquiries C J j V) ∧
       (∀ h i, rc_count Q e o h → within h i → ∃ a, rc_count Q e o a ∧ IntrinsicSum Q a i h) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ F, oneSource d R F →
              equal (atStage t h (raw d R F)) (raw q R (partMark d R b F))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ S, level q R S →
              twinReading d R h (fun F => finds b S F) ∧
              (∀ F, partMark d R b F S ↔ finds b S F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ B, twinReading d R h B →
              (∀ F, oneSource d R F → ¬ B F) ∨
              ∃ S, level q R S ∧ ∀ F, oneSource d R F → (B F ↔ finds b S F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∃ A, level d R A) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ B, throughStage d R h B →
              ∃ A, level q R A ∧ localTo d R b A B) ∧
       (∀ d R q b J, (∀ B, J B → ∃ A, level q R A ∧ localTo d R b A B) →
          ∀ i V, inquiries (oneSource d R) J i V →
            ∀ p h, rc_count Q e o p → rc_count Q e o h → IntrinsicSum Q h p i →
              ∃ H k W, binary q R H ∧ (∀ A, H A → level q R A) ∧ rc_count Q e o k ∧
                ¬ ro_less Q e o p k ∧ indexed k H ∧ inquiries (oneSource d R) J h W ∧
                ∀ F, oneSource d R F → residue b H F → equal (V F) (W F)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h B, throughStage d R h B → respectsMarks d R B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ H, binary d R H → ∀ k p, rc_count Q e o k → rc_count Q e o p →
            ¬ ro_less Q e o p k → indexed k H → ro_less Q e o p d →
              ∃ A, level d R A ∧ ¬ H A) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i V, inquiries (oneSource d R) (throughStage d R h) i V →
              ∀ p l, rc_count Q e o p → rc_count Q e o l → IntrinsicSum Q l p i → ro_less Q e o p q →
                ∃ A W, level q R A ∧ inquiries (oneSource d R) (throughStage d R h) l W ∧
                  ∀ U, contactRecords b A U →
                    equal (V (fun T => contact T U)) (W (fun T => contact T U))) ∧
       (∀ C J V, inquiries C J o V → ∀ F G, equal (V F) (V G)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i, rc_count Q e o i → stageCost d R h i (markedBit (finds d R)) →
              ¬ ro_less Q e o i q) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i, rc_count Q e o i → stageCost d R h i (appears d R) →
              ∀ z, IntrinsicSum Q h q z → ¬ ro_less Q e o i z) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h i j B (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop),
            rc_count Q e o i → IntrinsicSum Q i e j → throughStage d R h B →
            stageCost d R h i (fun F T => B F → L F T) →
            stageCost d R h i (fun F T => ¬ B F → L F T) →
            stageCost d R h j L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ k l, rc_count Q e o k → rc_count Q e o l →
              ∀ H, indexed k H → (∀ A, H A → level q R A) → ∀ i, IntrinsicSum Q l k i →
                ∀ L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop,
                  (∀ A, H A → stageCost d R h l (fun F T => finds b A F → L F T)) →
                  stageCost d R h l (fun F T => residue b H F → L F T) →
                  stageCost d R h i L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i, IntrinsicSum Q h q i →
              ∀ L, labelsHere d R L → stageCost d R h i L) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → stageCost d R h q (markedBit (finds d R)) ∧
              ∀ i, rc_count Q e o i → stageCost d R h i (markedBit (finds d R)) → ¬ ro_less Q e o i q) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i, IntrinsicSum Q h q i →
              (∀ L, labelsHere d R L ↔ stageCost d R h i L) ∧
              stageCost d R h i (appears d R) ∧
              ∀ k, rc_count Q e o k → stageCost d R h k (appears d R) → ¬ ro_less Q e o k i) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h → ∀ A, level d R A →
            throughStage d R h (fun F => F A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h, rc_count Q e o h →
            legal d R d R identityTask ∧ stagedCheck h d R d R identityTask e) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i, IntrinsicSum Q h q i → tasks t d R (fun m S V =>
              stagedCheck h d R m S V i ∧ stagedMake h d R m S V i ∧ stagedDecide h d R m S V i)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h i z, rc_count Q e o h → rc_count Q e o i →
            IntrinsicSum Q i e z → stagedMake h d R d R identityTask i →
              stageCost d R h z (appears d R)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ h b, rpow_at Q e o t h b →
            ∀ A, SameViews Q A → (∀ U, level b A U → level d R U) →
              stageCost d R h h (fun F T => level d R T ∧ (finds b A F → F T))) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ p i, rc_count Q e o p → IntrinsicSum Q p e q → IntrinsicSum Q h p i →
              stagedMake h d R d R identityTask i) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ p i z, rc_count Q e o p → IntrinsicSum Q p e q → IntrinsicSum Q h p i →
              IntrinsicSum Q h q z → ∀ k, rc_count Q e o k →
                (stagedMake h d R d R identityTask k ↔ ¬ ro_less Q e o k i) ∧
                (stagedDecide h d R d R identityTask k ↔ ¬ ro_less Q e o k q) ∧
                (stageCost d R h k (appears d R) ↔ ¬ ro_less Q e o k z)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
          ∀ R, SameViews Q R → ∀ j q h b,
            rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ A B, ¬ equal A B → level t Q B → ∀ i, rc_count Q e o i →
              stagedCheck h d R t Q (extraTask d R A) i → ¬ ro_less Q e o i q) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ C,
          allowedStage t C d o ∧
          (∀ h, within n h → C d h → allowedStage t C d h) ∧
          ∀ h, allowedStage t C d h → ∃ j q b,
            rpow_at Q e o t j q ∧ rpow_at Q e o t h b ∧ IntrinsicSum Q j h n) ∧
       (∀ t C L, atScale t L (unitStage t C) (usingStage t C stagedCheck)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ C L,
          (atScale t L (unitStage t C) (usingStage t C stagedMake) → stageRoom t C L) ∧
          (atScale t L (unitStage t C) (usingStage t C stagedDecide) → stageRoom t C L) ∧
          (passesTo t L (usingStage t C stagedMake) (usingStage t C stagedCheck) → stageRoom t C L)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ C R, SameViews Q R →
          stageRoom t C (computed (contactSize t R)) →
          ∀ P, atScale t (computed (contactSize t R)) P (usingStage t C stagedCheck) ∧
            atScale t (computed (contactSize t R)) P (usingStage t C stagedMake) ∧
            atScale t (computed (contactSize t R)) P (usingStage t C stagedDecide)) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ C R, SameViews Q R →
          (passesTo t (computed (contactSize t R)) (usingStage t C stagedCheck) (usingStage t C stagedMake) ↔
            stageRoom t C (computed (contactSize t R))) ∧
          (passesTo t (computed (contactSize t R)) (usingStage t C stagedCheck) (usingStage t C stagedDecide) ↔
            stageRoom t C (computed (contactSize t R))) ∧
          (passesTo t (computed (contactSize t R)) (usingStage t C stagedMake) (usingStage t C stagedCheck) ↔
            stageRoom t C (computed (contactSize t R))) ∧
          (stageSame t C (computed (contactSize t R)) ↔ stageRoom t C (computed (contactSize t R)))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          ¬ stageRoom t (firstHalf t) (computed (contactSize t R))) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ L, stageRoom t everyStage L) ∧
       (∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
          (∃ P, atScale t (computed (contactSize t R)) P (usingStage t (firstHalf t) stagedCheck) ∧
            ¬ atScale t (computed (contactSize t R)) P (usingStage t (firstHalf t) stagedMake) ∧
            ¬ atScale t (computed (contactSize t R)) P (usingStage t (firstHalf t) stagedDecide)) ∧
          (¬ stageSame t (firstHalf t) (computed (contactSize t R))) ∧
          stageSame t everyStage (computed (contactSize t R)) ∧
          ∀ P, atScale t (computed (contactSize t R)) P (usingStage t everyStage stagedCheck) ∧
            atScale t (computed (contactSize t R)) P (usingStage t everyStage stagedMake) ∧
            atScale t (computed (contactSize t R)) P (usingStage t everyStage stagedDecide)) ∧
       (∀ R i j, atGate R i j → SameViews Q R ∧ ∀ A, atGate A i j ↔ equal R A) ∧
       (∀ A B U V, represents A B → represents U V → (equal A U ↔ equal B V)) ∧
       (∀ x y, SameRow gate x y → ∀ i j,
          (∀ A B, represents A B → (B x j ↔ B y j)) ∧ (gateStep i j x ↔ gateStep i j y)) ∧
       (∀ x y, SameRow gate x y → ∀ j,
          (∀ A, atGate A x j ↔ atGate A y j) ∧ ∀ z, gateStep x j z ↔ gateStep y j z) ∧
       (∀ i j z, gateStep i j z → ∀ A B, represents A B → (gateMatch B i j z ↔ B z j)) ∧
       (∀ R i j, atGate R i j →
          (∀ z, gateStep i j z → ∃ A, root R A ∧ atGate A z j) ∧
          (∀ A, root R A → ∃ z, gateStep i j z ∧ atGate A z j) ∧
          ∀ A U x y, gateStep i j x → gateStep i j y → atGate A x j → atGate U y j →
            (equal A U ↔ SameRow gate x y)) ∧
       (∀ R i j, atGate R i j → ∃ x y, gateStep i j x ∧ gateStep i j y ∧
          ¬ SameRow gate x y ∧ (∀ z, gateStep i j z ↔ SameRow gate x z ∨ SameRow gate y z) ∧
          ∀ A B, represents A B → (ReadThrough gate B B i j ↔ B x j ∨ B y j) ∧
            (B x j → ¬ B y j)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ W, gateWalk n W →
          ∀ R i j, atGate R i j → endRows d R W i j) ∧
       (∀ h, rc_count Q e o h ↔ ∃ W, gateWalk h W) ∧
       (∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧ atGate R e j) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, twinSteps n J →
          ∀ R i j, atGate R i j → ∀ A B, represents A B → (J B i j ↔ level d R A)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ W, gateWalk n W →
          ∀ R i j, atGate R i j → indexedGate d (W i j)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, twinSteps n J → ∀ R i j, atGate R i j →
          ∀ k (H : X → X → X → Prop), rc_count Q e o k →
            (∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
              ∀ A, atGate A x y → atGate A z l) →
            (∀ A B, represents A B → J B i j →
              ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y) →
            ¬ ro_less Q e o k d) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J W, twinSteps n J → gateWalk n W →
          ∀ R i j, atGate R i j → ∀ A B, represents A B →
            (J B i j ↔ ∃ z, W i j z ∧ B z j) ∧
            ∀ x y, W i j x → W i j y → B x j → B y j → SameRow gate x y) ∧
       (∀ i j z, gateStep i j z →
          ∃ a b c, gate z a ∧ gate z b ∧ gate z c ∧ ¬ SameRow gate a b ∧
            ¬ SameRow gate a c ∧ ¬ SameRow gate b c ∧
            ∀ A B, represents A B → B z j → B i a ∧ B i b ∧ B i c) ∧
       (∀ R i j, atGate R i j → ∀ A T, root R A → root A T →
          ∀ x, move T i x → gateStep i j x ∧ atGate A x j) ∧
       (∀ i j x y, gateStep i j x → gateStep i j y → ¬ SameRow gate x y →
          (∀ z, gateStep i j z ↔ SameRow gate x z ∨ SameRow gate y z) ∧
          ∀ A B, represents A B → (ReadThrough gate B B i j ↔ B x j ∨ B y j) ∧ (B x j → ¬ B y j)) ∧
       (∃ lift, orients lift ∧ ∀ f, orients f → ∀ i j,
          ((∀ A B, represents A B → ¬ B i j) ∧ ∀ z, ¬ gateStep i j z) ∨
          ∃ U, SameViews Q U ∧ U i j ∧ (∀ V, SameViews Q V → (V i j ↔ equal U V)) ∧
            ∃ x y, move (f U) i x ∧ move (f (ReadThrough Q U (Links K))) i y ∧
              ¬ SameRow gate x y ∧ (∀ z, gateStep i j z ↔ SameRow gate x z ∨ SameRow gate y z) ∧
              ∀ A B, represents A B → (ReadThrough gate B B i j ↔ B x j ∨ B y j) ∧ (B x j → ¬ B y j)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ W, gateWalk n W → ∀ R i j, atGate R i j →
          indexed d (gateNames W i j) ∧ width t (injects (gateNames W i j)) n) ∧
       (∀ A B, represents A B → ∀ i j, (B i j ∨ ¬ B i j) ∧ (B i j ↔ atGate A i j)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J W, twinSteps n J → gateWalk n W → ∀ R i j, atGate R i j →
          ∃ H, rawSlots d H ∧ (∀ u x y, H u x y → W i j x ∧
            ∀ A B, represents A B → (B x y ↔ B x j)) ∧
            ∀ A B, represents A B → (J B i j ↔ rawHit d H B)) ∧
       (∀ k H, rc_count Q e o k → rawSlots k H → ∀ A B, represents A B →
          rawHit k H B ∨ ¬ rawHit k H B) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, twinSteps n J → ∀ R i j, atGate R i j →
          ∀ k H, rc_count Q e o k → rawSlots k H → quietAt k H J i j → ¬ ro_less Q e o k d) ∧
       (∀ A B, represents A B → SameViews Q A →
          ∃ y, B e y ∧ ∀ S T, represents S T → T e y →
            equal B T ∧ ∀ n J, twinSteps n J → equal (J B) (J T)) ∧
       (∀ n J, twinSteps n J → ∀ k H i j,
          (quietAt k H J i j ↔ fixesCell k H J i j repBlank)) ∧
       (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, twinSteps n J → ∀ R i j, atGate R i j →
          (∃ H, rawSlots d H ∧ ∀ A B, represents A B → fixesCell d H J i j B) ∧
          ∀ k H, rc_count Q e o k → rawSlots k H → fixesCell k H J i j repBlank →
            ¬ ro_less Q e o k d)) ∧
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
