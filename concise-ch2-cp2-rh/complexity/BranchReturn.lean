import BranchTurn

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
      branch_turn w ee sol k l faces.1 faces.2.2.1 (fun x => given.2.2 e x ee)⟩,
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
