import BranchScalePrefix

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

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- With a nonempty prefix already present, use one join per
    remaining parent. The sole question is the requested definite
    answer. Only that answer has to be returned. -/
theorem branch_scale_fold (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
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
    let positions := fun d R (I : X → (X → X → Prop) → Prop) =>
      (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
      (∀ U, level d R U ↔ ∃ i, I i U) ∧
      ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
        ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let prefixMark := fun (I : X → (X → X → Prop) → Prop) i
        (F : (X → X → Prop) → Prop) a (_ : X) => ro_less Q e o a i ∧ ∃ A, I a A ∧ F A
    let bitTable := fun (B : (((X → X → Prop) → Prop) → Prop)) F (_ _ : X) => B F
    ∀ d R I, positions d R I → ∀ B, clear d R B →
      ∀ l, rc_count Q e o l → ∀ i j, rc_count Q e o i →
        IntrinsicSum Q i l d → IntrinsicSum Q l e j →
        ∀ S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop),
          (∀ W, offers d R W → S W) → S (prefixMark I i) →
          flexible j e (binary d R) S (bitTable B) := by
  intro equal move stage level stable binary sameOn derives clear blank
  intro named enlarge mix probe routes fresh flexible cells supplied offers
  intro positions prefixMark bitTable
  intro d R I pos B test l hl
  refine rc_induct hl (fun p => ∀ i j, rc_count Q e o i →
      IntrinsicSum Q i p d → IntrinsicSum Q p e j →
      ∀ S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop),
        (∀ W, offers d R W → S W) → S (prefixMark I i) →
        flexible j e (binary d R) S (bitTable B)) ?_ ?_
  · intro p po i j _ id pj S _ code P stop _ _ ask
    have zero : rc_count Q e o o := rc_null am_refl
    have one := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    have oj := (ag_rows w po am_refl am_refl).mp pj
    refine ask o j o e (binary d R) S (prefixMark I i) B
      (fun _ _ _ => Q e e) (fun _ _ _ => ¬ Q e e) (bitTable B) zero oj zero one code
      ⟨test.1,?_⟩ (stop o o _ _ _ zero zero) (stop o o _ _ _ zero zero) ?_
    · intro F G f g eq
      refine test.2 F G f g ?_
      intro A a
      obtain ⟨b,idx⟩ := (pos.2.1 A).mp a
      exact ((branch_scale_prefix w d R I pos i).1 F G f g).mp eq b A idx
        (ro_lt_rows w (pos.2.2 b A idx).2.1 am_refl (am_rev ((rc_add_zero w po).mp id)))
    intro F _
    exact ⟨fun y _ _ => ⟨fun _ => ee,fun _ => y⟩,
      fun n _ _ => ⟨fun y _ => n y,fun no => (no ee).elim⟩⟩
  intro p q hp ih next i j hi iq qj S stock code
  have hq := rc_succ hp next
  obtain ⟨U,u⟩ := pos.1 i hi ((roc_gap w hi (branch_add w hi hq iq)).mpr
    ⟨q,hq,roc_live w hp next,iq⟩)
  obtain ⟨b,ib⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨a,ip⟩ := (an_group w).reversible.toProbeSum.total i p
  have bp := an_swap w ((rc_add_step w ib (an_swap w ip)).mpr ((rc_add_step w next ip).mp iq))
  let M := fun (F : (X → X → Prop) → Prop) (_ _ : X) => F U
  have offered : offers d R M := (branch_fresh_stock w ee back face sq miss d R M).mpr
    ⟨U,(pos.2.1 U).mpr ⟨i,u⟩,fun _ _ _ _ eq _ _ => eq⟩
  have run := ih b q (rc_succ hi ib) bp next (enlarge (binary d R) S (prefixMark I b))
    (fun W x => .inl (stock W x)) (.inr (fun _ _ _ _ eq => eq))
  intro P stop add join ask
  exact join q j e _ S (prefixMark I i) M (prefixMark I b) (bitTable B) hq qj code
    (stock M offered) ((branch_scale_prefix w d R I pos i).2 hi b ib U u)
    (run P stop add join ask)

#print axioms branch_scale_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
