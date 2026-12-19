import BranchWireRelay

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

/-- After any prescribed number of answers there is a live next level
    where no such history returns a witness. One more answer suffices
    there, while acceptance and each supplied check still fit two roots. -/
theorem branch_wire_gap (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → equal (Y F) (W F)
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let answered := fun d R h W => ∃ V, asks d R h V ∧ agrees d R V W
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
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
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    let carried := fun d R S (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → represented S (Y F)
    let possibleOn := fun d R S (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
      ∃ Y, carried d R S Y ∧ P Y
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let accepts := fun d m R F => finds m R (avoids (forbid d R F))
    let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level m R (get T) ∧
          (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    ∀ t, IntrinsicSum Q e e t →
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
          ∃ W, attainable d R n W ∧ produces d m R W := by
  intro equal move stage level stable binary derives agrees asks answered reads cells blank named supplied
  intro offers enlarge mix probe routes fresh flexible attainable represented carried possibleOn
  intro finds query target forbid avoids accepts produces
  intro t two h hh
  have ht := an_sum_axis w am_unit am_unit two
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  have pair := branch_index_level w ee t e t two (rpow_one w ht) Q (views_self Q)
  obtain ⟨b,_,prior,_⟩ := rpow_total w ht hh
  obtain ⟨n,step⟩ := (an_group w).reversible.toProbeSum.total h e
  obtain ⟨d,_,power,_⟩ := rpow_total w ht (rc_succ hh step)
  have bd := (branch_depth_order w t h b n d two prior power).mp (roc_next w step)
  have hd := (branch_power_cancel w two power).1
  have hb := (branch_power_cancel w two prior).1
  rcases rc_cases hd with zero|⟨p,hp,pd⟩
  · exact ((branch_bounds w b hb).1.2 (ro_lt_rows w bd am_refl zero)).elim
  obtain ⟨j,next⟩ := (an_group w).reversible.toProbeSum.total d e
  obtain ⟨m,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨z,_,count,_⟩ := rpow_total w ht hd
  refine ⟨b,n,d,m,prior,step,power,dd,bd,?_⟩
  intro R r
  have price :=
    branch_wire_cost w ee back face sq miss turn t n d m j z two power dd next count R r
  have ht' := rc_succ he two
  have ok := (branch_bounds w t ht').2.1.2
  have yes := price t _ ht' pair
  have idx := branch_index_level w ee t h b two prior Q (views_self Q)
  have small := (price b _ hb idx).2.2.1
  obtain ⟨lift,up⟩ := branch_orientation w ee face turn
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  let Y := pick R
  have all : binary d R (fun _ => Q e e) := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩
  have a := (rule R _ r all).1
  have u := (branch_root_level w d m hd dd R _ _
    (up.1 _ (branch_last Q e o d R _ a))).mpr a
  refine ⟨⟨_,u⟩,yes.1.mpr ok,fun U hit => (yes.2.1 U hit).mpr ok,
    fun via => small.mp via bd,?_,Y,?_,?_⟩
  · rintro ⟨W,ask,out⟩
    have bound := branch_wire_history w ee face sq miss turn t h b two prior d R W ask
    have fit := (branch_wire_size w ee t h b two prior d R W).1.mp bound
    exact ((branch_wire_lower w ee back face sq miss turn t n d m j z two power dd next count
      R r b W hb fit).1 out).1 bd
  · have room := branch_wire_exact w ee back face sq miss turn lift up t n d p z two power hp
      pd count R r n d m power dd Y
    have fit := (branch_wire_size w ee t n d two power d R Y).1.mpr
      ⟨_,branch_index_level w ee t n d two power R r,Y,
        fun F f => ⟨_,(rule R F r f).1,fun _ _ => Iff.rfl⟩,fun _ _ _ _ eq => eq⟩
    have ans := (branch_wire_capacity w ee back face sq miss turn t n d m two power dd d R Y).1.mpr fit
    exact room.1.mpr ⟨fun F G f g eq => (rule R F r f).2.2 R G (fun _ _ => Iff.rfl) g eq,ans⟩
  exact (branch_lift_output w ee back face sq miss turn d m hd dd R r Y).mpr
    ⟨fun T => T,by
      intro F f T eq
      exact ⟨branch_change Q e o d R _ _ (rule R F r f).1 eq,
        fun someHit => (f.1 _ _ eq).mp ((rule R F r f).2.1.mpr someHit)⟩⟩

#print axioms branch_wire_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
