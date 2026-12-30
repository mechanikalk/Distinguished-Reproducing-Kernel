import ModelReadings

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

/-! ## RHSpectralMultiplicity -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j m n p s t w x z : X}
variable {g h : X} {sign : Bool}
variable {S : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X}
variable {κ : Type} {J : κ → Prop} {G : (κ → X → Prop) → X → Prop}
variable {F : κ → ι → X} {vals : κ → X}

/-- The order test for an eigenvalue comes from the internal trichotomy
    on self-adjoint scalars. -/
theorem spectral_decide (w : rw_marked Q e o f M D P) (real : am_star Q e o x x) :
    (ro_positive Q e o x ∨ ¬ ro_positive Q e o x) ∧
    ((∃ p, ro_positive Q e o p ∧ IntrinsicSum Q x p o) ∨
      ¬ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q x p o)) := by
  have nonneg (s : ro_real_square Q e o x) :
      ¬ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q x p o) := by
    rintro ⟨p,h,op⟩
    exact h.2 (ro_proper w s h.1 op).2
  rcases ro_trichotomy w real with z|p|n
  · exact ⟨.inr (fun pos => pos.2 z),.inr (nonneg (ro_transport w ro_zero (am_rev z)))⟩
  · exact ⟨.inl p,.inr (nonneg p.1)⟩
  exact ⟨.inr (fun pos => nonneg pos.1 n),.inl n⟩

theorem spectral_count_one (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (enum : IndexSum Q o J G)
    (family : ∀ i, J i → GramEigen Q e o false I H Y (vals i) (F i))
    (orth : ∀ i j, J i → J j → i ≠ j → IndexPair Q e o H (F i) (F j) o) :
    (∀ i, J i → ¬ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals i) p o)) ∨
    ∃ a, (J a ∧ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals a) p o)) ∧
      ∀ i, J i → (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals i) p o) → a = i := by
  refine spectral_cover_one (S:=fun i => ∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals i) p o) enum ?_ ?_
  · intro i hi
    exact (spectral_decide w (spectral_eigen w sum ry (family i hi)).1).2
  intro a b ha hb nab
  refine spectral_one (J:=fun i => J i ∧ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals i) p o)) (F:=F) w sum ry
    (fun i h => (family i h.1).1)
    (fun i j h g ne => spectral_vanish w sum (family i h.1) (orth i j h.1 g.1 ne))
    ?_ ha hb nab
  intro i h
  obtain ⟨_,_,t,_,pos,m,mix⟩ := spectral_eigen w sum ry (family i h.1)
  obtain ⟨_,p,op⟩ := h.2
  exact ⟨t,mix,spectral_opposed w op p pos m⟩

theorem spectral_count_two (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (enum : IndexSum Q o J G)
    (family : ∀ i, J i → GramEigen Q e o false I H Y (vals i) (F i))
    (orth : ∀ i j, J i → J j → i ≠ j → IndexPair Q e o H (F i) (F j) o) :
    (∀ i, J i → ¬ (ro_positive Q e o (vals i))) ∨
    ∃ a b, (J a ∧ (ro_positive Q e o (vals a))) ∧ (J b ∧ (ro_positive Q e o (vals b))) ∧
      ∀ i, J i → (ro_positive Q e o (vals i)) → a = i ∨ b = i := by
  refine spectral_cover_two (S:=fun i => ro_positive Q e o (vals i)) enum ?_ ?_
  · intro i hi
    exact (spectral_decide w (spectral_eigen w sum ry (family i hi)).1).1
  intro a b c ha hb hc nab nac nbc
  refine spectral_two (J:=fun i => J i ∧ (ro_positive Q e o (vals i))) (F:=F) w sum ry
    (fun i h => (family i h.1).1)
    (fun i j h g ne => spectral_vanish w sum (family i h.1) (orth i j h.1 g.1 ne))
    ?_ ha hb hc nab nac nbc
  intro i h
  obtain ⟨_,_,t,_,pos,m,mix⟩ := spectral_eigen w sum ry (family i h.1)
  exact ⟨t,mix,spectral_strict w h.2 pos m⟩

theorem spectral_count_three (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (enum : IndexSum Q o J G)
    (family : ∀ i, J i → GramEigen Q e o sign I H Y (vals i) (F i))
    (orth : ∀ i j, J i → J j → i ≠ j → IndexPair Q e o H (F i) (F j) o) :
    (∀ i, J i → ¬ (¬ SameRow Q (vals i) o)) ∨
    ∃ a b c, (J a ∧ (¬ SameRow Q (vals a) o)) ∧ (J b ∧ (¬ SameRow Q (vals b) o)) ∧ (J c ∧ (¬ SameRow Q (vals c) o)) ∧
      ∀ i, J i → (¬ SameRow Q (vals i) o) → a = i ∨ b = i ∨ c = i := by
  refine spectral_cover_three (S:=fun i => ¬ SameRow Q (vals i) o) enum ?_ ?_
  · intro i hi
    rcases hs_row_cases w (vals i) o with z|live
    · exact .inr (fun neg => neg z)
    exact .inl live
  intro a b c d ha hb hc hd nab nac nad nbc nbd ncd
  refine spectral_three (J:=fun i => J i ∧ (¬ SameRow Q (vals i) o)) (F:=F) (sign:=sign) w sum ry
    (fun i h => (family i h.1).1)
    (fun i j h g ne => spectral_vanish w sum (family i h.1) (orth i j h.1 g.1 ne))
    ?_ ha hb hc hd nab nac nad nbc nbd ncd
  intro i h
  obtain ⟨_,_,t,_,pos,m,mix⟩ := spectral_eigen w sum ry (family i h.1)
  exact ⟨t,mix,fun z => pos.2 (((am_zero w m).mp z).resolve_left h.2)⟩

end

/-! ## RHSpectralBounds -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i j k p r t u v w : X}
variable {sign : Bool}
variable {A B : X × X} {T : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ : ι → X}

/-- The finite spectral assertions recorded in the solution. This
    abbreviation is only used as an output of the point equation. -/
def GramBounds (Q : X → X → Prop) (e o f : X) :=
  (∀ sign, ∀ i j k, Aligned Q e i → Aligned Q e j → Aligned Q e k →
    ∃ A : X × X, Aligned Q e A.1 ∧ GramEntry Q e o sign (e,o) A i ∧
      GramEntry Q e o sign (o,e) A j ∧ GramEntry Q e o sign (o,f) A k ∧
      ∀ B, GramEntry Q e o sign (e,o) B i → GramEntry Q e o sign (o,e) B j →
        GramEntry Q e o sign (o,f) B k → SameRow Q A.1 B.1 ∧ SameRow Q A.2 B.2) ∧
  ∀ (ι : Type) (I : ι → Prop) (H : (ι → X → Prop) → X → Prop) (Y : ι → X × X),
  IndexSum Q o I H → (∀ i, I i → Aligned Q e (Y i).1) →
  (∀ sign,
    (∀ u : ι → X, (∀ i, I i → Aligned Q e (u i)) →
    ∃ T, hp_axes Q e T ∧ ∀ i, I i →
      (∃ t, GramRead Q e o sign H Y u (Y i) t) ∧
      (∃ b c, hp_coords Q e o f ((Y i).1,b,c) (Y i).2) ∧
      ∀ b c, hp_coords Q e o f ((Y i).1,b,c) (Y i).2 →
        ∀ t, GramRead Q e o sign H Y u (Y i) t → hp_dot Q e o T ((Y i).1,b,c) t) ∧
    (∀ (N : ι → ι → X), (∀ i j, I i → I j → GramEntry Q e o sign (Y i) (Y j) (N i j)) →
      HermitianEntries Q e o I N ∧ ∀ u v, IndexAction Q e o I H N u v ↔
        ∀ i, I i → GramRead Q e o sign H Y u (Y i) (v i)) ∧
    (∀ c u₁, GramEigen Q e o sign I H Y c u₁ → am_star Q e o c c ∧
      (∀ b u₂, GramEigen Q e o sign I H Y b u₂ → ¬ SameRow Q c b →
        IndexPair Q e o H u₁ u₂ o) ∧
      ∀ u₂, (∀ i, I i → Aligned Q e (u₂ i)) →
        ¬ ∀ i, I i → ∃ b r, am_mul Q e o c (u₂ i) b ∧
      GramRead Q e o sign H Y u₂ (Y i) r ∧ IntrinsicSum Q b (u₁ i) r) ∧
    ∀ (κ : Type) (J : κ → Prop) (G : (κ → X → Prop) → X → Prop)
      (vals : κ → X) (F : κ → ι → X), IndexSum Q o J G →
      (∀ i, J i → GramEigen Q e o sign I H Y (vals i) (F i)) →
      (∀ i j, J i → J j → i ≠ j → IndexPair Q e o H (F i) (F j) o) →
      (∀ i, J i → ¬ (¬ SameRow Q (vals i) o)) ∨
        ∃ a b c, (J a ∧ (¬ SameRow Q (vals a) o)) ∧ (J b ∧ (¬ SameRow Q (vals b) o)) ∧ (J c ∧ (¬ SameRow Q (vals c) o)) ∧
          ∀ i, J i → (¬ SameRow Q (vals i) o) → a = i ∨ b = i ∨ c = i) ∧
  (∀ u t, (∀ i, I i → Aligned Q e (u i)) → GramMixed Q e o true H Y u u t →
    ro_real_square Q e o t) ∧
  (∀ c u, GramEigen Q e o true I H Y c u → ro_real_square Q e o c) ∧
  ∀ (κ : Type) (J : κ → Prop) (G : (κ → X → Prop) → X → Prop)
      (vals : κ → X) (F : κ → ι → X), IndexSum Q o J G →
      (∀ i, J i → GramEigen Q e o false I H Y (vals i) (F i)) →
      (∀ i j, J i → J j → i ≠ j → IndexPair Q e o H (F i) (F j) o) →
      ((∀ i, J i → ¬ (ro_positive Q e o (vals i))) ∨
        ∃ a b, (J a ∧ (ro_positive Q e o (vals a))) ∧ (J b ∧ (ro_positive Q e o (vals b))) ∧
          ∀ i, J i → (ro_positive Q e o (vals i)) → a = i ∨ b = i) ∧
      ((∀ i, J i → ¬ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals i) p o)) ∨
        ∃ a, (J a ∧ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals a) p o)) ∧
          ∀ i, J i → (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals i) p o) → a = i)

theorem spectral_bounds (w : rw_marked Q e o f M D P) : GramBounds Q e o f := by
  refine ⟨spectral_coordinates w,?_⟩
  intro ι I H Y sum ry
  refine ⟨?_,fun _ _ ru mixed => spectral_psd w sum ry ru mixed,
    fun _ _ eig => spectral_nonnegative w sum ry eig,?_⟩
  · intro sign
    refine ⟨spectral_rank w sum ry sign,fun _ entry => spectral_matrix w sum entry,?_,?_⟩
    · intro c u eig
      exact ⟨(spectral_eigen w sum ry eig).1,
        fun _ _ other => spectral_orthogonal w sum ry eig other,
        fun _ rv => spectral_chain w sum ry eig rv⟩
    exact fun _ _ _ _ _ enum family orth => spectral_count_three w sum ry enum family orth
  intro κ J G vals F enum family orth
  exact ⟨spectral_count_two w sum ry enum family orth,spectral_count_one w sum ry enum family orth⟩

end

/-! ## RHTransitCriterion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b i j k p s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A H G : X → X → Prop}

theorem transit_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b) :=
  ⟨fun sol => ⟨(table_necessary sol).1,(table_necessary sol).2.1,(transit_value sol).1⟩,
   fun h => normalize_criterion.mpr (transit_inputs h)⟩

/-- Every increment on the marked axis works on the whole state.
    Agreement is preserved and reflected at every live direction. -/
theorem transit_add (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    (∃ o, Origin Q o) ∧
    ∀ o a, Origin Q o → Contact.A Q e a →
      (∀ x y, ProjectionLink Q e o a x y ↔ IntrinsicSum Q a x y) ∧
      (∀ x, ∃ y, ProjectionLink Q e o a x y) ∧
      (∀ y, ∃ x, ProjectionLink Q e o a x y) ∧
      (∀ x y z, ProjectionLink Q e o a x y → ProjectionLink Q e o a x z → Contact.Row Q y z) ∧
      ∀ k i x y u v, Q k i → ProjectionLink Q e o a x u → ProjectionLink Q e o a y v →
        (Contact.Agree Q k x y ↔ Contact.Agree Q k u v) := by
  have sol := transit_criterion.mpr h
  have add := (transit_value sol).2
  obtain ⟨_,_,_,s⟩ := sol
  obtain ⟨z,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have g := an_group w
  have p := g.reversible.toProbeSum
  refine ⟨⟨z,g.origin⟩,?_⟩
  intro o a blank ea
  have val (x y : X) := add o a x y blank ea
  refine ⟨val,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨y,h⟩ := p.total a x
    exact ⟨y,(val x y).mpr h⟩
  · intro y
    obtain ⟨x,h⟩ := g.reversible.onto a y
    exact ⟨x,(val x y).mpr h⟩
  · intro x y z xy xz
    exact g.single ((val x y).mp xy) ((val x z).mp xz)
  intro k i x y u v ki xu yv
  have live : ¬ Origin Q k := fun z => z i ki
  have left := (val x u).mp xu
  have right := (val y v).mp yv
  exact (frame_directional w.1).trans (Iff.trans
    ⟨fun same => p.compatible live (fun _ _ => Iff.rfl) same left right,
      g.reversible.back live left right⟩ (frame_directional w.1).symm)

end

/-! ## RHTransitMotion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k s t u v w x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- The directional statement extends to arbitrary inputs and every
    reference, including a blank one. -/
theorem transit_agreement (sym : ∀ x y, Q x y → Q y x)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (xu : LocalStep Q e f x u) (yv : LocalStep Q e f y v) :
    Contact.Agree Q k x y ↔ Contact.Agree Q k u v := by
  have one := lift_step sym eq
  constructor
  · intro xy
    obtain ⟨w,xw,all⟩ := (eq k x y).mp xy
    exact fun i ki => (local_deterministic sym one xu xw i).trans (all v yv i ki)
  intro uv
  exact (eq k x y).mpr ⟨u,xu,fun _ yw i ki =>
    (uv i ki).trans (local_deterministic sym one yv yw i)⟩

/-- The two outputs, full directional agreement, and the meaning
    of the unit graph all hold at one and the same pair of marks. -/
theorem transit_motion (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    ∃ o f, Origin Q o ∧ Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, LocalStep Q e f x y ↔ ProjectionLink Q e o e x y) ∧
    (∀ x y, ProjectionLink Q e o e x y ↔ IntrinsicSum Q e x y) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  have input := transit_inputs h
  obtain ⟨sym,ee,reach,point,f,ff,see,each,forward⟩ := normalize_inputs input
  obtain ⟨rot,fe,inv,eq,o,zero,_⟩ := shared_motion
    ⟨sym,ee,reach,point,ff,see,each,forward⟩
  have step := lift_step sym eq
  have whole := (self_return_iff.mp (table_cells h.1)).2.2
  obtain ⟨d,fd,de⟩ := (local_step_data sym ee whole rot fe step).2
  obtain ⟨_,_,_,s⟩ := normalize_criterion.mpr input
  have read := contact_translate (contact_directions s ee) rot fe step fd de
  have unit := (transit_add h).2 o e zero (.inl am_refl)
  refine ⟨o,f,zero,ff,each,fun _ _ _ _ _ => transit_agreement sym eq,?_,unit.1,rot,fe,inv⟩
  intro x y
  refine Iff.trans ?_ ((read x y).trans (unit.1 x y).symm)
  exact ⟨fun xy => ⟨y,xy,am_refl⟩,fun ⟨_,xu,uy⟩ => step_output xu uy⟩

end

/-! ## RHRecenterMotion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a i j k s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A H G : X → X → Prop}

/-- Both outputs at each admissible mark, and one graph of
    addition for all increments, derived without choosing an axis. -/
theorem recenter_motion (h : (∃ x y, Q x y) ∧
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∃ e, Q e e) ∧
    (∀ e, Q e e → ∃ o f, Origin Q o ∧ Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, LocalStep Q e f x y ↔ ProjectionLink Q e o e x y) ∧
    (∀ x y, ProjectionLink Q e o e x y ↔ IntrinsicSum Q e x y) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (∀ o a x y, Origin Q o → (PairLink Q o a x y ↔ IntrinsicSum Q a x y)) ∧
    (∀ x y u, ∃ v, PairLink Q x y u v ∧
      ∀ w, PairLink Q x y u w ↔ Contact.Row Q w v) ∧
    (∀ t x k, PairLink Q t x t k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) := by
  obtain ⟨⟨x,y,hit⟩,ret⟩ := h
  obtain ⟨e,ee⟩ := recenter_mark ret.2 hit
  have atMark (i : X) (ii : Q i i) := recenter_supply (recenter_at ret ii)
  have input := transit_inputs (atMark e ee)
  obtain ⟨_,K,L,s⟩ := normalize_criterion.mpr input
  exact ⟨⟨e,ee⟩,fun i ii => transit_motion (atMark i ii),
    recenter_sum s ee,recenter_replay s ee,recenter_box s ee⟩

end

/-! ## RHUnitRowClosure -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {A B C R S U V H G : X → X → Prop}

/-- No witness type, name or equation is a hypothesis here. -/
theorem unitrow_exists :
    ∃ (X : Type) (Q : X → X → Prop),
    ((∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ∧
    ((∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ∧
      (∀ x y, Q x y ↔ Links B x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links C) ∨ Equivalent R (Links B)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ C x y a) ∧ (∀ x y b, V x y b ↔ B x y b)) ∧
      (∀ Z, Z ↔ hs_member C B Z))) := by
  obtain ⟨X,Q,d⟩ := hs_direct_datum
  obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp d
  have input := unitrow_unmarked.mp ⟨e,K,L,(hs_face_order s).2,(hs_both_inputs s).2⟩
  exact ⟨X,Links L,input,unitrow_select input⟩

end

/-! ## RHContactLawSelection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k r s t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A B C R S U V H G : X → X → Prop}

theorem contactlaw_equiv :
    ((∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) ↔
    (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t :=
  ⟨fun h => ⟨h.1,contactlaw_extract h.2⟩,fun h => ⟨h.1,contactlaw_recover h⟩⟩

theorem contactlaw_criterion :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a :=
  unitrow_unmarked.trans contactlaw_equiv.symm

theorem contactlaw_fold (s : rax_solution Q e K L) (ee : Q e e) :
    hs_member K L (((∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) ∧
      (∀ x y, Q x y ↔ Links L x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ K x y a) ∧ (∀ x y b, V x y b ↔ L x y b)) ∧
      (∀ Z, Z ↔ hs_member K L Z)) := by
  have input := contactlaw_criterion.mp ⟨e,K,L,ee,s⟩
  exact (hs_member_rule s _).mp ⟨input,unitrow_readback s ee,hs_exact_repeat s,hs_member_rule s⟩

/-- The same comparison fixes both graphs at every unit and is
    read back within each selected solution. -/
theorem contactlaw_select (h : (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) ∧
      (∀ x y, Q x y ↔ Links B x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links C) ∨ Equivalent R (Links B)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ C x y a) ∧ (∀ x y b, V x y b ↔ B x y b)) ∧
      (∀ Z, Z ↔ hs_member C B Z)) := by
  obtain ⟨mark,all⟩ := unitrow_select ⟨h.1,contactlaw_extract h.2⟩
  refine ⟨mark,?_⟩
  intro e ee add mul S C B
  obtain ⟨graphs,links,powers,_⟩ := all e ee
  exact ⟨graphs,links,powers,contactlaw_fold graphs.1 ee⟩

theorem contactlaw_exists :
    ∃ (X : Type) (Q : X → X → Prop),
    ((∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) ∧
    ((∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) ∧
      (∀ x y, Q x y ↔ Links B x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links C) ∨ Equivalent R (Links B)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ C x y a) ∧ (∀ x y b, V x y b ↔ B x y b)) ∧
      (∀ Z, Z ↔ hs_member C B Z))) := by
  obtain ⟨X,Q,input,_⟩ := unitrow_exists
  have h := contactlaw_equiv.mpr input
  exact ⟨X,Q,h,contactlaw_select h⟩

end

/-! ## RHPointLawConverse -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k m p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A H G : X → X → Prop}

/-- Use the projection and the internal contact to find a path
    that detects the original x. Blanks need only the identity. -/
theorem pointlaw_witness (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a)
    (cover : ∀ x, ContactPath Q e e x x) (kt : Q k t)
    (hit : Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H k a)
    (same : Contact.Agree Q k x a) :
    (∀ i, Contact.A Q i k → Contact.A Q i a) ∧
    ∃ p q, PathReturn Q e p q ∧ (Origin Q a ∨ ∃ i, ContactPath Q e p k i ∧ Q i x) := by
  have sym := contactlaw_symmetry h
  rcases hit with blank|⟨_,_,pair,ka⟩
  · obtain ⟨p,q,ret,_⟩ := pointlaw_paths sym cover (repeat_paired.mpr (sc_refl Q))
    exact ⟨fun _ _ => .inr (fun ⟨t,_,at'⟩ => blank t at'),p,q,ret,.inl blank⟩
  have along (i : X) := (pair.1.2.2 ka i).mp
  obtain ⟨j,tj⟩ := pair.2.1.1 t
  obtain ⟨i,ki,ai⟩ := contactlaw_internal h ((pair.2.2 ka tj).mp kt) (along k (.inl am_refl))
  have ix := sym _ _ ((same i ki).mpr ai)
  obtain ⟨_,_,move,hi⟩ := (contactlaw_fixed h kt ki).resolve_left (fun zero => zero x ix)
  obtain ⟨p,q,ret,f,_⟩ := pointlaw_paths sym cover move
  exact ⟨along,p,q,ret,.inr ⟨i,f k i hi,ix⟩⟩

theorem pointlaw_recover (h : (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) :
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a := by
  obtain ⟨e,K,L,ee,s⟩ := contactlaw_criterion.mpr h
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have sym := contactlaw_symmetry h.2
  have cover := incidence_identity w
  have reverse := contactlaw_reverse h.2
  intro r k t x
  constructor
  · intro kt
    obtain ⟨o,d,blank,left⟩ := (recenter_split.mp (unitrow_reverse_iff.mp reverse).2).1 r k t kt
    have short := (pointlaw_bounded s ee blank).mpr (recenter_rev left)
    obtain ⟨a,u,hit,all,back⟩ := contactlaw_project h.2 kt x
    obtain ⟨along,p,q,ret,obs⟩ := pointlaw_witness h.2 cover kt hit (contactlaw_agree sym all)
    refine ⟨o,d,k,a,u,blank,fun _ _ _ _ => pointlaw_invariant s ee blank,
      short,short,sym _ _ kt,along,e,p,q,ret,obs,?_,?_⟩
    · intro b c test y i j ky yi xj
      exact (pointlaw_match sym cover).mpr (all _ _ (incidence_return.mp test) y i j ky yi xj)
    exact fun v m => (pointlaw_match sym cover).mpr (back v ((pointlaw_match sym cover).mp m))
  rintro ⟨o,d,z,_,_,blank,_,left,right,tz,_⟩
  exact sym _ _ ((reverse r k t).mpr ⟨o,d,z,blank,recenter_rev (pointlaw_link left),
    pointlaw_link right,sym _ _ tz⟩)

end

/-! ## RHPointLawMotion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k p q r t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A H G : X → X → Prop}

theorem pointlaw_equiv :
    ((∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) ↔
    (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a :=
  ⟨fun h => ⟨h.1,pointlaw_extract h.2⟩,fun h => ⟨h.1,pointlaw_recover h⟩⟩

theorem pointlaw_criterion :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a :=
  contactlaw_criterion.trans pointlaw_equiv.symm

end

/-! ## RHPointLawSelection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A B C R S U V H G : X → X → Prop}

theorem pointlaw_fold (s : rax_solution Q e K L) (ee : Q e e) :
    hs_member K L (((∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) ∧
      (∀ x y, Q x y ↔ Links L x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ K x y a) ∧ (∀ x y b, V x y b ↔ L x y b)) ∧
      (∀ Z, Z ↔ hs_member K L Z)) := by
  have input := pointlaw_criterion.mp ⟨e,K,L,ee,s⟩
  exact (hs_member_rule s _).mp ⟨input,unitrow_readback s ee,hs_exact_repeat s,hs_member_rule s⟩

/-- The same comparison fixes both graphs at every unit and is
    read back within each selected solution. -/
theorem pointlaw_select (h : (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) ∧
      (∀ x y, Q x y ↔ Links B x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links C) ∨ Equivalent R (Links B)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ C x y a) ∧ (∀ x y b, V x y b ↔ B x y b)) ∧
      (∀ Z, Z ↔ hs_member C B Z)) := by
  obtain ⟨mark,all⟩ := contactlaw_select ⟨h.1,pointlaw_extract h.2⟩
  refine ⟨mark,?_⟩
  intro e ee add mul S C B
  obtain ⟨graphs,links,powers,_⟩ := all e ee
  exact ⟨graphs,links,powers,pointlaw_fold graphs.1 ee⟩

theorem pointlaw_exists :
    ∃ (X : Type) (Q : X → X → Prop),
    ((∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) ∧
    ((∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) ∧
      (∀ x y, Q x y ↔ Links B x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links C) ∨ Equivalent R (Links B)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ C x y a) ∧ (∀ x y b, V x y b ↔ B x y b)) ∧
      (∀ Z, Z ↔ hs_member C B Z))) := by
  obtain ⟨X,Q,input,_⟩ := contactlaw_exists
  have h := pointlaw_equiv.mpr input
  exact ⟨X,Q,h,pointlaw_select h⟩

end

/-! ## RHPointLawClosure -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A B C : X → X → Prop}

/-- The same finite projection test computes addition on arbitrary inputs.
    Recover both cubic graphs by point formulas from either of their faces.
    The normalized input is the face carrying the loop at e. -/
theorem pointlaw_closure (h : (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let C := PathCompact Q e
    let B := PathPartner Q e
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L →
      (∀ x y z, K x y z ↔ C x y z) ∧ (∀ x y z, L x y z ↔ B x y z)) ∧
    (∀ x y z, PathSum Q e x y z ↔ IntrinsicSum Q x y z) ∧
    (∀ o a x y, Origin Q o → (ThreeProjections Q a o y x ↔ PathSum Q e a x y)) ∧
    (∃ o, Origin Q o ∧ (∀ x y z, PathMul Q e x y z ↔ am_mul Q e o x y z) ∧
      ∀ x y z, PathValue Q e x y z ↔ ap_value Q e o x y z) ∧
    hs_member C B ((∀ x y, Q x y ↔ Links B x y) ∧
      (∀ x y z, C x y z ↔ PathCompact (Links C) e x y z) ∧
      (∀ x y z, B x y z ↔ PathPartner (Links C) e x y z) ∧
      (∀ x y z, C x y z ↔ PathCompact (Links B) e x y z) ∧
      (∀ x y z, B x y z ↔ PathPartner (Links B) e x y z) ∧
      (∀ Z, Z ↔ hs_member C B Z)) := by
  obtain ⟨mark,all⟩ := pointlaw_select h
  refine ⟨mark,?_⟩
  intro e ee C B
  have s := (all e ee).1.1
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have sol := (incidence_equation s).1
  refine ⟨sol,fun K L s' => (incidence_equation s').2.2,fun _ _ _ => incidence_sum w,?_,
    ⟨o,ra_origin w,fun _ _ _ => incidence_mul w,fun _ _ _ => incidence_value w⟩,
    (hs_member_rule sol _).mp ⟨unitrow_readback sol ee,?_⟩⟩
  · intro z a x y blank
    have flip : PairLink Q a z y x ↔ PairLink Q z a x y := ⟨pointlaw_flip,pointlaw_flip⟩
    exact (pointlaw_bounded s ee blank).trans
      (flip.trans ((recenter_sum s ee z a x y blank).trans (incidence_sum w).symm))
  obtain ⟨p,q,r,t⟩ := incidence_repeat s
  exact ⟨p,q,r,t,hs_member_rule sol⟩

end

/-! ## RHSpectralClosure -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k p q r t u v w x y z : X}
variable {h : X}
variable {A : X × X}

/-- At every recovered unit the two cubic tables carry the spectral
    bounds for their underlying Gram entries on one common scalar axis. -/
theorem spectral_closure (h : (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    ∃ o f, Origin Q o ∧ rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      hs_member (PathCompact Q e) (PathPartner Q e)
        (GramBounds Q e o f ∧
        ((∀ x y z, PathCompact Q e x y z ↔
          PacketCubic Q e o (GramEntry Q e o true) (e,x) (e,y) z) ∧
        ∀ x y z, PathPartner Q e x y z ↔ ∃ r a t,
          GramEntry Q e o false (e,x) (e,y) r ∧ IntrinsicSum Q r a o ∧
          hs_cube Q e o a t ∧ ac_recip Q e o t z)) := by
  obtain ⟨mark,all⟩ := pointlaw_closure h
  refine ⟨mark,?_⟩
  intro e ee
  have sol := (all e ee).1
  obtain ⟨o,f,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨o,f,ra_origin w,sol,(hs_member_rule sol _).mp ⟨spectral_bounds w,spectral_faces w⟩⟩

end

/-! ## RHUnitRowCriterion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a i j k s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A H G : X → X → Prop}

theorem unitrow_motion (h : (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∃ e, Q e e) ∧
    (∀ e, Q e e → ∃ o f, Origin Q o ∧ Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, LocalStep Q e f x y ↔ ProjectionLink Q e o e x y) ∧
    (∀ x y, ProjectionLink Q e o e x y ↔ IntrinsicSum Q e x y) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (∀ o a x y, Origin Q o → (PairLink Q o a x y ↔ IntrinsicSum Q a x y)) ∧
    (∀ x y u, ∃ v, PairLink Q x y u v ∧
      ∀ w, PairLink Q x y u w ↔ Contact.Row Q w v) ∧
    (∀ t x k, PairLink Q t x t k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :=
  recenter_motion ⟨h.1,unitrow_expand h.2⟩

theorem unitrow_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    Q e e ∧ (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  constructor
  · rintro ⟨ee,K,L,s⟩
    exact ⟨ee,unitrow_equiv.mp (recenter_all s ee)⟩
  rintro ⟨ee,h⟩
  exact recenter_criterion.mpr (recenter_at (unitrow_expand h) ee)

end

/-! ## RHAxisReadMotion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k p q r t u v w x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- The displacement is addition. Agreement is preserved and
    reflected for arbitrary inputs. Three further turns give the inverse. -/
theorem axisread_motion (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∃ e, Q e e) ∧
    (∀ e, Q e e → ∃ o f, Origin Q o ∧ Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, LocalStep Q e f x y ↔ ProjectionLink Q e o e x y) ∧
    (∀ x y, ProjectionLink Q e o e x y ↔ IntrinsicSum Q e x y) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (∀ o a x y, Origin Q o → (PairLink Q o a x y ↔ IntrinsicSum Q a x y)) ∧
    (∀ x y u, ∃ v, PairLink Q x y u v ∧
      ∀ w, PairLink Q x y u w ↔ Contact.Row Q w v) ∧
    (∀ t x k, PairLink Q t x t k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :=
  unitrow_motion ⟨h.1,axisread_extract h.2⟩

theorem axisread_previous :
    ((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ↔
    (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a :=
  axisread_criterion.symm.trans pointlaw_criterion

end

/-! ## RHAxisReadWitness -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l p q r s t u v w x z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- A path rooted at c extends to a paired change. Its partner at
    z contacts c. Any other aligned b contacting c has that same
    row, so even the name b can be realized. -/
theorem axisread_partner (w : rw_marked Q z o f M D P)
    (zz : Q z z) (bc : Q b c) (zb : Contact.A Q z b)
    (cc : ContactPath Q z c z c) :
    ∃ H, Contact.Paired Q H (ContactPath Q z c) ∧ H z b := by
  obtain ⟨_,ret⟩ := incidence_image w cc
  have p := repeat_paired.mpr (sc_swap w.1 (repeat_paired.mp (incidence_return.mp ret)))
  obtain ⟨a,za⟩ := p.1.1 z
  have ba := (p.1.2.2 za b).mp (local_incidence zb)
  have row := ge_touch (frame_direction.mp ba) bc ((p.2.2 za cc).mp zz)
  exact ⟨_,reread_names p,a,za,am_rev row⟩

/-- A detected contact on the changing row gives a path based at
    this very row. No separate reference is chosen. -/
theorem axisread_witness (w : rw_marked Q z o f M D P)
    (h : (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) (zz : Q z z) :
    (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u := by
  obtain ⟨det,u,v,zu,uv,all⟩ := h
  have cover := incidence_identity w
  have extend := fun a => incidence_image (a:=a) w
  refine ⟨?_,u,v,zu,(incidence_compare cover extend).mp uv,?_⟩
  · intro zx
    rcases det zx with zero|⟨_,_,i,p,zi,ix⟩
    · exact .inl zero
    obtain ⟨j,zj⟩ := p.2.1.1 z
    exact .inr ⟨i,j,incidence_return.mpr (incidence_pair w.1 cover p zi zj),
      incidence_lift p zi zi (cover z),ix⟩
  intro b c j bc zb cc xj
  obtain ⟨_,p,hit⟩ := axisread_partner w zz bc zb cc
  exact (incidence_compare cover extend).mp (all _ _ p b j hit xj)

theorem axisread_finite (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u) := by
  have res := axisread_extract h
  obtain ⟨own,cyc⟩ := axisread_necessary res
  obtain ⟨sym,ret⟩ := unitrow_reverse_iff.mp res.2
  intro x k t
  constructor
  · intro kt
    obtain ⟨e,ee⟩ := recenter_mark ret kt
    obtain ⟨_,_,_,s⟩ := unitrow_criterion.mpr ⟨ee,res⟩
    obtain ⟨o,d,zero,l⟩ := (recenter_split.mp ret).1 x k t kt
    have short := (pointlaw_bounded s ee zero).mpr (recenter_rev l)
    refine ⟨o,d,k,zero,fun _ _ _ _ => pointlaw_invariant s ee zero,short,short,sym _ _ kt,?_⟩
    intro kk
    obtain ⟨_,_,_,p⟩ := unitrow_criterion.mpr ⟨kk,res⟩
    obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp p)
    exact axisread_witness w ⟨fun kx => (own k x kk kx).2.2,cyc k x kk⟩ kk
  rintro ⟨o,d,z,zero,_,l,r,tz,_⟩
  exact (ret x k t).mpr ⟨o,d,z,zero,recenter_rev (pointlaw_link l),pointlaw_link r,sym _ _ tz⟩

end

/-! ## RHAxisReadRecord -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A R T U V H G : X → X → Prop}

/-- Recover the assumptions, both directions of the motion laws,
    the decoder and the recording rule from a solution alone.
    The input relation here is its normalized presentation. -/
theorem axisread_record (s : rax_solution Q e K L) (ee : Q e e) :
    hs_member K L (
    ((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u)) ∧
    ((∃ e, Q e e) ∧
    (∀ e, Q e e → ∃ o f, Origin Q o ∧ Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, LocalStep Q e f x y ↔ ProjectionLink Q e o e x y) ∧
    (∀ x y, ProjectionLink Q e o e x y ↔ IntrinsicSum Q e x y) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (∀ o a x y, Origin Q o → (PairLink Q o a x y ↔ IntrinsicSum Q a x y)) ∧
    (∀ x y u, ∃ v, PairLink Q x y u v ∧
      ∀ w, PairLink Q x y u w ↔ Contact.Row Q w v) ∧
    (∀ t x k, PairLink Q t x t k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    (∀ F : X → X → X → Prop, F = K ∨ F = L →
    let T := ContactLevel (Links F)
    Equivalent Q T ∧
    (∀ i, (∃ r, ∀ y, F r y i) ↔ Contact.Row Q e i) ∧
    (∀ x y z, K x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathCompact T i x y z) ∧
    (∀ x y z, L x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathPartner T i x y z) ∧
    (∀ x k t, T k t ↔ ∃ o d z, Origin T o ∧
      PairLink T x k d o ∧ PairLink T d o x z ∧ T t z ∧
      (T z z → (Contact.A T z x → Origin T x ∨ ∃ H G i, Contact.Paired T H G ∧ H z i ∧ T i x) ∧
      ∃ u v, Contact.A T z u ∧ Contact.Match T u z z v ∧
        ∀ H G, Contact.Paired T H G → ∀ i j, H z i → G x j → Contact.Match T i j v u))) ∧
    (∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
      (∀ i, Q i i ↔ ∃ U V, rax_solution R i U V) ∧
      ∀ i, Q i i → let T := PathLevel R i
    Equivalent Q T ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact R i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner R i x y b) ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact T i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner T i x y b)) ∧
    (∀ Z, Z ↔ hs_member K L Z)) := by
  have h := axisread_criterion.mp ⟨e,K,L,ee,s⟩
  refine (hs_member_rule s _).mp ⟨h,axisread_finite h.2,axisread_motion h,
    axisread_restore s ee,?_,hs_member_rule s⟩
  intro R side
  refine ⟨?_,fun i ii => axisread_compare s ee side ii⟩
  intro i
  have move := axisread_change s side i
  apply (act_loop s ee).symm.trans
  exact ⟨fun ⟨U,V,t⟩ => ⟨U,V,(move U V).mp t⟩,fun ⟨U,V,t⟩ => ⟨U,V,(move U V).mpr t⟩⟩

end

/-! ## RHAxisReadClosure -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A R T U V H G : X → X → Prop}

/-- Exact return at every cell. No inhabitedness assumption
    is needed to state the recovery at all available units. -/
theorem axisread_closure (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∀ k t, Q k t ↔ ∃ e, Q e e ∧
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧ Links (PathPartner Q e) k t) ∧
    ∀ e, Q e e →
    let K := PathCompact Q e
    let L := PathPartner Q e
    rax_solution Q e K L ∧
    (∀ U V, rax_solution Q e U V ↔
      (∀ x y a, U x y a ↔ K x y a) ∧ (∀ x y b, V x y b ↔ L x y b)) ∧
    (∃ o f, Origin Q o ∧ hs_member K L (GramBounds Q e o f)) ∧
    hs_member K L (
    ((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u)) ∧
    ((∃ e, Q e e) ∧
    (∀ e, Q e e → ∃ o f, Origin Q o ∧ Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, LocalStep Q e f x y ↔ ProjectionLink Q e o e x y) ∧
    (∀ x y, ProjectionLink Q e o e x y ↔ IntrinsicSum Q e x y) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (∀ o a x y, Origin Q o → (PairLink Q o a x y ↔ IntrinsicSum Q a x y)) ∧
    (∀ x y u, ∃ v, PairLink Q x y u v ∧
      ∀ w, PairLink Q x y u w ↔ Contact.Row Q w v) ∧
    (∀ t x k, PairLink Q t x t k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    (∀ F : X → X → X → Prop, F = K ∨ F = L →
    let T := ContactLevel (Links F)
    Equivalent Q T ∧
    (∀ i, (∃ r, ∀ y, F r y i) ↔ Contact.Row Q e i) ∧
    (∀ x y z, K x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathCompact T i x y z) ∧
    (∀ x y z, L x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathPartner T i x y z) ∧
    (∀ x k t, T k t ↔ ∃ o d z, Origin T o ∧
      PairLink T x k d o ∧ PairLink T d o x z ∧ T t z ∧
      (T z z → (Contact.A T z x → Origin T x ∨ ∃ H G i, Contact.Paired T H G ∧ H z i ∧ T i x) ∧
      ∃ u v, Contact.A T z u ∧ Contact.Match T u z z v ∧
        ∀ H G, Contact.Paired T H G → ∀ i j, H z i → G x j → Contact.Match T i j v u))) ∧
    (∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
      (∀ i, Q i i ↔ ∃ U V, rax_solution R i U V) ∧
      ∀ i, Q i i → let T := PathLevel R i
    Equivalent Q T ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact R i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner R i x y b) ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact T i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner T i x y b)) ∧
    (∀ Z, Z ↔ hs_member K L Z)) := by
  refine ⟨axisread_contacts.mp h,?_⟩
  intro e ee K L
  have prev := axisread_previous.mp ⟨⟨e,e,ee⟩,h⟩
  obtain ⟨o,f,zero,s,info⟩ := (spectral_closure prev).2 e ee
  refine ⟨s,?_,⟨o,f,zero,(hs_member_rule s _).mp (hs_member_read info).1⟩,axisread_record s ee⟩
  intro U V
  exact (hs_literal_solution (Q:=Q) (e:=e) (K:=U) (L:=V)).trans
    ⟨fun h' => ((incidence_equation s).2.1 U V).mp h'.2,fun a =>
      ⟨(hs_literal_solution.mp s).1,((incidence_equation s).2.1 U V).mpr a⟩⟩

/-- An actual nonempty example checked independently of the
    general implication. -/
theorem axisread_exists :
    ∃ (X : Type) (Q : X → X → Prop),
    ((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ∧
    (∀ k t, Q k t ↔ ∃ e, Q e e ∧
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧ Links (PathPartner Q e) k t) ∧
    ∀ e, Q e e →
    let K := PathCompact Q e
    let L := PathPartner Q e
    rax_solution Q e K L ∧
    (∀ U V, rax_solution Q e U V ↔
      (∀ x y a, U x y a ↔ K x y a) ∧ (∀ x y b, V x y b ↔ L x y b)) ∧
    (∃ o f, Origin Q o ∧ hs_member K L (GramBounds Q e o f)) ∧
    hs_member K L (
    ((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u)) ∧
    ((∃ e, Q e e) ∧
    (∀ e, Q e e → ∃ o f, Origin Q o ∧ Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, LocalStep Q e f x y ↔ ProjectionLink Q e o e x y) ∧
    (∀ x y, ProjectionLink Q e o e x y ↔ IntrinsicSum Q e x y) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (∀ o a x y, Origin Q o → (PairLink Q o a x y ↔ IntrinsicSum Q a x y)) ∧
    (∀ x y u, ∃ v, PairLink Q x y u v ∧
      ∀ w, PairLink Q x y u w ↔ Contact.Row Q w v) ∧
    (∀ t x k, PairLink Q t x t k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    (∀ F : X → X → X → Prop, F = K ∨ F = L →
    let T := ContactLevel (Links F)
    Equivalent Q T ∧
    (∀ i, (∃ r, ∀ y, F r y i) ↔ Contact.Row Q e i) ∧
    (∀ x y z, K x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathCompact T i x y z) ∧
    (∀ x y z, L x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathPartner T i x y z) ∧
    (∀ x k t, T k t ↔ ∃ o d z, Origin T o ∧
      PairLink T x k d o ∧ PairLink T d o x z ∧ T t z ∧
      (T z z → (Contact.A T z x → Origin T x ∨ ∃ H G i, Contact.Paired T H G ∧ H z i ∧ T i x) ∧
      ∃ u v, Contact.A T z u ∧ Contact.Match T u z z v ∧
        ∀ H G, Contact.Paired T H G → ∀ i j, H z i → G x j → Contact.Match T i j v u))) ∧
    (∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
      (∀ i, Q i i ↔ ∃ U V, rax_solution R i U V) ∧
      ∀ i, Q i i → let T := PathLevel R i
    Equivalent Q T ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact R i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner R i x y b) ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact T i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner T i x y b)) ∧
    (∀ Z, Z ↔ hs_member K L Z)) := by
  obtain ⟨X,Q,h,_⟩ := pointlaw_exists
  have a := axisread_previous.mpr h
  exact ⟨X,Q,a,axisread_closure a.2⟩

end

/-! ## RHOpposed -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q H G A B : X → X → Prop}
variable {e i j k t u v x y z d : X}

/-- Existence of a nonempty example with the same criterion. -/
theorem opposed_exists :
    ∃ (X : Type) (Q : X → X → Prop),
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) ∧
    (∀ k t, Q k t ↔ ∃ e, Q e e ∧
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧ Links (PathPartner Q e) k t) := by
  obtain ⟨X,Q,⟨live,old⟩,contacts,_⟩ := axisread_exists
  exact ⟨X,Q,live,opposed_all old,contacts⟩

end

/-! ## RHViewsSelection -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T : X → X → Prop}
variable {x y k z o : X}

theorem views_exists :
    ∃ (X : Type) (Q : X → X → Prop), (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) := by
  obtain ⟨X,Q,h,old,_⟩ := opposed_exists
  obtain ⟨once,center⟩ := views_criterion.mpr (views_equivalent.mpr old)
  exact ⟨X,Q,h,once,center h⟩

end

/-! ## RHDirectionalSelection -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y i j k z o e a d t : X}

theorem directional_exists :
    ∃ (X : Type) (Q : X → X → Prop), (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) := by
  obtain ⟨X,Q,h⟩ := views_exists
  exact ⟨X,Q,directional_from_views h⟩

end

/-! ## RHOverlapSelection -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y k z o e a d t : X}

theorem overlap_exists :
    ∃ (X : Type) (Q : X → X → Prop), (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) := by
  obtain ⟨X,Q,h⟩ := directional_exists
  exact ⟨X,Q,overlap_reverse h⟩

end

/-! ## RHPencilSelection -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A : X → X → Prop}
variable {x i j k z o a d t : X}

theorem pencil_exists :
    ∃ (X : Type) (Q : X → X → Prop), (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a := by
  obtain ⟨X,Q,h⟩ := overlap_exists
  exact ⟨X,Q,pencil_reverse h⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
