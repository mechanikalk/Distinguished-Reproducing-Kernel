import RHReach

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {H : X → X → Prop}

/-- Take the frame step. If it sends the mark back to the origin, first
    apply the paired motion twice. This instruction uses no scalar operation. -/
def Advance (M H : X → X → Prop) (e o x y : X) : Prop :=
  (¬ M e o ∧ M x y) ∨ (M e o ∧ ∃ u v, H x u ∧ H u v ∧ M v y)

theorem advance_step (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : RootMotion Q e H) :
    (∀ x, ∃ y, Advance M H e o x y) ∧
    ∀ {x y}, Advance M H e o x y → IntrinsicSum Q x e y := by
  rcases frame_cases w pin with tr|flip
  · have ne : ¬ M e o := fun eo => an_distinct w (tr eo) am_refl
    constructor
    · intro x
      obtain ⟨y,xy⟩ := w.2.1.1 x
      exact ⟨y,.inl ⟨ne,xy⟩⟩
    rintro x y (⟨_,xy⟩|⟨eo,_⟩)
    · exact tr xy
    exact (ne eo).elim
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨p,ep⟩ := w.2.1.1 e
  have po : p = o := pin (rw_exact pin (am_null w)) (g.cancel (flip ep) (zero e).2 am_refl)
  subst p
  obtain ⟨_,⟨_,en,ii⟩,_,total,mul⟩ := root_data w h
  constructor
  · intro x
    obtain ⟨u,xu⟩ := total x
    obtain ⟨v,uv⟩ := total u
    obtain ⟨y,vy⟩ := w.2.1.1 v
    exact ⟨y,.inr ⟨ep,u,v,xu,uv,vy⟩⟩
  rintro x y (⟨ne,_⟩|⟨_,u,v,xu,uv,vy⟩)
  · exact (ne ep).elim
  exact az_rotate w (an_twice w en ii (mul xu) (mul uv)) (flip vy) (zero y).1

/-- The successors visited by this one instruction are exactly the counts. -/
theorem visit_counts (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : RootMotion Q e H) : Visit (Advance M H e o) o x ↔ rc_count Q e o x := by
  obtain ⟨total,step⟩ := advance_step w pin h
  constructor
  · intro path
    exact path _ (rc_null am_refl) (fun _ _ ha ab => rc_succ ha (step ab))
  intro hx S so next
  refine rc_induct hx S ?_ ?_
  · intro a ao
    have same : a = o := pin (rw_exact pin (am_null w)) ao
    subst a
    exact so
  intro a b ha sa ab
  obtain ⟨c,ac⟩ := total a
  have rb := am_star_axis w (rc_self w (rc_succ ha ab))
  have cb : c = b := pin (rw_exact pin rb) ((an_group w).single (step ac) ab)
  subst c
  exact next a b sa ac

/-- Permit the frame and half turns only. The reachable set is precisely
    the signed integers in either form of the frame. -/
theorem walk_whole (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : RootMotion Q e H) : Walk M (Chain H H) o x ↔ Whole Q e o x := by
  constructor
  · intro path
    refine path _ (.inl (rc_null am_refl)) ?_ ?_
    · intro a b ha ab
      have one : Whole Q e o e := .inl (count_one w)
      rcases frame_cases w pin with tr|flip
      · exact whole_add w ha one (tr ab)
      obtain ⟨v,av,_⟩ := (an_group w).inverse a
      exact whole_add w one (whole_neg w ha av) (ro_back w (an_swap w (flip ab)) av)
    rintro a b ha ⟨c,ac,cb⟩
    obtain ⟨_,⟨_,en,ii⟩,_,_,mul⟩ := root_data w h
    exact whole_neg w ha (an_twice w en ii (mul ac) (mul cb))
  intro hx S so frame half
  have counts {a : X} (ha : rc_count Q e o a) : S a := by
    apply (visit_counts w pin h).mpr ha S so
    rintro x y sx (⟨_,xy⟩|⟨_,u,v,xu,uv,vy⟩)
    · exact frame x y sx xy
    exact frame v y (half x v sx ⟨u,xu,uv⟩) vy
  rcases hx with hc|⟨a,ha,ax⟩
  · exact counts hc
  exact half a x (counts ha) (root_opposite w pin h (am_star_axis w (rc_self w ha)) ax)

/-- The fixed part of the lattice is exactly the signed counts. -/
theorem whole_fixed (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) : Whole Q e o z ↔ Gaussian Q e o i z ∧ am_star Q e o z z := by
  constructor
  · exact fun hz => ⟨gaussian_real w hi hz,whole_real w hz⟩
  rintro ⟨⟨a,b,u,ha,hb,ib,au⟩,zz⟩
  obtain ⟨t,sum⟩ := (an_group w).reversible.toProbeSum.total z z
  have aa := gaussian_trace w hi ha hb ib au zz sum
  have za : z = a := pin (rw_exact pin (am_star_axis w (whole_real w ha)))
    (ri_half_unique w sum aa am_refl)
  subst z
  exact ha

/-- The square used for nonnegativity may have a root anywhere on the
    fixed scalar axis. Only the tested point has to be in the lattice. -/
theorem count_cone (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) : rc_count Q e o x ↔ Gaussian Q e o i x ∧ ro_real_square Q e o x := by
  constructor
  · exact fun hx => ⟨gaussian_real w hi (.inl hx),roc_nonnegative w hx⟩
  rintro ⟨hx,sq⟩
  obtain ⟨a,real,aa⟩ := id sq
  have self := ac_star_product w real real aa aa
  rcases (whole_fixed w pin hi).mpr ⟨hx,self⟩ with c|⟨n,hn,nx⟩
  · exact c
  exact rc_null (ro_proper w (roc_nonnegative w hn) sq nx).2

/-- Both restrictions are proper. Their witnesses are -1 and i. -/
theorem proper_layers (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    (∃ n, Whole Q e o n ∧ ¬ rc_count Q e o n) ∧
    Gaussian Q e o i i ∧ ¬ Whole Q e o i := by
  have gi := gaussian_turn w hi
  obtain ⟨n,en,ii⟩ := hi
  exact ⟨⟨n,.inr ⟨e,count_one w,en⟩,fun hn =>
    am_one_live w (ro_proper w (ro_unit w).1 (roc_nonnegative w hn) en).1⟩,
    gi,fun h => an_no_real_root w en ii (whole_real w h)⟩


/-- Three ways to use one frame. The corresponding sets also have
    intrinsic descriptions inside the largest walk. -/
def NumberLaws (Q : X → X → Prop) (e o i : X) (M H : X → X → Prop) : Prop :=
  (∀ z, Visit (Advance M H e o) o z ↔ rc_count Q e o z) ∧
  (∀ z, Walk M (Chain H H) o z ↔ Whole Q e o z) ∧
  (∀ z, Walk M H o z ↔ Gaussian Q e o i z) ∧
  (∀ z, Whole Q e o z ↔ Gaussian Q e o i z ∧ am_star Q e o z z) ∧
  (∀ z, rc_count Q e o z ↔ Gaussian Q e o i z ∧ ro_real_square Q e o z) ∧
  (∃ n, Whole Q e o n ∧ ¬ rc_count Q e o n) ∧
  Gaussian Q e o i i ∧ ¬ Whole Q e o i

theorem number_layers (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (h : RootMotion Q e H) :
    NumberLaws Q e o i M H := by
  obtain ⟨j,hj,ej,_⟩ := root_data w h
  exact ⟨fun _ => visit_counts w pin h,fun _ => walk_whole w pin h,fun _ =>
    (walk_lattice w pin h hj ej).trans ⟨gaussian_change w hj hi,gaussian_change w hi hj⟩,
    fun _ => whole_fixed w pin hi,fun _ => count_cone w pin hi,proper_layers w hi⟩

#print axioms number_layers
#print axioms advance_step
#print axioms visit_counts
#print axioms walk_whole
#print axioms whole_fixed
#print axioms count_cone
#print axioms proper_layers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
