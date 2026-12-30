import HPMixed

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

/-- A member's test against itself supplies both the reality of the
    square and skewness before squaring. -/
theorem hp_skew (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F) (dd : am_mul Q e o d d z)
    (mode : HPMode Q e o K L d I F R φ ρ) :
    am_star Q e o z z ∧ ∀ c, am_star Q e o d c → IntrinsicSum Q d c o := by
  obtain ⟨mem,⟨i,hi,live⟩,all⟩ := mode
  obtain ⟨A,m,B,pa,pm,test,zm,ab⟩ :=
    graph_diagonal (φ:=φ) (ρ:=ρ) w k' l' dd idx (all φ ρ mem)
  have nz := fun zero : SameRow Q m o => live (test.mp zero i hi)
  exact ⟨graph_real_factor w (ro_self w pm) nz zm
    (ro_difference w (ro_self w pa) am_star_zero ab),
    fun _ => graph_skew w pa ⟨pm,nz⟩ dd zm ab⟩

/-- Same square, same observations, including the same witnesses. -/
theorem hp_same_square (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F) (dd : am_mul Q e o d d z) (cc : am_mul Q e o c c z)
    (mode : HPMode Q e o K L d I F R φ ρ) : HPMode Q e o K L c I F R φ ρ := by
  refine ⟨mode.1,mode.2.1,?_⟩
  intro ψ σ mem
  refine index_map idx (mode.2.2 ψ σ mem) ?_
  intro j t _ pair
  obtain ⟨A,rs,_⟩ := ap_total w (ρ j) (σ j)
  obtain ⟨m,xy,_⟩ := ap_total w (φ j) (ψ j)
  obtain ⟨B,zm,_⟩ := am_total w (am_closed w dd (ad_axis w dd)) m
  exact (graph_pair_iff w k' l' cc rs xy zm).mpr ((graph_pair_iff w k' l' dd rs xy zm).mp pair)

/-- On either orientation of a quarter turn, undoing that turn carries
    a skew displacement to a self-adjoint scalar, with a unique row. -/
theorem hp_undo_turn (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (dc : am_star Q e o d c) (sk : IntrinsicSum Q d c o) :
    ∃ h, am_mul Q e o i h d ∧ am_star Q e o h h ∧
      ∀ b, am_mul Q e o i b d → SameRow Q b h := by
  have ri := turn_axis w hi
  obtain ⟨j,rj,ij,ji,_⟩ := am_star_total w ri
  obtain ⟨opp,inv⟩ := turn_star w hi ij
  obtain ⟨h,jd,_⟩ := am_total w rj d
  obtain ⟨u,ix,_⟩ := am_total w ri d
  obtain ⟨v,ic,_⟩ := am_total w ri c
  have eq := an_unique w (ag_distrib w sk ix ic (am_zero_right w ri))
    (ad_right w (an_group w) opp ix jd am_zero_left)
  have real := ac_star_product w ji dc jd (am_move w ic am_refl am_refl eq)
  obtain ⟨t,it,_⟩ := am_total w ri h
  have ih := am_move w it am_refl am_refl (am_rev (am_assoc w inv jd am_one_left it))
  have live := fun io : SameRow Q i o => am_one_live w ((am_zero w inv).mpr (.inl io))
  exact ⟨h,ih,real,fun _ ib => (am_cancel w live ib ih).mpr am_refl⟩

/-- The two adjoint laws concern the same mode and the same pairing.
    The reversed displacement retains every graph test but negates
    the recovered signed reading. -/
theorem hp_adjoint (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F) (dd : am_mul Q e o d d z)
    (mode : HPMode Q e o K L d I F R φ ρ) (hi : Turn Q e o i) :
    ∃ c h g a, am_star Q e o d c ∧ IntrinsicSum Q d c o ∧
      am_mul Q e o i h d ∧ am_mul Q e o i g c ∧
      am_star Q e o h h ∧ am_star Q e o g g ∧ IntrinsicSum Q h g o ∧
      (SameRow Q h g ↔ SameRow Q d o) ∧
      (∀ b, am_mul Q e o i b d → SameRow Q b h) ∧
      am_mul Q e o h h a ∧ IntrinsicSum Q a z o ∧
      HPMode Q e o K L c I F R φ ρ ∧
      (∀ x y u v t b, am_mul Q e o d x y → am_mul Q e o d u v → IntrinsicSum Q v t o →
        (ap_value Q e o y u b ↔ ap_value Q e o x t b)) ∧
      (∀ x y u v b, am_mul Q e o h x y → am_mul Q e o h u v →
        (ap_value Q e o y u b ↔ ap_value Q e o x v b)) := by
  obtain ⟨sz,skew⟩ := hp_skew w k' l' idx dd mode
  obtain ⟨c,rc,dc,cd,_⟩ := am_star_total w (ad_axis w dd)
  have sk := skew c dc
  obtain ⟨h,ih,sh,unique⟩ := hp_undo_turn w hi dc sk
  obtain ⟨g,ig,sg,_⟩ := hp_undo_turn w hi cd (an_swap w sk)
  obtain ⟨v,cc,_⟩ := am_total w rc c
  have cc' := am_move w cc am_refl am_refl
    (am_star_congr w (ac_star_product w dc dc dd cc) sz am_refl)
  have ri := turn_axis w hi
  obtain ⟨j,_,ij,_⟩ := am_star_total w ri
  have live := fun io : SameRow Q i o =>
    am_one_live w ((am_zero w (turn_star w hi ij).2).mpr (.inl io))
  obtain ⟨u,hg⟩ := (an_group w).reversible.toProbeSum.total h g
  obtain ⟨b,iu,_⟩ := am_total w ri u
  have uo := (am_cancel w live iu (am_zero_right w ri)).mpr
    ((an_group w).single (ag_distrib w hg ih ig iu) sk)
  have neg := (ag_rows w am_refl am_refl uo).mp hg
  obtain ⟨a,hh,_⟩ := am_total w (am_star_axis w sh) h
  obtain ⟨n,en,ii⟩ := hi
  obtain ⟨r,ar,_⟩ := (an_group w).inverse a
  have rz := am_congr w (aq_quad w ii hh ih ih (sign_mul w en ar)) dd am_refl am_refl
  refine ⟨c,h,g,a,dc,sk,ih,ig,sh,sg,neg,?_,unique,hh,(ag_rows w am_refl rz am_refl).mp ar,
    hp_same_square w k' l' idx dd cc' mode,?_,fun _ _ _ _ _ hx hu => adjoint_pairing w sh hx hu⟩
  · constructor
    · intro eq
      have ho := ri_half_unique w ((ag_rows w am_refl (am_rev eq) am_refl).mp neg)
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 am_refl
      exact (am_zero w ih).mpr (.inr ho)
    intro blank
    exact (am_cancel w live ih ig).mpr (am_trans blank (am_rev ((aq_star_zero w dc).mpr blank)))
  intro x y u v t b dx du vt
  obtain ⟨_,cu,_⟩ := am_total w rc u
  have eq := an_unique w (ad_right w (an_group w) sk du cu am_zero_left) vt
  exact adjoint_pairing w dc dx (am_move w cu am_refl am_refl eq)

#print axioms hp_skew
#print axioms hp_same_square
#print axioms hp_undo_turn
#print axioms hp_adjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
