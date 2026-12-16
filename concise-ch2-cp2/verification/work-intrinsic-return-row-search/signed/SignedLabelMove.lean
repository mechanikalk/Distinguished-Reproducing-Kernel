import SignedColumnReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}

/-- Rebuild a response solely from labels and the intrinsic sum.
    The second comparison recovers the image of x under the first
    label by testing it in every direction. -/
def hs_label_move (Q : X → X → Prop) (e x y v u : X) :=
  ∃ a b, hs_label Q e v y a ∧ IntrinsicSum Q v b u ∧
    ∀ t, ∃ c d r, hs_label Q e x t c ∧ hs_label Q e e c d ∧
      hs_label Q e a d r ∧ hs_label Q e b t r

theorem hs_label_move_iff (w : rw_marked Q e o f M D P) :
    hs_label_move Q e x y v u ↔ rmv Q e o x y v u := by
  constructor
  · rintro ⟨a,b,read,vb,tests⟩
    have vy := (hs_label_iff w).mpr read
    have ax := (hs_label_iff w).mp (ap_scalar w vy.1)
    exact ⟨a,b,vy,((hs_label_arithmetic w).2 a x b).mpr ⟨ax,tests⟩,vb⟩
  rintro ⟨a,b,vy,ab,vb⟩
  exact ⟨a,b,(hs_label_iff w).mp vy,vb,(((hs_label_arithmetic w).2 a x b).mp ab).2⟩

theorem hs_label_admitted (w : rw_marked Q e o f M D P) :
    rax_admits Q e (hs_label_move Q e) := by
  apply (rax_admission w).mpr
  refine ⟨?_,fun h => (hs_label_move_iff w).mp h⟩
  intro x y v
  obtain ⟨u,h⟩ := rmv_total w x y v
  exact ⟨u,(hs_label_move_iff w).mpr h⟩

/-- Admission for another graph means it is total and uses only
    output names of the rebuilt response. -/
theorem hs_label_admission (w : rw_marked Q e o f M D P) {Z : X → X → X → X → Prop} :
    rax_admits Q e Z ↔ (∀ x y v, ∃ u, Z x y v u) ∧
      ∀ x y v u, Z x y v u → hs_label_move Q e x y v u := by
  refine (rax_admission w).trans ?_
  exact ⟨fun h => ⟨h.1,fun _ _ _ _ z => (hs_label_move_iff w).mpr (h.2 z)⟩,
    fun h => ⟨h.1,fun z => (hs_label_move_iff w).mp (h.2 _ _ _ _ z)⟩⟩

/-- A single rebuilt family suffices to reproduce all the binary
    tests used to read its own labels, with no test on a second family. -/
theorem hs_restore_tests (w : rw_marked Q e o f M D P) :
    hs_transport Q R ↔ ∀ i j v k u t, hs_label_move Q e i j v u →
      hs_label_move Q e j i k t → (R u k ↔ R v t) := by
  constructor
  · intro h
    exact h _ (fun b ob => (hs_label_admitted w b ob).1)
  intro h
  apply (hs_transport_iff w).mpr
  intro x y a xy
  refine hs_move_reduce w ?_ xy
  intro i j v k u t l r
  exact h i j v k u t ((hs_label_move_iff w).mpr l) ((hs_label_move_iff w).mpr r)

/-- The full return equations can now use the rebuilt response
    without a response variable or separate admission tests. -/
theorem hs_label_return :
    rax_solution Q e K L ↔ rw_at Q e ∧
      (∀ x y z, K x y z ↔ rf_value Q (hs_label_move Q e) e x y z) ∧
      (∀ x y z, L x y z ↔ rf_partner Q (hs_label_move Q e) e x y z) := by
  constructor
  · intro sol
    obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
    have rule := (rax_admission w).mp (hs_label_admitted w)
    exact ⟨⟨o,f,M,D,P,w⟩,fun x y z => (k x y z).trans (raq_compact w rule).symm,
      fun x y z => (l x y z).trans (raq_partner w rule).symm⟩
  rintro ⟨⟨o,f,M,D,P,w⟩,k,l⟩
  exact rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,_,hs_label_admitted w,k,l⟩

/-- On its own contacts the table can instead use the displacement
    observation from the rebuilt response. -/
theorem hs_label_face :
    hs_face K ↔ ∃ e o f M D P, rw_marked (Links K) e o f M D P ∧
      hs_feedback_channel (Links K) e o (hs_label_move (Links K) e) K := by
  constructor
  · intro h
    obtain ⟨e,u⟩ := hs_face_unit h
    rcases hs_face_at h u with ⟨off,s⟩|⟨on,s⟩
    · obtain ⟨⟨o,f,M,D,P,w⟩,k,_⟩ := hs_label_return.mp s
      have p := (hs_label_admitted w o (ra_origin w)).1
      exact ⟨e,o,f,M,D,P,w,(hs_feedback_self w p).mpr (.inl ⟨off,k⟩)⟩
    obtain ⟨⟨o,f,M,D,P,w⟩,_,l⟩ := hs_label_return.mp s
    have p := (hs_label_admitted w o (ra_origin w)).1
    exact ⟨e,o,f,M,D,P,w,(hs_feedback_self w p).mpr ((hs_channel_raw w p).mpr (.inr ⟨on,l⟩))⟩
  rintro ⟨e,o,f,M,D,P,w,h⟩
  exact hs_feedback_face.mpr ⟨e,o,f,M,D,P,_,w,(hs_label_admitted w o (ra_origin w)).1,h⟩

/-- Rebuilding on either face gives exactly the same response graph,
    including every allowed name of every output. -/
theorem hs_label_move_both (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ x y v u, (hs_label_move Q e x y v u ↔ hs_label_move (Links K) e x y v u) ∧
      (hs_label_move Q e x y v u ↔ hs_label_move (Links L) e x y v u) := by
  have labels := (hs_all_transport w first second).2
  have send {S T : X → X → Prop} (read : ∀ x y a, hs_label S e x y a → hs_label T e x y a)
      (sum : ∀ x y a, IntrinsicSum S x y a → IntrinsicSum T x y a)
      {x y v u} (h : hs_label_move S e x y v u) : hs_label_move T e x y v u := by
    obtain ⟨a,b,vy,vb,test⟩ := h
    refine ⟨a,b,read _ _ _ vy,sum _ _ _ vb,?_⟩
    intro t
    obtain ⟨c,d,r,xt,ec,ad,bt⟩ := test t
    exact ⟨c,d,r,read _ _ _ xt,read _ _ _ ec,read _ _ _ ad,read _ _ _ bt⟩
  have carry {T : X → X → Prop} (read : ∀ x y a, ap_value Q e o x y a ↔ hs_label T e x y a)
      (sum : ∀ x y a, IntrinsicSum Q x y a ↔ IntrinsicSum T x y a)
      (x y v u : X) : hs_label_move Q e x y v u ↔ hs_label_move T e x y v u :=
    ⟨fun h => send (fun i j k g => (read i j k).mp ((hs_label_iff w).mpr g))
        (fun i j k => (sum i j k).mp) h,
      fun h => send (fun i j k g => (hs_label_iff w).mp ((read i j k).mpr g))
        (fun i j k => (sum i j k).mpr) h⟩
  intro x y v u
  exact ⟨carry (fun i j k => (labels i j k).1) (fun _ _ _ => (hs_sums_faces w first second).1) x y v u,
    carry (fun i j k => (labels i j k).2) (fun _ _ _ => (hs_sums_faces w first second).2) x y v u⟩

#print axioms hs_label_move
#print axioms hs_label_move_iff
#print axioms hs_label_admitted
#print axioms hs_label_admission
#print axioms hs_restore_tests
#print axioms hs_label_return
#print axioms hs_label_face
#print axioms hs_label_move_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
