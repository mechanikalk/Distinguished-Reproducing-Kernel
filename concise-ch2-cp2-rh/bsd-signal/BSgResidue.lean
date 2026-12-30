import BRvReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Compare the reciprocal double total with the count of affine cells
    left after marking. The same correction is used for every clearing. -/
def BSgAt (Q : X → X → Prop) (e o A B : X) (H G : X → X → Prop) (p : X) : Prop :=
  ∃ c N, BVTally Q e o A B p H N ∧ IntrinsicSum Q c e N ∧
    ∀ m l a v z, rc_count Q e o m → ¬ CountDvd Q e o p m → am_mul Q e o p m l →
      BOTotal Q e o (BSpSlice Q e o G l) p a → am_mul Q e o m c v →
      IntrinsicSum Q a v z → BPEven Q e o p z

def BSgFit (Q : X → X → Prop) (e o A B : X) (H G : X → X → Prop) : Prop :=
  BVOutside Q e o (BSgAt Q e o A B H G)

/-- The corrected total is a signed multiple of p plus m times the
    discrepancy. This retains the sign and size before the zero test. -/
theorem bsg_residue (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hp : CountPrime Q e o p) (hm : rc_count Q e o m) (pm : am_mul Q e o p m l)
    (px : G p x) (cx : IntrinsicSum Q c x q) (pd : IntrinsicSum Q p d q)
    (mean : BOTotal Q e o (BSpSlice Q e o G l) p a)
    (mc : am_mul Q e o m c v) (av : IntrinsicSum Q a v z)
    (md : am_mul Q e o m d b) :
    ∃ u, BPEven Q e o p u ∧ IntrinsicSum Q u b z := by
  obtain ⟨y,mx,_⟩ := am_total w (cd_axis w hm) x
  obtain ⟨r,ev,ry⟩ := bcn_residue w data hp hm pm px mx mean
  obtain ⟨t,mq,_⟩ := am_total w (cd_axis w hm) q
  have yv := ag_distrib w (an_swap w cx) mx mc mq
  have lb := ag_distrib w pd (aq_comm w pm (cd_axis w hm)) md mq
  obtain ⟨u,rl⟩ := (an_group w).reversible.toProbeSum.total r l
  exact ⟨u,bp_even_add w ev (bhc_signed ⟨m,hm,pm⟩) rl,
    defect_assoc w rl lb (az_rotate w ry yv av)⟩

theorem bsg_test (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hp : CountPrime Q e o p) (hm : rc_count Q e o m) (miss : ¬ CountDvd Q e o p m)
    (pm : am_mul Q e o p m l) (px : G p x) (cx : IntrinsicSum Q c x q)
    (hd : Whole Q e o d) (pd : IntrinsicSum Q p d q)
    (mean : BOTotal Q e o (BSpSlice Q e o G l) p a)
    (mc : am_mul Q e o m c v) (av : IntrinsicSum Q a v z) :
    BPEven Q e o p z ↔ BPEven Q e o p d := by
  obtain ⟨b,md,_⟩ := am_total w (cd_axis w hm) d
  obtain ⟨u,ev,ub⟩ := bsg_residue w data hp hm pm px cx pd mean mc av md
  constructor
  · intro ez
    exact (bp_even_product w hp (.inl hm) hd md (bp_even_diff w ez ev (an_swap w ub))).resolve_left
      (fun em => miss (bp_even_count w hp hm em))
  intro ed
  exact bp_even_add w ev (bp_even_times w ed (.inl hm)
    (aq_comm w md (am_star_axis w (whole_real w hd)))) ub

#print axioms BSgAt
#print axioms BSgFit
#print axioms bsg_residue
#print axioms bsg_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
