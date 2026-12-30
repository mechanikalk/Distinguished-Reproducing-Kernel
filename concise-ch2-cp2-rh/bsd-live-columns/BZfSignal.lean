import BZfCross
import BZfCopies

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Read b copies on a nonzero stride of the very row selected by u. -/
def BZfSignal (Q : X → X → Prop) (e o A B p i n u : X) (F G : X → X → Prop) (b : X) : Prop :=
  ∃ d H y l, IntrinsicSum Q i e l ∧
    BZfStride Q e o p (BFsKeep Q o (BFsInside Q e o u) G) d H ∧ Within Q e o d l ∧
    BKAt Q e o H n p y ∧ ¬ SameRow Q y o ∧ BZfCopies Q e o A B p i n F H b

def BZfScale (Q : X → X → Prop) (e o A B i : X) (F : X → X → Prop) (s : X) : Prop :=
  BVOutside Q e o (fun p => ∀ n H, rc_count Q e o n → ¬ SameRow Q n o →
    BOData Q e o H → (∀ y, BKAt Q e o H n p y → ¬ SameRow Q y o) →
    ∀ b, BZfCopies Q e o A B p i n F H b ↔ SameRow Q b s)

/-- Every required prime outside the fixed exceptions gives exactly one
    multiplicity. Existence uses the signed loss at this very crossing. -/
theorem bzf_scale (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (scale : BZfScale Q e o A B i F s) :
    BVOutside Q e o (fun p => ∀ n m c x j d t u y l, rc_count Q e o n → ¬ SameRow Q n o →
      BZdCross Q e o n m c x j d t u y l G → CountDvd Q e o p t →
      BZfColumn Q e o A B i n p u y G ∧
        ∀ b, BZfSignal Q e o A B p i n u F G b ↔ SameRow Q b s) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  refine bv_map scale ?_
  intro p hp test n m c x j d t u y l hn nn cross pt
  have col := bzf_cross w hA hB mask path hn nn cross hp pt
  obtain ⟨_,_,_,_,⟨ht,_,nt,_⟩,_⟩ := cross
  have src := bfs_keep w data (bfs_inside w (count_mul w hn ht nt))
  have read : ∀ a H z, BZfStride Q e o p (BFsKeep Q o (BFsInside Q e o u) G) a H →
      BKAt Q e o H n p z → ¬ SameRow Q z o →
      ∀ b, BZfCopies Q e o A B p i n F H b ↔ SameRow Q b s := by
    intro a H z step obs nz
    have out := (bzf_layer w src hp step).2
    exact test n H hn nn out (fun v other vo => nz (am_trans
      ((bk_at_data w out hn).2.2 p p z v hp.1 hp.2.1 am_refl obs other) vo))
  refine ⟨col,?_⟩
  intro b
  constructor
  · rintro ⟨a,H,z,k,_,run,_,obs,nz,hit⟩
    exact (read a H z run obs nz b).mp hit
  intro bs
  obtain ⟨a,H,z,k,ik,run,ak,obs,nz⟩ := bzf_live col
  exact ⟨a,H,z,k,ik,run,ak,obs,nz,(read a H z run obs nz b).mpr bs⟩

#print axioms BZfSignal
#print axioms BZfScale
#print axioms bzf_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
