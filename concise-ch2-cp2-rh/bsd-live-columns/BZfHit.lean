import BZeModel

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

/-- Compare the two readings at the same endpoint with k copies
    of the actual signed total at spacing p. -/
def BZfHit (Q : X → X → Prop) (e o A B p k : X) (F G : X → X → Prop) (n : X) : Prop :=
  ∃ a b y d, BMvRead Q e o A B p k (fun _ _ => False) G n a ∧
    BMvRead Q e o A B p k F G n b ∧ BKAt Q e o G n p y ∧
    am_mul Q e o k y d ∧ IntrinsicSum Q b d a

/-- The count equation gives the same comparison at every positive endpoint. -/
theorem bzf_of_count (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hp : CountPrime Q e o p) (hk : rc_count Q e o k)
    (base : BARead Q e o A B p (fun _ _ => False) a b)
    (obs : BARead Q e o A B p F c d) (total : IntrinsicSum Q c k a) :
    BZfHit Q e o A B p k F G n := by
  obtain ⟨u,orig⟩ := (byd_supply w data hp hk base hn nn).1
  obtain ⟨v,marked⟩ := (byd_supply w data hp hk obs hn nn).1
  obtain ⟨y,atp⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
  obtain ⟨z,ky,_⟩ := am_total w (cd_axis w hk) y
  exact ⟨u,v,y,z,orig,marked,atp,ky,byd_multiple w data hp hn nn base obs total atp ky orig marked⟩

/-- A nonzero stride total can be cancelled, so the comparison
    recovers the count equation for any data row. -/
theorem bzf_hit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hp : CountPrime Q e o p) (hk : rc_count Q e o k)
    (base : BARead Q e o A B p (fun _ _ => False) a b)
    (obs : BARead Q e o A B p F c d)
    (live : ∀ y, BKAt Q e o G n p y → ¬ SameRow Q y o) :
    BZfHit Q e o A B p k F G n ↔ IntrinsicSum Q c k a := by
  refine ⟨?_,bzf_of_count w data hn nn hp hk base obs⟩
  rintro ⟨u,v,y,z,orig,marked,atp,ky,vz⟩
  have grp := an_group w
  obtain ⟨i,ci⟩ := grp.reversible.onto c a
  have hc : rc_count Q e o c := by
    obtain ⟨_,_,scan⟩ := obs
    exact (count_read_counts w scan).2.1
  have ha : rc_count Q e o a := by
    obtain ⟨_,_,scan⟩ := base
    exact (count_read_counts w scan).2.1
  obtain ⟨t,iy,_⟩ := am_total w (az_diff_axis w (cd_axis w hc) (cd_axis w ha) ci) y
  have vt := byd_multiple w data hp hn nn base obs ci atp iy orig marked
  have ay := am_star_axis w (whole_real w
    (bo_signed w (bo_sum_data w (bk_stride w data hp.1 hp.2.1)) atp))
  have ik := (am_cancel w (live y atp) (aq_comm w iy ay) (aq_comm w ky ay)).mpr
    (grp.cancel vt vz am_refl)
  exact (ag_rows w am_refl ik am_refl).mp ci

#print axioms BZfHit
#print axioms bzf_of_count
#print axioms bzf_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
