import BZdFactors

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

/-- Compare the column of a smaller new prime to the full difference
    from the same base v. No other columns in v change. -/
theorem bzd_exchange (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (first : BZdFirst Q e o n j d t u y l H)
    (ha : rc_count Q e o a) (pa : am_mul Q e o p a t) (nv : am_mul Q e o n a v)
    (base : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) H) n z)
    (jz : am_mul Q e o j z b) (bg : IntrinsicSum Q b g d)
    (hq : CountPrime Q e o q) (qp : Smaller Q e o q p) (fresh : ¬ CountDvd Q e o q v)
    (qv : am_mul Q e o q v r) :
    ∃ z₁ y₁ l₁, BOTotal Q e o (BFsKeep Q o (BFsInside Q e o r) H) n y₁ ∧
      BOTotal Q e o (BFsKeep Q o (CountDvd Q e o q) (BFsKeep Q o (BFsInside Q e o r) H)) n z₁ ∧
      IntrinsicSum Q z z₁ y₁ ∧ am_mul Q e o j z₁ l₁ ∧ Smaller Q e o l₁ g := by
  have na := fun ao => first.2.1 ((am_zero w pa).mpr (.inr ao))
  obtain ⟨s,hs,qa⟩ := cd_mul w hq.1 ha
  have live := fun so => ((am_zero w qa).mp so).elim hq.2.1 na
  have hv := count_mul w hn ha nv
  have ns := aq_comm w (am_compose w qa (aq_comm w nv (cd_axis w ha)) qv) (cd_axis w hn)
  have row := bfs_keep w data (bfs_inside w (count_mul w hq.1 hv qv))
  obtain ⟨y₁,obs⟩ := (bo_sum_data w (bo_sum_data w row)).1 n hn nn
  obtain ⟨l₁,jy,_⟩ := am_total w (ad_axis w jz) y₁
  have low := first.2.2.2.2.2.2 s r y₁ l₁ hs live (bzd_less w ha na qp pa qa) ns obs jy
  obtain ⟨z',z₁,old,lost,add⟩ := bzb_delete w data hq hv qv fresh hn nn obs
  have total := bo_sum_data w (bo_sum_data w (bfs_keep w data (bfs_inside w hv)))
  have zz := (ag_rows w (total.2.2 n n z' z hn nn am_refl old base) am_refl am_refl).mp add
  obtain ⟨a₁,j₁,_⟩ := am_total w (ad_axis w jz) z₁
  exact ⟨z₁,y₁,a₁,obs,lost,zz,j₁,byn_sub w (ag_distrib w zz jz j₁ jy) bg (bo_inside w) low⟩

#print axioms bzd_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
