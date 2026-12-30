import BZcModel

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

/-- Orient by the actual signed value d = j*T(n). Keep every divisor of n.
    The chosen multiplier is the first to reach that value. -/
def BZdFirst (Q : X → X → Prop) (e o n j d t u y l : X) (H : X → X → Prop) : Prop :=
  rc_count Q e o t ∧ ¬ SameRow Q t o ∧ am_mul Q e o n t u ∧
  BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) H) n y ∧
  am_mul Q e o j y l ∧ Within Q e o d l ∧
  ∀ s v z b, rc_count Q e o s → ¬ SameRow Q s o → Smaller Q e o s t →
    am_mul Q e o n s v → BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) H) n z →
    am_mul Q e o j z b → Smaller Q e o b d

theorem bzd_search (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hj : Whole Q e o j) (hd : rc_count Q e o d) (hN : rc_count Q e o N) :
    (∃ t u y l, BZdFirst Q e o n j d t u y l H) ∨
    ∀ s v z b, rc_count Q e o s → ¬ SameRow Q s o → Within Q e o s N →
      am_mul Q e o n s v → BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) H) n z →
      am_mul Q e o j z b → Smaller Q e o b d := by
  refine rc_induct hN (fun a => (∃ t u y l, BZdFirst Q e o n j d t u y l H) ∨
    ∀ s v z b, rc_count Q e o s → ¬ SameRow Q s o → Within Q e o s a →
      am_mul Q e o n s v → BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) H) n z →
      am_mul Q e o j z b → Smaller Q e o b d) ?_ ?_
  · intro a ao
    right
    rintro s v z b hs ns ⟨g,hg,sg⟩
    exact (ns (ro_proper w (roc_nonnegative w hs) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl ao).mp sg)).1).elim
  rintro i t hi (found|old) it
  · exact .inl found
  have ht := rc_succ hi it
  obtain ⟨u,hu,nt⟩ := cd_mul w hn ht
  have totals := bo_sum_data w (bo_sum_data w (bfs_keep w data (bfs_inside w hu)))
  obtain ⟨y,read⟩ := totals.1 n hn nn
  obtain ⟨l,jy,_⟩ := am_total w (am_star_axis w (whole_real w hj)) y
  rcases bsp_compare w hd (whole_mul w hj (totals.2.1 n y hn nn read) jy) with hit|low
  · exact .inl ⟨t,u,y,l,ht,roc_live w hi it,nt,read,jy,hit,
      fun s v z b hs ns st => old s v z b hs ns (bob_lower w it st)⟩
  right
  intro s v z b hs ns st nv obs jz
  rcases hs_row_cases w s t with eq|ne
  · have vu := am_congr w nv nt am_refl eq
    have yz := totals.2.2 n n y z hn nn am_refl read (bzb_same_scan w vu obs)
    obtain ⟨a,ha,na,la⟩ := low
    exact ⟨a,ha,na,(ag_rows w (am_congr w jy jz am_refl yz) am_refl am_refl).mp la⟩
  exact old s v z b hs ns (bqh_back w it st ne) nv obs jz

theorem bzd_first (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hj : Whole Q e o j) (hd : rc_count Q e o d)
    (read : BOTotal Q e o H n x) (jx : am_mul Q e o j x d) :
    ∃ t u y l, BZdFirst Q e o n j d t u y l H := by
  obtain ⟨a,ha,na,all⟩ := count_common_multiple w hn
  rcases bzd_search w data hn nn hj hd ha with done|before
  · exact done
  obtain ⟨u,hu,nu⟩ := cd_mul w hn ha
  have cover : BACovers Q e o n u := fun d hd nd dn =>
    cd_trans w (all d hd nd dn) ⟨n,hn,aq_comm w nu (cd_axis w ha)⟩
  have part := bfs_keep w data (bfs_inside w hu)
  obtain ⟨y,obs⟩ := (bo_sum_data w (bo_sum_data w part)).1 n hn nn
  have eq := bfs_prefix w data cover obs read
  exact (read_no_back w (before a u y d ha na (bo_inside w) nu obs
    (am_move w jx am_refl (am_rev eq) am_refl)) (bo_inside w)).elim

#print axioms BZdFirst
#print axioms bzd_search
#print axioms bzd_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
