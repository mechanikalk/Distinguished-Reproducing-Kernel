import BZfStride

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


/-- At a prescribed depth all paths give the same signed total.
    Its actual magnitude bounds every such choice. -/
theorem bzf_peak (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hd : rc_count Q e o d) :
    ∃ H y m, BZfStride Q e o p G d H ∧ BKAt Q e o H n p y ∧
      rc_count Q e o m ∧ (SameRow Q y m ∨ IntrinsicSum Q y m o) ∧
      ∀ b W z, BZfStride Q e o p G b W → SameRow Q b d → BKAt Q e o W n p z →
        Box Q e o z m := by
  obtain ⟨H,path⟩ := bzf_supply (p:=p) (F:=G) hd
  have out := (bzf_layer w data hp path).2
  have totals := bo_sum_data w (bo_sum_data w (bk_stride w out hp.1 hp.2.1))
  obtain ⟨y,read⟩ := totals.1 n hn nn
  obtain ⟨m,hm,side⟩ : ∃ m, rc_count Q e o m ∧
      (SameRow Q y m ∨ IntrinsicSum Q y m o) := by
    rcases totals.2.1 n y hn nn read with pos|⟨m,hm,neg⟩
    · exact ⟨y,pos,.inl am_refl⟩
    exact ⟨m,hm,.inr (an_swap w neg)⟩
  refine ⟨H,y,m,path,read,hm,side,?_⟩
  intro b W z other bd obs
  have same := bzf_same w data hp path other (am_rev bd)
  have yz := biv_agree w out (bzf_layer w data hp other).2 same hp.1 hp.2.1 read obs
  exact bo_box w yz ⟨m,hm,bo_inside w,side.elim Or.inl (fun neg => .inr (an_swap w neg))⟩

/-- Select the largest magnitude through l, including depth zero.
    Keep its path and its signed reading at the original endpoint. -/
theorem bzf_maximum (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hl : rc_count Q e o l) :
    ∃ d H y m, BZfStride Q e o p G d H ∧ Within Q e o d l ∧ BKAt Q e o H n p y ∧
      rc_count Q e o m ∧ (SameRow Q y m ∨ IntrinsicSum Q y m o) ∧
      ∀ b W z, BZfStride Q e o p G b W → Within Q e o b l → BKAt Q e o W n p z →
        Box Q e o z m := by
  refine rc_induct hl (fun i => ∃ d H y m, BZfStride Q e o p G d H ∧
    Within Q e o d i ∧ BKAt Q e o H n p y ∧ rc_count Q e o m ∧
    (SameRow Q y m ∨ IntrinsicSum Q y m o) ∧
    ∀ b W z, BZfStride Q e o p G b W → Within Q e o b i → BKAt Q e o W n p z →
      Box Q e o z m) ?_ ?_
  · intro i io
    obtain ⟨H,y,m,path,read,hm,side,same⟩ := bzf_peak w data hp hn nn (rc_null io)
    refine ⟨i,H,y,m,path,bo_inside w,read,hm,side,?_⟩
    rintro b W z other ⟨a,ha,ba⟩ obs
    have hb := (bzf_layer w data hp other).1
    have bo := (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl io).mp ba)).1
    exact same b W z other (am_trans bo (am_rev io)) obs
  rintro i j hi ⟨d,H,y,m,path,di,read,hm,side,old⟩ ij
  obtain ⟨I,x,r,next,got,hr,sign,same⟩ := bzf_peak w data hp hn nn (rc_succ hi ij)
  rcases bds_bound w (.inl hm) hr with ⟨a,ha,_,ra⟩|mr
  · refine ⟨d,H,y,m,path,within_trans w di ⟨e,count_one w,ij⟩,read,hm,side,?_⟩
    intro b W z other bj obs
    rcases hs_row_cases w b j with eq|ne
    · exact be_extent w ⟨a,ha,ra⟩ (same b W z other eq obs)
    exact old b W z other (bqh_back w ij bj ne) obs
  refine ⟨j,I,x,r,next,bo_inside w,got,hr,sign,?_⟩
  intro b W z other bj obs
  rcases hs_row_cases w b j with eq|ne
  · exact same b W z other eq obs
  exact be_extent w mr (old b W z other (bqh_back w ij bj ne) obs)

#print axioms bzf_peak
#print axioms bzf_maximum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
