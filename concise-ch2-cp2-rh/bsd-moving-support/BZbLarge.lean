import BZbWalk
import BZbFixed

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

/-- Adjoining one sufficiently large prime to a support restores one
    filtered column and one spaced difference for each divisor pass.
    A repeated prime leaves the entire row unchanged. -/
theorem bzb_large (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (hy : rc_count Q e o y) (py : am_mul Q e o p y z)
    (pa : BUCoeff Q e o A B h p a)
    (hc : rc_count Q e o c) (box : Box Q e o a c) (ce : IntrinsicSum Q c e v)
    (hs : rc_count Q e o s) (sp : Within Q e o s p)
    (sv : am_mul Q e o s v x) (save : Within Q e o x p)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (ri : IntrinsicSum Q r i t) (ej : IntrinsicSum Q e i j)
    (se : IntrinsicSum Q t e s) (jl : IntrinsicSum Q j e l)
    (band : BZbBand Q e o k r e b (BFsKeep Q o (BFsInside Q e o y) G)) :
    BZbBand Q e o k s l b (BFsKeep Q o (BFsInside Q e o z) G) := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have hz := count_mul w hp.1 hy py
  have ok := bfs_inside w hz
  have kept := bfs_keep w data (bfs_inside w hy)
  rcases cd_decide w hp.1 hy with hit|miss
  · have old := bzb_move w (bfs_keep w data ok) kept (bfs_dup w data hp hy py hit) band
    intro n u hn nn obs
    obtain ⟨all,late⟩ := old n u hn nn obs
    exact ⟨be_more w hn (within_trans w ⟨i,hi,ri⟩ ⟨e,count_one w,se⟩) all,
      fun bn => be_more w hn ⟨j,count_add w (count_one w) hi ej,an_swap w jl⟩ (late bn)⟩
  have cut := bfs_keep w (bsp_cut_data w data hp) ok
  have stable := bfs_stable w hp hz ⟨y,hy,py⟩
  exact bzb_walk w hA hB mask path hp keep ok stable pa hc box ce hs sp sv save
    hk hr (count_one w) ri ej se jl (bo_inside w)
    (bzb_move w cut kept (bfs_step w data hp hy py miss) band)

/-- The new prime is chosen after the radius, both precisions and the
    support of the other directions. No lower bound on n/p is needed. -/
theorem bzb_above (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o)
    (prior : BZbFixed Q e o G g)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ N b, rc_count Q e o N ∧ rc_count Q e o b ∧
      ∀ p, CountPrime Q e o p → Smaller Q e o N p →
        ∀ a y z, CountLength Q e o a g → am_mul Q e o p a y → am_mul Q e o t y z →
          BZbBand Q e o m b e b (BFsKeep Q o (BFsInside Q e o z) G) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hi,data⟩ := bo_layer w src path
  obtain ⟨j,ej⟩ := plus e i
  obtain ⟨l,jl⟩ := plus j e
  have hj := count_add w (count_one w) hi ej
  have hl := rc_succ hj jl
  have nl := roc_live w hj jl
  obtain ⟨k,hk,lm⟩ := cd_mul w hl hm
  obtain ⟨r,hr,bound⟩ := prior t k ht nt hk (aq_live w lm nl nm)
  obtain ⟨q,ri⟩ := plus r i
  obtain ⟨s,se⟩ := plus q e
  have hs := rc_succ (count_add w hr hi ri) se
  have rs := within_trans w ⟨i,hi,ri⟩ ⟨e,count_one w,se⟩
  obtain ⟨T,hT,rate⟩ := bza_save w hA hB mask hs
  obtain ⟨D',Ts⟩ := plus T s
  obtain ⟨N,Dh⟩ := plus D' h
  have hD := count_add w hT hs Ts
  refine ⟨N,s,count_add w hD hh Dh,hs,?_⟩
  rintro p hp ⟨δ,hδ,nδ,Np⟩ a y z len py ty
  have Np' : Within Q e o N p := ⟨δ,hδ,Np⟩
  have Dp := within_trans w ⟨h,hh,Dh⟩ Np'
  have sp := within_trans w ⟨T,hT,an_swap w Ts⟩ Dp
  have keep : ¬ CountDvd Q e o p h := by
    intro hit
    have pN := within_trans w (divisor_within w hp.1 nh hit) ⟨D',hD,an_swap w Dh⟩
    exact read_no_back w ⟨δ,hδ,nδ,Np⟩ pN
  obtain ⟨v,pv⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨c,d,x,hc,box,ce,sd,save⟩ := rate p v hp keep (within_trans w ⟨s,hs,Ts⟩ Dp) pv
  have ha := (tally_input w len).1
  obtain ⟨u,hu,ta⟩ := cd_mul w ht ha
  have uz := am_compose w ta (aq_comm w py (cd_axis w ha)) ty
  have zp := aq_comm w uz (cd_axis w hp.1)
  have result := bzb_large w hA hB mask path hp keep hu zp pv hc box ce hs sp sd save
    hk hr ri ej se jl (bound a u len ta)
  have out := bfs_keep w data (bfs_inside w (count_mul w hp.1 hu zp))
  exact bzb_relax w (bo_inside w) rs (bzb_scale w out hl nl hm hs lm result)

#print axioms bzb_large
#print axioms bzb_above
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
