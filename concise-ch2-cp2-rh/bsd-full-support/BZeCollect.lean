import BZeCollectPrime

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

/-- The local comparisons are already available outside g. Only the
    cost of restoring the columns requires a second exclusion, chosen
    after the power j and the degree d. Each prime is charged once. -/
theorem bze_collect (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (ee : IntrinsicSum Q e e v) (ve : IntrinsicSum Q v e u)
    (localGood : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p g →
      ¬ CountDvd Q e o p h ∧ ∀ a, BUCoeff Q e o A B h p a → BZcPrime Q e o j s u p a)
    (d : X) (hd : rc_count Q e o d) :
    ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
      (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r → ¬ CountDvd Q e o p g) ∧
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o → BSpAvoid Q e o r t →
        BZcCost Q e o j s d t G := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have hu := rc_succ (rc_succ (count_one w) ee) ve
  obtain ⟨R',uj,_⟩ := bmo_pow w hu (rc_succ hs sj)
  obtain ⟨l,hl,restore⟩ := bzc_walk w hA hB mask path hs sj ee ve uj
  obtain ⟨L',lL,hL⟩ := bmo_pow w hl hd
  obtain ⟨m,hm,nm,covers⟩ := count_common_multiple w hL
  obtain ⟨r,hr,nr,ok⟩ := bv_join w (bv_keep hg ng) (bv_keep hm nm)
  refine ⟨r,hr,nr,fun _ hp miss => (ok _ hp miss).1,?_⟩
  intro t ht nt
  refine count_prime_induction w ht nt
    (fun y => BSpAvoid Q e o r y → BZcCost Q e o j s d y G) ?_ ?_
  · intro a ae _
    exact ⟨e,e,count_one w,brv_unit w hd,
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ae)⟩,
      bzc_unit w data unit ae hs (rc_succ hs sj)⟩
  intro p a b hp ha _ ih pa clean
  have hb := count_mul w hp.1 ha pa
  have pb : CountDvd Q e o p b := ⟨a,ha,pa⟩
  have miss := clean p hp pb
  obtain ⟨c,z,hc,cz,za,band⟩ := ih ((bsp_avoid_mul w hp ha pa miss).mp clean)
  have out := bfs_keep w data (bfs_inside w ha)
  rcases cd_decide w hp.1 ha with hit|fresh
  · have ab := be_mono w ha (be_pos w hp.1 hp.2.1) (am_one_right w (cd_axis w ha))
      (aq_comm w pa (cd_axis w ha))
    exact ⟨c,z,hc,cz,within_trans w za ab,bzc_move w out (bfs_dup w data hp ha pa hit) band⟩
  obtain ⟨skip,large⟩ := ok p hp miss
  obtain ⟨keep,safe⟩ := localGood p hp skip
  obtain ⟨δ,hδ,_,lδ⟩ := (bds_bound w (.inl hp.1) hL).resolve_right
    (fun low => large (covers p hp.1 hp.2.1 low))
  obtain ⟨x,px⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨y,hy,lc⟩ := cd_mul w hl hc
  obtain ⟨q,_,Lz⟩ := cd_mul w hL (bmo_count w hc cz)
  exact ⟨y,q,hy,(rpow_product w lc lL cz).mpr Lz,bmo_mul w hL ha ⟨δ,hδ,lδ⟩ za Lz pa,
    restore p x _ hp keep px (safe x px) (bfs_inside w hb) (bfs_stable w hp hb pb)
      c y hc lc (bzc_move w out (bfs_step w data hp ha pa fresh) band)⟩

#print axioms bze_collect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
