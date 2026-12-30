import BYaUpperHead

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

/-- A translated survivor lies in the discarded part of the same scan.
    Translation is injective and moving left only increases the cleared
    reciprocal weight. The first d positions cost at most d clearings. -/
theorem bya_upper (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hl : rc_count Q e o l) (hd : rc_count Q e o d)
    (data : BOData Q e o F)
    (pos : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → F i y → rc_count Q e o y)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i y → am_mul Q e o i y l)
    (base : BOScan Q e o (BSpRough Q e o t F) o n x)
    (cut : BOScan Q e o (BSpRough Q e o s (BSpRough Q e o t F)) o n y)
    (shift : ∀ i j, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      rc_count Q e o j → ¬ SameRow Q j o → IntrinsicSum Q j d i →
      BSpAvoid Q e o t i → BSpAvoid Q e o s i → BSpAvoid Q e o t j ∧ ¬ BSpAvoid Q e o s j)
    (yy : IntrinsicSum Q y y a) (dl : am_mul Q e o d l b) (xb : IntrinsicSum Q x b c) :
    Within Q e o a c := by
  have hn := base (fun i _ => rc_count Q e o i) (fun _ _ io _ => rc_null io)
    (fun _ _ _ _ hi _ step _ => rc_succ hi step)
  have src := bsp_rough_data w data ht nt
  have dst := bsp_rough_data w src hs ns
  have test : BFsTest Q e o (BSpAvoid Q e o s) :=
    ⟨fun _ hi _ => bsp_avoid_cases w hs ns hi,fun _ _ _ _ ij => bsp_avoid_move w ij⟩
  have out := bfs_keep w src (bfs_neg test)
  have nonneg : ∀ i v, rc_count Q e o i → ¬ SameRow Q i o →
      BFsKeep Q o (fun j => ¬ BSpAvoid Q e o s j) (BSpRough Q e o t F) i v →
      rc_count Q e o v := by
    rintro i v hi ni (⟨_,⟨_,vo⟩|⟨_,iv⟩⟩|⟨_,vo⟩)
    · exact rc_null vo
    · exact pos i v hi ni iv
    exact rc_null vo
  obtain ⟨z,rest⟩ := bo_exists w out (rc_null am_refl) hn
  have yz : IntrinsicSum Q y z x := by
    refine bk_sum w out src ?_ cut rest base
    intro i u v r hi ni iu
    exact bfs_add w src test i u v r hi ni (iu.elim Or.inr Or.inl)
  obtain ⟨G,u,head,start,ub,early⟩ := bya_upper_head w hn hd hl dl
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,uz⟩ := plus u z
  have yr : Within Q e o y r := by
    refine bws_pack w (R := fun i j => IntrinsicSum Q j d i) head dst out nonneg
      (count_one w) start cut rest ?_ ?_ am_one_left am_one_left uz
    · intro i a v hi ni bound ia iv
      obtain ⟨ha,small⟩ := early i a ia
      have blank : SameRow Q v o → Within Q e o v a :=
        fun vo => ⟨a,ha,an_swap w ((rc_add_zero w vo).mpr am_refl)⟩
      rcases iv with ⟨_,vo⟩|⟨si,⟨_,vo⟩|⟨ti,iv⟩⟩
      · exact .inl (blank vo)
      · exact .inl (blank vo)
      have hv := pos i v hi ni iv
      have vi := aq_comm w (rule i v hi ni bound iv) (cd_axis w hv)
      rcases bds_bound w (.inl hi) hd with ⟨j,hj,nj,dj⟩|id'
      · have jd := an_swap w dj
        have ji : Within Q e o j i := ⟨d,hd,jd⟩
        have jn := within_trans w ji bound
        obtain ⟨tj,miss⟩ := shift i j hi ni bound hj nj jd ti si
        refine .inr ⟨j,hj,nj,jn,jd,?_⟩
        intro k p q r jk ep eq pk
        have raw := ((jk.resolve_right (fun no => no.1 miss)).2.resolve_left
          (fun no => no.1 tj)).2
        have hk := pos j k hj nj raw
        obtain ⟨g,_,jv⟩ := cd_mul w hj hv
        have vk := be_order w hj nj hv hk jv (rule j k hj nj jn raw)
          (be_mono w hv ji (aq_comm w jv (cd_axis w hv)) vi)
        exact within_trans w (be_mono w (count_one w) vk eq am_one_left)
          ⟨p,count_mul w (count_one w) ha ep,an_swap w pk⟩
      exact .inl (be_mono w hv (be_pos w hi ni) (am_one_right w (cd_axis w hv))
        (am_move w vi am_refl am_refl (am_rev (small id'))))
    intro i j p q pd qd pq
    exact (an_group w).single ((ag_rows w pq am_refl am_refl).mp pd) qd
  obtain ⟨k,zb⟩ := plus z b
  have yk := within_trans w yr (bds_harmonic_add w ub (bo_inside w) uz (an_swap w zb))
  exact bds_harmonic_add w yk (bo_inside w) yy (bp_swap w (an_swap w yz) xb zb)

#print axioms bya_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
