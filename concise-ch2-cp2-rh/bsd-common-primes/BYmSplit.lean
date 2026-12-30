import BYlValue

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

/-- Sum the magnitudes on the prime rows strictly past r through s.
    Every cofactor is still read at the original endpoint n. -/
def BYmMass (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n r s v : X) : Prop :=
  BOScan Q e o (BSmSize Q e o (BLAt Q e o G
    (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o s v

/-- Cutting the scan at s transfers each later term unchanged to the
    second scan. All rows through s in the latter have zero weight. -/
theorem bym_split (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (hr : rc_count Q e o r) (hs : rc_count Q e o s)
    (rs : Within Q e o r s) (sn : Within Q e o s n) (all : BYmMass Q e o G n r n v) :
    ∃ x y, BYmMass Q e o G n r s x ∧ BYmMass Q e o G n s n y ∧ IntrinsicSum Q x y v := by
  have test : BFsTest Q e o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) := by
    constructor
    · intro p hp np
      rcases (bpg_prime w).1 p hp np with prime|no
      · rcases bsp_compare w hp (.inl hr) with pr|rp
        · exact .inr (fun hit => hit.2 pr)
        exact .inl ⟨prime,read_no_back w rp⟩
      exact .inr (fun hit => no hit.1)
    intro p q _ _ pq
    constructor
    · rintro ⟨pp,late⟩
      refine ⟨bpg_move w pp pq,?_⟩
      rintro ⟨d,hd,qd⟩
      exact late ⟨d,hd,(ag_rows w pq am_refl am_refl).mpr qd⟩
    rintro ⟨qq,late⟩
    refine ⟨bpg_move w qq (am_rev pq),?_⟩
    rintro ⟨d,hd,pd⟩
    exact late ⟨d,hd,(ag_rows w pq am_refl am_refl).mp pd⟩
  have terms := bl_at_data w data (bfs_keep w (ba_ones w) test) hn
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,hd,sd⟩ := sn
  refine rc_induct hd (fun j => ∀ b u, IntrinsicSum Q s j b → BYmMass Q e o G n r b u →
    ∃ x y, BYmMass Q e o G n r s x ∧ BYmMass Q e o G n s b y ∧ IntrinsicSum Q x y u)
    ?_ ?_ n v sd all
  · intro j jo b u sj read
    have sb := (rc_add_zero w jo).mp sj
    refine ⟨u,o,?_,?_,(rc_add_zero w am_refl).mpr am_refl⟩
    · rcases bo_cases read with ⟨bo,uo⟩|⟨a,z,ha,old,ab,step⟩
      · exact bo_start (am_trans sb bo) uo
      have hb := rc_succ ha ab
      have nb := roc_live w ha ab
      obtain ⟨_,t,⟨ht,x,bx,sign⟩,zt⟩ := step.resolve_right (fun no => no.1 (cd_zero w hb am_refl))
      obtain ⟨y,sy⟩ := terms.1 s hs (fun so => nb (am_trans (am_rev sb) so))
      have xy := terms.2.2 b s x y hb nb (am_rev sb) bx sy
      refine bo_next ha old ((ag_rows w am_refl am_refl (am_rev sb)).mp ab)
        (.inl ⟨cd_zero w hs am_refl,t,⟨ht,y,sy,?_⟩,zt⟩)
      rcases sign with xt|tx
      · exact .inl (am_trans (am_rev xy) xt)
      exact .inr ((ag_rows w am_refl xy am_refl).mp tx)
    refine rc_induct (count_move w hs sb) (fun i => Within Q e o i s → BYmMass Q e o G n s i o)
      (fun _ io _ => bo_start io am_refl) ?_ ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev sb)⟩
    intro a i ha ih ai le
    have hi := rc_succ ha ai
    obtain ⟨t,it⟩ := (bk_at_data w data hn).1 i hi (roc_live w ha ai)
    exact bo_next ha (ih (within_trans w ⟨e,count_one w,ai⟩ le)) ai
      (.inl ⟨cd_zero w hi am_refl,o,
        ⟨rc_null am_refl,o,⟨o,t,.inr ⟨fun hit => hit.2 le,am_refl⟩,it,am_zero_left⟩,.inl am_refl⟩,
        (rc_add_zero w am_refl).mpr am_refl⟩)
  intro i j hi ih ij b u sj read
  obtain ⟨k,si⟩ := plus s i
  have kb := defect_assoc w si ij sj
  have nb := roc_live w (count_add w hs hi si) kb
  rcases bo_cases read with ⟨bo,_⟩|⟨a,z,ha,old,ab,step⟩
  · exact (nb bo).elim
  have sa := (ag_rows w am_refl am_refl (rc_injective w kb ab am_refl)).mp si
  obtain ⟨x,y,left,right,xy⟩ := ih a z sa old
  obtain ⟨hit,t,⟨ht,q,⟨c,l,keep,obs,cl⟩,sign⟩,zt⟩ :=
    step.resolve_right (fun no => no.1 (cd_zero w (rc_succ ha ab) am_refl))
  have late : ¬ Within Q e o b s := read_no_back w ⟨j,rc_succ hi ij,roc_live w hi ij,sj⟩
  obtain ⟨m,yt⟩ := plus y t
  refine ⟨x,m,left,bo_next ha right ab (.inl ⟨hit,t,
    ⟨ht,q,⟨c,l,bqr_keep ?_ keep,obs,cl⟩,sign⟩,yt⟩),az_rotate w xy yt zt⟩
  exact ⟨fun h => ⟨h.1,late⟩,fun h => ⟨h.1,fun br => late (within_trans w br rs)⟩⟩

#print axioms BYmMass
#print axioms bym_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
