import BXzReturn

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

/-- Charge at most one clearing per position in the untranslated prefix.
    The endpoint can be on either side of the shift. -/
theorem bya_upper_head (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hd : rc_count Q e o d) (hl : rc_count Q e o l)
    (dl : am_mul Q e o d l b) :
    ∃ G u, BOData Q e o G ∧ BOScan Q e o G o n u ∧ Within Q e o u b ∧
      ∀ i v, G i v → rc_count Q e o v ∧ (Within Q e o i d → SameRow Q v l) := by
  have fixed : BOData Q e o (fun _ v => SameRow Q v l) :=
    ⟨fun _ _ _ => ⟨l,am_refl⟩,fun _ _ _ _ vl => .inl (count_move w hl (am_rev vl)),
      fun _ _ _ _ _ _ _ vl ul => am_trans vl (am_rev ul)⟩
  have data := bfs_keep w fixed (blong_test w hd)
  have start := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ready : ∃ q u, rc_count Q e o q ∧ Within Q e o q n ∧ Within Q e o q d ∧
      am_mul Q e o q l u ∧ BOScan Q e o
        (BFsKeep Q o (fun i => Within Q e o i d) (fun _ v => SameRow Q v l)) o n u := by
    refine rc_induct hn (fun j => ∃ q u, rc_count Q e o q ∧ Within Q e o q j ∧
      Within Q e o q d ∧ am_mul Q e o q l u ∧ BOScan Q e o
        (BFsKeep Q o (fun i => Within Q e o i d) (fun _ v => SameRow Q v l)) o j u) ?_ ?_
    · intro j jo
      exact ⟨o,o,rc_null am_refl,⟨j,rc_null jo,(start j).1⟩,⟨d,hd,(start d).1⟩,
        am_zero_left,bo_start jo am_refl⟩
    rintro i j hi ⟨q,u,hq,qi,qd,ql,scan⟩ ij
    have hj := rc_succ hi ij
    have hit := cd_zero w hj (show SameRow Q o o from am_refl)
    rcases (blong_test w hd).1 j hj (roc_live w hi ij) with jd|outside
    · obtain ⟨r,qr⟩ := (an_group w).reversible.toProbeSum.total q e
      have hr := rc_succ hq qr
      have rj := bds_harmonic_add w qi (bo_inside w) qr ij
      obtain ⟨v,_,rl⟩ := cd_mul w hr hl
      exact ⟨r,v,hr,rj,within_trans w rj jd,rl,bo_next hi scan ij
        (.inl ⟨hit,l,.inl ⟨jd,am_refl⟩,ad_right w (an_group w) qr ql am_one_left rl⟩)⟩
    exact ⟨q,u,hq,within_trans w qi ⟨e,count_one w,ij⟩,qd,ql,bo_next hi scan ij
      (.inl ⟨hit,o,.inr ⟨outside,am_refl⟩,(start u).2⟩)⟩
  obtain ⟨q,u,hq,_,qd,ql,scan⟩ := ready
  refine ⟨_,u,data,scan,be_mono w hl qd (aq_comm w ql (cd_axis w hl))
    (aq_comm w dl (cd_axis w hl)),?_⟩
  rintro i v (⟨_,vl⟩|⟨miss,vo⟩)
  · exact ⟨count_move w hl (am_rev vl),fun _ => vl⟩
  exact ⟨rc_null vo,fun inside => (miss inside).elim⟩

#print axioms bya_upper_head
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
