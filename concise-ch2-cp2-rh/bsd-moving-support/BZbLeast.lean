import BZbMove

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Fix the original threshold and support h. The first positive t
    whose extension h*t fails is measured in the recovered count order. -/
def BZbLeast (Q : X → X → Prop) (e o m n h t : X) (G : X → X → Prop) : Prop :=
  rc_count Q e o t ∧ ¬ SameRow Q t o ∧
    (∃ u x, am_mul Q e o h t u ∧
      BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) G) n x ∧ ¬ BEBox Q e o m e n x) ∧
    ∀ s v y, rc_count Q e o s → ¬ SameRow Q s o → Smaller Q e o s t →
      am_mul Q e o h s v → BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n y →
        BEBox Q e o m e n y

theorem bzb_same_scan (w : rw_marked Q e o f M D P) (st : SameRow Q s t)
    (read : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o s) G) n x) :
    BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n x := by
  refine bqr_scan w ?_ read
  intro d y _ _ _ dy
  refine bqr_scan w ?_ dy
  intro a b _ _ _ ab
  exact bqr_keep ⟨fun yes p hp pa => cd_move w (yes p hp pa) am_refl st,
    fun yes p hp pa => cd_move w (yes p hp pa) am_refl (am_rev st)⟩ ab

/-- At each step decide the square bound on the actual signed total.
    A passing value covers every representative of this support. -/
theorem bzb_search (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (hh : rc_count Q e o h)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hN : rc_count Q e o N) :
    (∃ t, BZbLeast Q e o m n h t G) ∨
    ∀ s v y, rc_count Q e o s → ¬ SameRow Q s o → Within Q e o s N →
      am_mul Q e o h s v → BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n y →
        BEBox Q e o m e n y := by
  obtain ⟨d,hd,sq⟩ := cd_mul w hn hn
  refine rc_induct hN (fun a => (∃ t, BZbLeast Q e o m n h t G) ∨
    ∀ s v y, rc_count Q e o s → ¬ SameRow Q s o → Within Q e o s a →
      am_mul Q e o h s v → BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n y →
        BEBox Q e o m e n y) ?_ ?_
  · intro a ao
    right
    rintro s v y hs ns ⟨z,hz,sz⟩
    exact (ns (ro_proper w (roc_nonnegative w hs) (roc_nonnegative w hz)
      ((ag_rows w am_refl am_refl ao).mp sz)).1).elim
  rintro i j hi (hit|prev) ij
  · exact .inl hit
  have hj := rc_succ hi ij
  obtain ⟨u,hu,ju⟩ := cd_mul w hh hj
  have totals := bo_sum_data w (bo_sum_data w (bfs_keep w data (bfs_inside w hu)))
  obtain ⟨x,read⟩ := totals.1 n hn nn
  obtain ⟨l,mx,_⟩ := am_total w (cd_axis w hm) x
  rcases bhw_box w (whole_mul w (.inl hm) (totals.2.1 n x hn nn read) mx) hd with box|miss
  · right
    intro s v y hs ns sj sv obs
    rcases hs_row_cases w s j with eq|ne
    · have vu := am_congr w sv ju am_refl eq
      have xy := totals.2.2 n n x y hn nn am_refl read (bzb_same_scan w vu obs)
      exact ⟨l,d,d,am_move w mx am_refl xy am_refl,sq,am_one_left,box⟩
    exact prev s v y hs ns (bqh_back w ij sj ne) sv obs
  exact .inl ⟨j,hj,roc_live w hi ij,⟨u,x,ju,read,fun good => miss (be_read w good mx sq am_one_left)⟩,
    fun s v y hs ns sj => prev s v y hs ns (bob_lower w ij sj)⟩

/-- A common multiple through n covers the whole scan even after
    multiplying by the fixed support. The search must therefore stop. -/
theorem bzb_least (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (hh : rc_count Q e o h)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (read : BOTotal Q e o G n x) (miss : ¬ BEBox Q e o m e n x) :
    ∃ t, BZbLeast Q e o m n h t G := by
  obtain ⟨a,ha,na,cover⟩ := count_common_multiple w hn
  rcases bzb_search w data hm hh hn nn ha with first|all
  · exact first
  obtain ⟨u,hu,au⟩ := cd_mul w hh ha
  have full : BACovers Q e o n u := fun d hd nd dn =>
    cd_trans w (cover d hd nd dn) ⟨h,hh,aq_comm w au (cd_axis w ha)⟩
  have keep := bfs_keep w data (bfs_inside w hu)
  obtain ⟨y,part⟩ := (bo_sum_data w (bo_sum_data w keep)).1 n hn nn
  obtain ⟨l,d,r,my,sq,ed,box⟩ := all a u y ha na (bo_inside w) au part
  exact (miss ⟨l,d,r,am_move w my am_refl (bfs_prefix w data full part read) am_refl,sq,ed,box⟩).elim

#print axioms BZbLeast
#print axioms bzb_same_scan
#print axioms bzb_search
#print axioms bzb_least
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
