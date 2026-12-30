import BYaReturn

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

/-- Divide only the excess over d b. This keeps the quotient above
    the requested threshold even when the excess is zero. -/
theorem byb_round (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (db : am_mul Q e o d b a) (_hn : rc_count Q e o n)
    (an : Within Q e o a n) (nv : IntrinsicSum Q n e v) :
    ∃ j r i y, rc_count Q e o j ∧ Within Q e o b j ∧ am_mul Q e o d j r ∧
      rc_count Q e o i ∧ IntrinsicSum Q i e r ∧ Within Q e o r n ∧
      IntrinsicSum Q r r y ∧ Within Q e o v y := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,hg,ag⟩ := an
  obtain ⟨k,z,hk,hz,⟨s,hs,ns,zs⟩,m,dk,mz⟩ := residue_exists w hg hd nd
  obtain ⟨j,bk⟩ := plus b k
  have hj := count_add w hb hk bk
  have bj : Within Q e o b j := ⟨k,hk,bk⟩
  have nj : ¬ SameRow Q j o := fun jo => nb (ro_proper w (roc_nonnegative w hb)
    (roc_nonnegative w hk) ((ag_rows w am_refl am_refl jo).mp bk)).1
  obtain ⟨r,hr,dj⟩ := cd_mul w hd hj
  obtain ⟨i,hi,ir⟩ := (rc_cases hr).resolve_left (aq_live w dj nd nj)
  have rz := defect_assoc w (ag_distrib w bk db dk dj) mz ag
  have dr := be_mono w hd (within_trans w (be_pos w hb nb) bj)
    (am_one_right w (cd_axis w hd)) dj
  obtain ⟨y,rr⟩ := plus r r
  obtain ⟨p,ze⟩ := plus z e
  have pd := bds_harmonic_add w (bo_inside w) (be_pos w hs ns) ze zs
  exact ⟨j,r,i,y,hj,bj,dj,hi,ir,⟨z,hz,rz⟩,rr,bds_harmonic_add w
    (bo_inside w) (within_trans w pd dr) (az_rotate w rz ze nv) rr⟩

/-- The first sum of magnitudes is nonnegative, so taking a later
    endpoint cannot decrease its running total. -/
theorem byb_mono (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hi : rc_count Q e o i) (hn : rc_count Q e o n) (le : Within Q e o i n)
    (left : BOTotal Q e o (BSmSize Q e o F) i x)
    (right : BOTotal Q e o (BSmSize Q e o F) n y) : Within Q e o x y :=
  (bsz_flat_mono w (bo_sum_data w (bmag_size_data w data))
    (fun _ _ _ _ scan => (biv_seen w scan (fun _ _ _ _ _ hit => hit.1)).1)
    hi hn le left right).2

#print axioms byb_round
#print axioms byb_mono
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
