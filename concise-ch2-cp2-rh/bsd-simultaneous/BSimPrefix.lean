import BAmReturn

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

/-- Only the entries up through the endpoint must scale. -/
theorem bsim_prefix (w : rw_marked Q e o f M D P)
    (out : BOData Q e o G) (ra : Aligned Q e a)
    (scale : ∀ x b c, rc_count Q e o x → ¬ SameRow Q x o →
      Within Q e o x n → F x b → G x c → am_mul Q e o a b c)
    (l : BOScan Q e o F o n u) (r : BOScan Q e o G o n v) :
    am_mul Q e o a u v := by
  refine l (fun x b => Within Q e o x n → ∀ c, BOScan Q e o G o x c → am_mul Q e o a b c) ?_ ?_ (bo_inside w) v r
  · intro x b xo bo _ c read
    exact am_move w (am_zero_right w ra) am_refl (am_rev bo) (am_rev (bk_empty w xo read))
  intro i x j t hi ih ix step xn s read
  have hx := rc_succ hi ix
  have nx := roc_live w hi ix
  obtain ⟨_,b,xb,jb⟩ := step.resolve_right (fun no => no.1 (cd_zero w hx am_refl))
  obtain ⟨c,xc⟩ := out.1 x hx nx
  obtain ⟨k,prev⟩ := bo_exists w out (rc_null am_refl) hi
  obtain ⟨z,az,_⟩ := am_total w ra t
  have kc := ag_distrib w jb (ih (within_trans w ⟨e,count_one w,ix⟩ xn) k prev) (scale x b c hx nx xn xb xc) az
  exact am_move w az am_refl am_refl
    ((an_group w).single kc (bk_next w out hi ix prev xc read))

/-- On a prefix ending before p, the signed total over the entries
    at p, 2p, ... is exactly the prime coefficient times the ordinary
    total. No estimate of either total enters. -/
theorem bsim_scale (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (fac : BBFactors Q e o H)
    (hp : CountPrime Q e o p) (pv : H p v) (np : Smaller Q e o n p)
    (l : BOTotal Q e o H n x)
    (r : BOTotal Q e o (fun a z => ∃ t, am_mul Q e o p a t ∧ H t z) n y) :
    am_mul Q e o v x y := by
  have out := bb_pass_data w data hp.1 hp.2.1
  have av := am_star_axis w (whole_real w (data.2.1 p v hp.1 hp.2.1 pv))
  refine bsim_prefix (F := BOScan Q e o H o) w (bo_sum_data w out) av ?_ l r
  intro i a b _ _ hi L R
  refine bsim_prefix w out av ?_ L R
  rintro q c d hq nq qi qc ⟨t,pq,td⟩
  have miss : ¬ CountDvd Q e o p q := fun hit =>
    read_no_back w np (within_trans w (divisor_within w hp.1 nq hit) (within_trans w qi hi))
  exact fac p e p q t v c d hp (rpow_one w (cd_axis w hp.1)) hq miss pq pv qc td

#print axioms bsim_prefix
#print axioms bsim_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
