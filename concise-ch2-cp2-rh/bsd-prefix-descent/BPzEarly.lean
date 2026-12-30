import BPzPrefix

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
variable {E₀ : X → Prop}

/-- Read the size only after each reciprocal prefix has been added.
    The clearing row can be any common multiple through the endpoint. -/
def BPzSmall (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧
    ∀ n l u x y, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l →
      BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o n u →
      am_mul Q e o k u x → am_mul Q e o l n y → Within Q e o x y

theorem bpz_before (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BPzSmall Q e o G) : BOThin Q e o G := by
  apply bcn_backward w data
  intro k hk nk
  obtain ⟨b,hb,late⟩ := small k hk nk
  refine ⟨b,hb,?_⟩
  intro n l a x y hn nn bn hl nl cover read ka ln
  obtain ⟨u,scan,box⟩ := bpz_prefix w data hl hn cover read
  obtain ⟨v,ku,_⟩ := am_total w (cd_axis w hk) u
  exact be_extent w (late n l u v y hn nn bn hl nl cover scan ku ln)
    (bq_box_mul w (be_self w hk) box ka ku)

/-- The finite initial part is bounded uniformly for all clearing rows,
    including when the reciprocal denominators change with the endpoint. -/
theorem bpz_early (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hk : rc_count Q e o k) (hb : rc_count Q e o b) :
    ∃ c, rc_count Q e o c ∧ ∀ n l u x y, Within Q e o n b → rc_count Q e o l →
      BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o n u →
      am_mul Q e o k u x → am_mul Q e o l c y → Within Q e o x y := by
  obtain ⟨a,ha,early⟩ := bsp_prefix_bound w data hk hb
  obtain ⟨c,hc,ba⟩ := cd_mul w hb ha
  refine ⟨c,hc,?_⟩
  intro n l u x y nb hl scan ku lc
  obtain ⟨r,hr,al⟩ := cd_mul w ha hl
  have br := bhc_assoc w ba al (aq_comm w lc (cd_axis w hc))
  have bound : ∃ z, am_mul Q e o n r z ∧ Within Q e o x z := by
    refine scan (fun i s => Within Q e o i b → ∀ v, am_mul Q e o k s v →
      ∃ z, am_mul Q e o i r z ∧ Within Q e o v z) ?_ ?_ nb x ku
    · intro i s io so _ v ks
      exact ⟨v,am_move w am_zero_left (am_rev io) am_refl
        (am_congr w (am_zero_right w (cd_axis w hk)) ks am_refl (am_rev so)),bo_inside w⟩
    intro i j s t hi ih ij step jb v kt
    obtain ⟨_,d,size,sd⟩ := step.resolve_right (fun no => no.1 (cd_zero w (rc_succ hi ij) am_refl))
    obtain ⟨p,ks,_⟩ := am_total w (cd_axis w hk) s
    obtain ⟨q,kd,_⟩ := am_total w (cd_axis w hk) d
    obtain ⟨m,ir,pm⟩ := ih (within_trans w ⟨e,count_one w,ij⟩ jb) p ks
    obtain ⟨z,_,jr⟩ := cd_mul w (rc_succ hi ij) hr
    have qr := bk_upper w (bsm_charge w hk size kd
      (fun h g read kh => early j l h g (rc_succ hi ij) jb hl read kh r al))
    exact ⟨z,jr,bds_harmonic_add w pm qr (ag_distrib w sd ks kd kt)
      (ad_right w (an_group w) ij ir am_one_left jr)⟩
  obtain ⟨z,nr,xz⟩ := bound
  exact within_trans w xz (be_mono w hr nb (aq_comm w nr (cd_axis w hr))
    (aq_comm w br (cd_axis w hr)))

#print axioms BPzSmall
#print axioms bpz_before
#print axioms bpz_early
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
