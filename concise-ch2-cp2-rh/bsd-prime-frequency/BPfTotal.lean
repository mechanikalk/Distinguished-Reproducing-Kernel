import BPfPrefix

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

/-- Keep the signs inside every prefix. The same budget controls the
    sum of those prefix magnitudes through each earlier index j. -/
theorem bpf_budget (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hs : rc_count Q e o s) (hn : rc_count Q e o n)
    (read : BOScan Q e o (BSmSize Q e o G) o n y)
    (sy : am_mul Q e o s y u) (uv : Within Q e o u v)
    (hj : rc_count Q e o j) (jn : Within Q e o j n)
    (obs : BOScan Q e o (BSmSize Q e o (BOScan Q e o G o)) o j a)
    (sa : am_mul Q e o s a b) (jv : am_mul Q e o j v z) :
    Within Q e o b z := by
  have mag := bmag_size_data w data
  have pos : ∀ i x, rc_count Q e o i → ¬ SameRow Q i o →
      BSmSize Q e o G i x → rc_count Q e o x := fun _ _ _ _ hit => hit.1
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨x,first⟩ := bo_exists w mag ho hj
  obtain ⟨c,last⟩ := bo_exists w (bo_sum_data w mag) ho hj
  have ac := bsz_scan_le w (bmag_size_data w (bo_sum_data w data)) (bo_sum_data w mag)
    (fun _ _ _ hi _ => bpf_first w data hi) obs last
  obtain ⟨hx,xy⟩ := bsz_flat_mono w mag pos hj hn jn first read
  have hy := bsz_div_scan w pos read
  obtain ⟨l,_,jx⟩ := cd_mul w hj hx
  obtain ⟨m,hm,jy⟩ := cd_mul w hj hy
  obtain ⟨p,_,sm⟩ := cd_mul w hs hm
  have am' := within_trans w ac (within_trans w (bcl_ceiling w mag pos hj first last jx)
    (be_mono w hj xy jx jy))
  exact within_trans w (be_mono w hs am' sa sm)
    (be_mono w hj uv (packet_commute w sy jy sm) jv)

/-- All the measured quantities use the original row at one depth.
    S(n) multiplies each earlier total, even if S(j) vanishes. -/
def BPfRate (Q : X → X → Prop) (e o h : X) (G : X → X → Prop) (k : X) : Prop :=
  ∀ n s b l v, rc_count Q e o n →
    BOScan Q e o (BODiv Q e o (BPgUnit Q e o h)) o n s →
    am_mul Q e o n n b → am_mul Q e o n b l → am_mul Q e o k l v →
    (∀ y u, BOScan Q e o (BSmSize Q e o G) o n y → am_mul Q e o s y u → Within Q e o u v) ∧
    ∀ j z, rc_count Q e o j → Within Q e o j n → am_mul Q e o j v z →
      (∀ a r, BOScan Q e o (BSmSize Q e o (BOScan Q e o G o)) o j a →
        am_mul Q e o s a r → Within Q e o r z) ∧
      ∀ a r, BOTotal Q e o G j a → am_mul Q e o s a r → Box Q e o r z

theorem bpf_convert (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (budget : ∀ n s y b l u v, rc_count Q e o n →
      BOScan Q e o (BODiv Q e o (BPgUnit Q e o h)) o n s →
      BOScan Q e o (BSmSize Q e o G) o n y →
      am_mul Q e o n n b → am_mul Q e o n b l →
      am_mul Q e o s y u → am_mul Q e o k l v → Within Q e o u v) : BPfRate Q e o h G k := by
  intro n s b l v hn full nn nb kl
  have hs := bsz_div_scan w (fun _ _ _ _ => bsz_div_scan w (bpg_pos w)) full
  obtain ⟨y,read⟩ := bo_exists w (bmag_size_data w data) (rc_null am_refl) hn
  obtain ⟨u,sy,_⟩ := am_total w (cd_axis w hs) y
  have uv := budget n s y b l u v hn full read nn nb sy kl
  refine ⟨fun _ _ obs prod => budget n s _ b l _ v hn full obs nn nb prod kl,?_⟩
  intro j z hj jn jv
  refine ⟨fun _ _ obs prod => bpf_budget w data hs hn read sy uv hj jn obs prod jv,?_⟩
  intro a r total sa
  obtain ⟨c,obs,box⟩ := bsm_size w (bo_sum_data w data) total
  obtain ⟨d,sc,_⟩ := am_total w (cd_axis w hs) c
  exact be_extent w (bpf_budget w data hs hn read sy uv hj jn obs sc jv)
    (bq_box_mul w (be_self w hs) box sa sc)

#print axioms bpf_budget
#print axioms BPfRate
#print axioms bpf_convert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
