import BMdPeaks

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

/-- Double the actual endpoint of a first-scan witness. The last
    n summands of the second scan each include the same prefix. -/
theorem bmd_double (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hk : rc_count Q e o k)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (qk : am_mul Q e o q k g) (hn : rc_count Q e o n)
    (first : BOScan Q e o (BSmSize Q e o G) o n u)
    (ku : am_mul Q e o k u v) (nv' : Within Q e o n v)
    (nN : IntrinsicSum Q n n N)
    (right : BOTotal Q e o (BSmSize Q e o G) N y) :
    ∃ z h, am_mul Q e o N N z ∧ am_mul Q e o g y h ∧ Within Q e o z h := by
  have src := bmag_size_data w data
  have pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o →
      BSmSize Q e o G i a → rc_count Q e o a := fun _ _ _ _ hit => hit.1
  have hp := rc_succ (count_one w) two
  have hq := count_mul w hp hp four
  have hg := count_mul w hq hk qk
  have hN := count_add w hn hn nN
  have sums := bo_sum_data w src
  obtain ⟨t,final⟩ := bo_exists w src (rc_null am_refl) hN
  obtain ⟨x,left⟩ := bo_exists w sums (rc_null am_refl) hn
  have hu := (bsz_flat_mono w src pos hn hn (bo_inside w) first first).1
  have ht := (bsz_flat_mono w src pos hN hN (bo_inside w) final final).1
  have hx := (biv_seen w left (fun i a hi _ _ scan =>
    (bsz_flat_mono w src pos hi hi (bo_inside w) scan scan).1)).1
  obtain ⟨l,_,nu⟩ := cd_mul w hn hu
  obtain ⟨r,_,nt⟩ := cd_mul w hn ht
  obtain ⟨d,_,xd,ld,_⟩ := bcn_range w sums hn hn nN left right hu ht nu nt
    (fun _ _ hi _ ni lim scan => ⟨(bsz_flat_mono w src pos hn hi ni first scan).2,
      (bsz_flat_mono w src pos hi hN lim scan final).2⟩)
  have ly := within_trans w ld ⟨x,hx,an_swap w xd⟩
  obtain ⟨s,hs,sq⟩ := cd_mul w hn hn
  obtain ⟨z,_,qz⟩ := cd_mul w hq hs
  obtain ⟨a,ha,nv⟩ := cd_mul w hn (count_mul w hk hu ku)
  obtain ⟨c,_,qa⟩ := cd_mul w hq ha
  obtain ⟨h,gy,_⟩ := am_total w (cd_axis w hg) y
  have gc := am_compose w qk (packet_commute w nu ku nv) qa
  exact ⟨z,h,rr_square_product w four sq ((ri_double w two).mpr nN) qz,gy,
    within_trans w (be_mono w hq (be_mono w hn nv' sq nv) qz qa) (be_mono w hg ly gc gy)⟩

#print axioms bmd_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
