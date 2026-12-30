import BQtReturn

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

/-- Every first scan in the second half of the doubled interval
    contains the original prefix of magnitudes. -/
theorem bul_mass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n)
    (first : BOScan Q e o (BSmSize Q e o G) o n u)
    (nN : IntrinsicSum Q n n N)
    (right : BOTotal Q e o (BSmSize Q e o G) N y)
    (nu : am_mul Q e o n u l) : Within Q e o l y := by
  have src := bmag_size_data w data
  have pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o →
      BSmSize Q e o G i a → rc_count Q e o a := fun _ _ _ _ hit => hit.1
  have hN := count_add w hn hn nN
  have sums := bo_sum_data w src
  obtain ⟨t,final⟩ := bo_exists w src (rc_null am_refl) hN
  obtain ⟨x,left⟩ := bo_exists w sums (rc_null am_refl) hn
  have hu := (bsz_flat_mono w src pos hn hn (bo_inside w) first first).1
  have ht := (bsz_flat_mono w src pos hN hN (bo_inside w) final final).1
  have hx := (biv_seen w left (fun i a hi _ _ scan =>
    (bsz_flat_mono w src pos hi hi (bo_inside w) scan scan).1)).1
  obtain ⟨r,_,nt⟩ := cd_mul w hn ht
  obtain ⟨d,_,xd,ld,_⟩ := bcn_range w sums hn hn nN left right hu ht nu nt
    (fun _ _ hi _ ni lim scan => ⟨(bsz_flat_mono w src pos hn hi ni first scan).2,
      (bsz_flat_mono w src pos hi hN lim scan final).2⟩)
  exact within_trans w ld ⟨x,hx,an_swap w xd⟩

/-- A negative entry at d pairs the two signs on indices coprime to d.
    Once their absolute prefix reaches 2 d l at n, the cancellation
    covers l m at every m from 2 d n onward. -/
theorem bul_rate (w : rw_marked Q e o f M D P) {f₁ : X}
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dx : G d x) (neg : Smaller Q e o x o)
    (hl : rc_count Q e o l) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (dl : am_mul Q e o d l a) (aa : IntrinsicSum Q a a b)
    (large : ∀ u, BOScan Q e o (BSmSize Q e o (BSpRough Q e o d G)) o n u →
      Within Q e o b u) (nn' : IntrinsicSum Q n n r) (dr : am_mul Q e o d r t)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (tm : Within Q e o t m)
    (loss : BClLoss Q e o G m f₁ g c) (lm : am_mul Q e o l m y) :
    Within Q e o y c := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have rough := bsp_rough_data w data hd nd
  obtain ⟨q,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hr := count_add w hn hn nn'
  have qn := (ri_double w two).mpr nn'
  have nr := aq_live w qn (ri_two_live w two) nn
  have ht := count_mul w hd hr dr
  have nt := aq_live w dr nd nr
  obtain ⟨s,v,z,old⟩ := bcl_exact w data ht nt
  obtain ⟨j,_,lt⟩ := cd_mul w hl ht
  refine bng_rate w hA hB mask path hl ht nt hm nm tm old loss lt lm ?_
  have size := bmag_size_data w rough
  obtain ⟨u,first⟩ := (bo_sum_data w size).1 n hn nn
  obtain ⟨k,cost⟩ := (bo_sum_data w (bo_sum_data w size)).1 r hr nr
  obtain ⟨p,nu,_⟩ := am_total w (cd_axis w hn) u
  have ar := am_compose w (aq_comm w dl (cd_axis w hl)) dr lt
  have aq := aq_comm w ((ri_double w two).mpr aa) (cd_axis w (count_mul w hd hl dl))
  have nb := aq_comm w (am_compose w aq qn ar) (cd_axis w hn)
  exact within_trans w (be_mono w hn (large u first) nb nu)
    (within_trans w (bul_mass w rough hn first nn' cost nu)
      (bng_rough w hA hB mask path hd nd dx neg hr nr dr cost old))

#print axioms bul_mass
#print axioms bul_rate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
