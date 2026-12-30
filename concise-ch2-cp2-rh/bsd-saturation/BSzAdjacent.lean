import BSzStop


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

/-- Moving to the next power of the same prime, the proper sum is the
    full sum at the preceding power. -/
theorem bsz_power (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hq : CountPrime Q e o q) (pow : rpow_at Q e o q i m) (qm : am_mul Q e o q m n)
    (first : BODiv Q e o F m u) (next : BInPass Q e o F n v) : SameRow Q u v := by
  obtain ⟨hm,nm⟩ := tally_input w ((multiplicity_power w hq pow q).1 am_refl)
  have hn := count_mul w hq.1 hm qm
  have nn := aq_live w qm hq.2.1 nm
  obtain ⟨x,nx⟩ := data.1 n hn nn
  obtain ⟨y,ny⟩ := (bo_repeat_data w data).1 n hn nn
  exact (an_group w).cancel (an_swap w (bv_power w data hq pow qm first nx ny))
    (bin_add w data hn nn nx next ny) am_refl

/-- At q^(i+1), the i-th proper scan gives F(q) + i. This index is
    one prime factor beyond the last-order multiplicity at q^i. -/
theorem bsz_adjacent (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : F e e)
    (hq : CountPrime Q e o q) (qb : F q b)
    (path : BInStack Q e o F i G) (pow : rpow_at Q e o q i m) (qm : am_mul Q e o q m n)
    (hit : G n x) : IntrinsicSum Q b i x := by
  refine (path (fun j H => BInStack Q e o F j H ∧
    ∀ r t z, rpow_at Q e o q j r → am_mul Q e o q r t → H t z →
      IntrinsicSum Q b j z) ?_ ?_).2 m n x pow qm hit
  · intro j jo
    refine ⟨bin_begin jo,?_⟩
    intro r t z jr qr tz
    have re := (rpow_zero_iff w (cd_axis w hq.1) jo).mp jr
    have qt := am_congr w (am_one_right w (cd_axis w hq.1)) qr am_refl (am_rev re)
    exact (rc_add_zero w jo).mpr (src.2.2 q t b z hq.1 hq.2.1 qt qb tz)
  rintro j k H ⟨prev,ih⟩ jk
  have next := bin_more prev jk
  refine ⟨next,?_⟩
  intro r t z kr qr tz
  obtain ⟨hj,data⟩ := bin_layer w src prev
  obtain ⟨d,_,jd,_⟩ := rpow_total w (cd_axis w hq.1) hj
  have hd := (tally_input w ((multiplicity_power w hq jd q).1 am_refl)).1
  obtain ⟨a,_,qd⟩ := cd_mul w hq.1 hd
  have dr := am_move w qd am_refl am_refl (rpow_unique w (rpow_succ jd jk qd) kr)
  obtain ⟨hr,nr⟩ := tally_input w ((multiplicity_power w hq kr q).1 am_refl)
  obtain ⟨u,ru⟩ := data.1 r hr nr
  obtain ⟨v,rv⟩ := (bin_data w data).1 r hr nr
  obtain ⟨y,ry⟩ := (bo_repeat_data w data).1 r hr nr
  obtain ⟨l,kl,last⟩ := bin_powers w src one hq next
  obtain ⟨hl,nl⟩ := tally_input w ((multiplicity_power w hq kl q).1 am_refl)
  obtain ⟨p,lp⟩ := (bin_data w data).1 l hl nl
  have ve := am_trans ((bin_data w data).2.2 r l v p hr nr (rpow_unique w kr kl) rv lp)
    (last.1 p lp)
  have yz := bsz_power w data hq kr qr ry tz
  exact az_rotate w (ih d r u jd dr ru) jk
    ((ag_rows w am_refl ve yz).mp (bin_add w data hr nr ru rv ry))

#print axioms bsz_power
#print axioms bsz_adjacent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
