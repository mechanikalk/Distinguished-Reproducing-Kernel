import BYjOuter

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

/-- The square test itself on the large prime contribution.
    The count of primes is measured at n, and r need not be a
    fixed fraction of n. No fading of this or any other row enters. -/
theorem byj_bound (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hk : rc_count Q e o k) (linear : BGrLinear Q e o k G)
    (hm : rc_count Q e o m) (mk : am_mul Q e o m k j)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (rr : am_mul Q e o r r z)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n s)
    (tally : BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n a)
    (ja : am_mul Q e o j a d) (nd : am_mul Q e o n d g) (gz : Within Q e o g z)
    (abs : BOScan Q e o (BSmSize Q e o (BLAt Q e o G
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n v)
    (mv : am_mul Q e o m v x) : Box Q e o x s := by
  have hs := count_mul w hn hn nn
  have hz := count_mul w hr hr rr
  have hv := bsz_div_scan w (fun _ _ _ _ term => term.1) abs
  obtain ⟨u,hu,ns⟩ := cd_mul w hn hs
  obtain ⟨b,hb,ku⟩ := cd_mul w hk hu
  obtain ⟨c,ba,_⟩ := am_total w (cd_axis w hb) a
  obtain ⟨y,zv,box⟩ := byj_outer w data hk linear hr rr hn nn ns ku tally ba abs
  obtain ⟨l,_,mb⟩ := cd_mul w hm hb
  obtain ⟨q,mc,_⟩ := am_total w (cd_axis w hm) c
  obtain ⟨h,ud,_⟩ := am_total w (cd_axis w hu) d
  obtain ⟨t,sg,_⟩ := am_total w (cd_axis w hs) g
  obtain ⟨i,_,sz⟩ := cd_mul w hs hz
  have uj := aq_comm w (am_compose w mk ku mb) (cd_axis w hu)
  have qh := am_congr w (am_compose w mb ba mc) (am_compose w uj ja ud) am_refl am_refl
  have ht := am_congr w ud (am_compose w (aq_comm w ns (cd_axis w hs)) nd sg) am_refl am_refl
  have sq := am_move w sg am_refl am_refl (am_rev (am_trans qh ht))
  obtain ⟨f',my,_⟩ := am_total w (cd_axis w hm) y
  exact be_drop w hz (aq_live w rr nr nr) hs (.inl (count_mul w hm hv mv))
    (packet_commute w mv zv my) (aq_comm w sz (cd_axis w hz))
    (be_extent w (be_mono w hs gz sq sz) (bq_box_mul w (be_self w hm) box my mc))

#print axioms byj_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
