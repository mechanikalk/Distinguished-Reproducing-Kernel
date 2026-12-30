import BYvSearch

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

/-- Failure of the comparison costs a harmonic increment at most
    twice the bound on the signed mass. All terms are signed. -/
theorem byv_compare (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k)
    (ut : IntrinsicSum Q u t h) (bu : Within Q e o b u)
    (hy : IntrinsicSum Q h y z) (ba : IntrinsicSum Q b a r) (zr : Within Q e o z r)
    (kt : am_mul Q e o k t p) (hh : IntrinsicSum Q h h q)
    (ky : am_mul Q e o k y x) (ka : am_mul Q e o k a v)
    (ex : Box Q e o x h) (ev : Box Q e o v h) : Within Q e o p q := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨i,ty⟩ := plus t y
  obtain ⟨j,ua⟩ := plus u a
  have ia := bmo_loss_cancel w (bp_swap w (an_swap w ut) hy ty) (an_swap w ua)
    (within_trans w zr (bds_harmonic_add w bu (bo_inside w) ba ua))
  obtain ⟨d,ki,_⟩ := am_total w (cd_axis w hk) i
  obtain ⟨g,xg⟩ := grp.reversible.onto x o
  exact bds_harmonic_add w (within_trans w (be_mono w hk ia ki ka) (bk_upper w ev))
    (bk_upper w (be_neg w xg ex))
    (defect_assoc w (ag_distrib w ty kt ky ki) xg (grp.reversible.toProbeSum.zero (ra_origin w) p).2) hh

/-- Cancel the common clearing and allow either orientation of the
    original magnification. The empty prefix has zero signed mass. -/
theorem byv_control (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (sign : SameRow Q m j ∨ IntrinsicSum Q m j o)
    (ha : rc_count Q e o a) (hk : rc_count Q e o k)
    (am : am_mul Q e o a m d) (kd : am_mul Q e o k d b)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (hh : rc_count Q e o h)
    (lb : am_mul Q e o l b r)
    (area : ¬ SameRow Q i o → BHsArea Q e o G r h i)
    (mass : BOScan Q e o (BCnPart Q e o G l) o i s)
    (js : am_mul Q e o j s x) (ax : am_mul Q e o a x y)
    (ky : am_mul Q e o k y z) : Box Q e o z h := by
  have hb := count_mul w hk (count_mul w ha hm am) kd
  obtain ⟨v,bs,_⟩ := am_total w (cd_axis w hb) s
  have bound : Box Q e o v h := by
    rcases hs_row_cases w i o with io|ni
    · exact ⟨o,rc_null am_refl,⟨h,hh,((an_group w).reversible.toProbeSum.zero (ra_origin w) h).1⟩,
        .inl ((am_zero w bs).mpr (.inr (bk_empty w io mass)))⟩
    obtain ⟨p,lv,_⟩ := am_total w (cd_axis w hl) v
    obtain ⟨q,_,lh⟩ := cd_mul w hl hh
    exact be_drop w hl nl hh (whole_mul w (.inl hb) (bcn_whole w data mass) bs) lv lh
      (area ni l s p q hl mass (am_compose w lb bs lv) (aq_comm w lh (cd_axis w hh)))
  obtain ⟨u,ms,_⟩ := am_total w (cd_axis w hm) s
  obtain ⟨t,au,_⟩ := am_total w (cd_axis w ha) u
  have tv := bhc_assoc w kd (am_compose w am ms au) bs
  rcases sign with mj|mj
  · have vz := am_congr w tv ky am_refl (am_congr w au ax am_refl (am_congr w ms js mj am_refl))
    exact bo_box w vz bound
  have ux := ad_right w (an_group w) mj ms js am_zero_left
  exact be_neg w (ag_distrib w (ag_distrib w ux au ax (am_zero_right w (cd_axis w ha))) tv ky
    (am_zero_right w (cd_axis w hk))) bound

#print axioms byv_compare
#print axioms byv_control
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
