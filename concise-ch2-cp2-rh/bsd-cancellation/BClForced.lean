import BClLate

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

/-- Agreement survives taking magnitudes, including the two
    possible sign witnesses at zero. -/
theorem bcl_magnitudes (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (same : BOAgree Q e o F G) :
    BOAgree Q e o (BSmSize Q e o F) (BSmSize Q e o G) := by
  rintro i a b hi ni left ⟨hb,y,iy,sign⟩
  obtain ⟨x,ix⟩ := data.1 i hi ni
  have xy := same i x y hi ni ix iy
  refine (bmag_size_data w data).2.2 i i a b hi ni am_refl left ⟨hb,x,ix,?_⟩
  rcases sign with yb|by'
  · exact .inl (am_trans xy yb)
  exact .inr ((ag_rows w am_refl xy am_refl).mpr by')

/-- Every positive cut has an exact loss, even without any prime
    hypotheses. Compute it before making a comparison between cuts. -/
theorem bcl_exact (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ a x c, BClLoss Q e o G m a x c := by
  obtain ⟨a,cost⟩ := (bo_sum_data w (bo_sum_data w (bmag_size_data w data))).1 m hm nm
  obtain ⟨x,abs⟩ := (bmag_size_data w (bo_sum_data w (bo_sum_data w data))).1 m hm nm
  obtain ⟨u,left⟩ := (bo_sum_data w (bo_sum_data w (bmag_part_data w data))).1 m hm nm
  obtain ⟨v,right⟩ :=
    (bo_sum_data w (bo_sum_data w (bmag_part_data w (bnp_flip w data)))).1 m hm nm
  obtain ⟨uv,signed⟩ := bcl_parts w data left right cost
  obtain ⟨s,read,sign⟩ := abs.2
  have sv := signed s read
  have plus := (an_group w).reversible.toProbeSum.total
  rcases sign with sx|xs
  · have hv := (biv_seen w right (fun _ _ _ _ _ scan =>
      (biv_seen w scan (fun _ _ _ _ _ => bnp_count w)).1)).1
    obtain ⟨c,vv⟩ := plus v v
    exact ⟨a,x,c,cost,abs,count_add w hv hv vv,
      (ag_rows w sx am_refl am_refl).mp (az_rotate w sv vv uv)⟩
  have hu := (biv_seen w left (fun _ _ _ _ _ scan =>
    (biv_seen w scan (fun _ _ _ _ _ => bnp_count w)).1)).1
  obtain ⟨c,uu⟩ := plus u u
  have xu := az_rotate w xs sv ((an_group w).reversible.toProbeSum.zero (ra_origin w) v).1
  exact ⟨a,x,c,cost,abs,count_add w hu hu uu,az_rotate w xu uu (an_swap w uv)⟩

/-- At each cut the loss is twice the lesser sign total. It agrees
    across every admissible mask and every reading of this depth. -/
theorem bcl_forced (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
        ∃ a x c, BClLoss Q e o G m a x c ∧
          (∀ u v, BOTotal Q e o (fun i z => BNpPart Q e o G i i z) m u →
            BOTotal Q e o (fun i z => BNpPart Q e o (BNpFlip Q o G) i i z) m v →
            (Within Q e o u v ∧ IntrinsicSum Q u u c) ∨
              (Within Q e o v u ∧ IntrinsicSum Q v v c)) ∧
          ∀ g j H b y d, BUMask Q e o A B g → SameRow Q i j →
            BORepeat Q e o (BUCoeff Q e o A B g) j H → BClLoss Q e o H m b y d →
            SameRow Q a b ∧ SameRow Q x y ∧ SameRow Q c d := by
  intro m hm nm
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  obtain ⟨a,x,c,loss⟩ := bcl_exact w data hm nm
  obtain ⟨cost,abs,_,xc⟩ := id loss
  refine ⟨a,x,c,loss,?_,?_⟩
  · intro u v left right
    obtain ⟨uv,signed⟩ := bcl_parts w data left right cost
    obtain ⟨hx,s,read,sign⟩ := abs
    have sv := signed s read
    have plus := (an_group w).reversible.toProbeSum.total
    rcases sign with sx|xs
    · obtain ⟨d,vv⟩ := plus v v
      have dc := (an_group w).cancel
        ((ag_rows w sx am_refl am_refl).mp (az_rotate w sv vv uv)) xc am_refl
      exact .inr ⟨⟨x,hx,an_swap w ((ag_rows w sx am_refl am_refl).mp sv)⟩,
        (ag_rows w am_refl am_refl dc).mp vv⟩
    obtain ⟨d,uu⟩ := plus u u
    have xu := az_rotate w xs sv ((an_group w).reversible.toProbeSum.zero (ra_origin w) v).1
    have dc := (an_group w).cancel (az_rotate w xu uu (an_swap w uv)) xc am_refl
    exact .inl ⟨⟨x,hx,an_swap w xu⟩,(ag_rows w am_refl am_refl dc).mp uu⟩
  rintro g j H b y d other ij more ⟨full,mag,_,yd⟩
  have out := (bu_reading w hA hB other).1
  have dst := (bo_layer w out more).2
  have coeff := (bgd_coeff w hA hB am_refl am_refl mask other).2
  have same := (bo_layers w src out path more ij).mpr
    (fun n u v hn nn nu nv => out.2.2 n n u v hn nn am_refl ((coeff n u).mp nu) nv)
  have ab := (bo_total_iff w (bmag_size_data w data) (bmag_size_data w dst)).mpr
    (bcl_magnitudes w data same) m a b hm nm cost full
  have xy := bcl_magnitudes w (bo_sum_data w (bo_sum_data w data))
    ((bo_total_iff w data dst).mpr same) m x y hm nm abs mag
  exact ⟨ab,xy,(an_group w).cancel ((ag_rows w xy am_refl ab).mp xc) yd am_refl⟩

#print axioms bcl_magnitudes
#print axioms bcl_exact
#print axioms bcl_forced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
