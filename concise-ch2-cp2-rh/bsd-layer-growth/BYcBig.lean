import BYcRead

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

/-- Ask for a large reciprocal reading before choosing one clearing
    for the whole interval through d times the chosen cutoff. -/
theorem byc_big (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (scale : BMagCover Q e o s (BSmSize Q e o G))
    (hβ : rc_count Q e o β) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hk : rc_count Q e o k) :
    ∃ m N r a b, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Within Q e o β m ∧
      am_mul Q e o d m N ∧ rc_count Q e o r ∧ ¬ SameRow Q r o ∧
      BACovers Q e o N r ∧ BCnCovers Q e o N r ∧
      BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) r) o m a ∧
      am_mul Q e o k r b ∧ Within Q e o b a := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,hc,ks⟩ := cd_mul w hk hs
  obtain ⟨j,cc⟩ := plus c c
  obtain ⟨x,hx,nx,lower⟩ := bds_harmonic w (count_add w hc hc cc)
  obtain ⟨i,hi,sx⟩ := cd_mul w hs hx
  have ni := aq_live w sx ns nx
  obtain ⟨u,hu,ii⟩ := cd_mul w hi hi
  obtain ⟨m,ub⟩ := plus u β
  have hm := count_add w hu hβ ub
  have nm := fun mo => aq_live w ii ni ni (ro_proper w (roc_nonnegative w hu)
    (roc_nonnegative w hβ) ((ag_rows w am_refl am_refl mo).mp ub)).1
  obtain ⟨N,hN,dm⟩ := cd_mul w hd hm
  have mN := be_mono w hm (be_pos w hd nd) (am_one_right w (cd_axis w hm))
    (aq_comm w dm (cd_axis w hm))
  obtain ⟨l,r,hl,_,cov,sl,hr,nr,all,full⟩ := bws_clear w hs ns hN
  have um : Within Q e o u m := ⟨β,hβ,ub⟩
  have cover : BACovers Q e o u l :=
    fun a ha na au => cov a ha na (within_trans w au (within_trans w um mN))
  have xi := be_mono w hx (be_pos w hs ns) (am_one_right w (cd_axis w hx))
    (aq_comm w sx (cd_axis w hx))
  have iu := be_mono w hi (be_pos w hi ni) (am_one_right w (cd_axis w hi)) ii
  have cx := (bmag_clears w hs sl cover (within_trans w xi iu)).1
  have src := bnp_part w (ba_ones w) hl
  obtain ⟨a,read⟩ := byc_read w (bmag_size_data w data) hm hr
    (fun t ht nt tm => all t ht nt (within_trans w tm mN))
  obtain ⟨v,atU⟩ := byc_read w (bmag_size_data w data) hu hr
    (bmag_clears w hs sl cover (bo_inside w)).2
  obtain ⟨y,first⟩ := bo_exists w src (rc_null am_refl) hx
  obtain ⟨b,hb,kr⟩ := cd_mul w hk hr
  obtain ⟨f₀,bb⟩ := plus b b
  obtain ⟨z,yy⟩ := plus y y
  obtain ⟨p,two⟩ := plus e e
  have pb := (ri_double w two).mpr bb
  have jl := am_compose w ((ri_double w two).mpr cc) (am_compose w ks sl kr) pb
  have high := lower _ l y f₀ src hl (bmag_ones w hl cx) first jl z yy
  have by' := be_order w (rc_succ (count_one w) two) (ri_two_live w two) hb
    (biv_seen w first (fun _ _ _ _ _ => bnp_count w)).1 pb ((ri_double w two).mpr yy) high
  have yv := scale x i u l r y v hx nx sx ii hl cover sl first (byc_part atU)
  exact ⟨m,N,r,a,b,hm,nm,⟨u,hu,an_swap w ub⟩,dm,hr,nr,all,full,read,kr,
    within_trans w by' (within_trans w yv (byc_mono w data hr hu hm um atU read))⟩

#print axioms byc_big
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
