import InternalMeasurements

set_option autoImplicit false
set_option genInjectivity false

-- ThermalDifference
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Translation preserves strict comparison on the recovered axis. -/
theorem thermal_translate (w : rw_marked Q e o f M D P)
    (xy : IntrinsicSum Q x y z) (xt : IntrinsicSum Q x t u) :
    ro_less Q e o y t ↔ ro_less Q e o z u := by
  constructor
  · rintro ⟨d,pd,yd⟩
    obtain ⟨a,zd⟩ := (an_group w).reversible.toProbeSum.total z d
    have au := (an_group w).single (az_rotate w xy yd zd) xt
    exact ⟨d,pd,(ag_rows w am_refl am_refl au).mp zd⟩
  rintro ⟨d,pd,zd⟩
  obtain ⟨a,yd⟩ := (an_group w).reversible.toProbeSum.total y d
  have ab := (an_group w).cancel (az_rotate w xy yd zd) xt am_refl
  exact ⟨d,pd,(ag_rows w am_refl am_refl ab).mp yd⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ThermalRadialOrder
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Non-strict comparison by a nonnegative measured increment. -/
def RadialLe (Q : X → X → Prop) (e o x y : X) : Prop :=
  ∃ d, ro_real_square Q e o d ∧ IntrinsicSum Q x d y


theorem thermal_le_lt (w : rw_marked Q e o f M D P)
    (xy : RadialLe Q e o x y) (yz : ro_less Q e o y z) : ro_less Q e o x z := by
  obtain ⟨a,pa,xa⟩ := xy
  obtain ⟨b,pb,yb⟩ := yz
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨c,ro_rise w pa pb ab,az_rotate w xa ab yb⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ThermalShellProjection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Squared magnitude of the projection of a point on the shell
    onto the recovered unit. No bound or count occurs in this test. -/
def ShellProjection (Q : X → X → Prop) (e o m a : X) : Prop :=
  ∃ x u, ap_value Q e o x x m ∧ ap_value Q e o x e u ∧ ap_value Q e o u u a


/-- Every value permitted by the Gram comparison is attained. -/
theorem thermal_projection_iff (w : rw_marked Q e o f M D P) :
    ShellProjection Q e o m a ↔ ro_real_square Q e o a ∧ RadialLe Q e o a m := by
  constructor
  · rintro ⟨x,u,xx,xu,uu⟩
    obtain ⟨v,_,us,vs,_⟩ := am_star_total w xu.1
    obtain ⟨_,uv,_⟩ := am_total w xu.1 v
    have ua := am_move w uv am_refl am_refl (ap_unique w (hs_pair_product w vs uv) uu)
    exact ⟨ro_diag w uu,(rm_cauchy w xx (ap_scalar w am_unit) xu (ap_swap w xu us)
      (am_one_right w xx.1) ua).1⟩
  rintro ⟨⟨u,us,uu⟩,b,⟨v,vs,vv⟩,ab⟩
  obtain ⟨p,vf,_⟩ := am_total w (ad_axis w vv) f
  obtain ⟨x,up⟩ := (an_group w).reversible.toProbeSum.total u p
  exact ⟨x,u,ap_formula w up vf up vf us vs uu vv ab,
    (ap_coordinates w up vf (ad_axis w uu)).1,hs_pair_product w us uu⟩


/-- For counts, the observed interval through m is precisely the
    half-open range below its measured form diagonal h. -/
theorem thermal_projection_count (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (ca : rc_count Q e o a) (em : IntrinsicSum Q e m h) :
    (ShellProjection Q e o m a ↔ ro_less Q e o a h) ∧
    (ro_less Q e o a h ↔ Within Q e o a m) := by
  have ch := rc_succ cm (an_swap w em)
  have gap : ro_less Q e o a h → Within Q e o a m := by
    intro ah
    obtain ⟨t,ct,nt,at'⟩ := (roc_gap w ca ch).mp ah
    obtain ⟨b,cb,be⟩ := (rc_cases ct).resolve_left nt
    obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
    have ce := (rc_add_step w be ab).mp at'
    exact ⟨b,cb,(ag_rows w am_refl am_refl ((an_group w).cancel (an_swap w ce) em am_refl)).mp ab⟩
  have lt : ShellProjection Q e o m a → ro_less Q e o a h := fun obs =>
    thermal_le_lt w ((thermal_projection_iff w).mp obs).2 (roc_next w (an_swap w em))
  have make : Within Q e o a m → ShellProjection Q e o m a := by
    rintro ⟨b,cb,ab⟩
    exact (thermal_projection_iff w).mpr ⟨roc_nonnegative w ca,b,roc_nonnegative w cb,ab⟩
  exact ⟨⟨lt,fun ok => make (gap ok)⟩,gap,fun ab => lt (make ab)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ThermalMeanOrderPair
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

theorem thermal_strict_weak (w : rw_marked Q e o f M D P)
    (lt : ro_less Q e o a b) (le : RadialLe Q e o b c) : ro_less Q e o a c := by
  obtain ⟨p,pp,ap⟩ := lt
  obtain ⟨q,nq,bq⟩ := le
  obtain ⟨r,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨r,ro_rise w nq pp (an_swap w pq),az_rotate w ap pq bq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ThermalProjectionIndex
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Number an ordered pair by the form diagonal times its first
    reading plus its second. Bounds and uniqueness are conclusions. -/
def ProjectionIndex (Q : X → X → Prop) (e o h a b i : X) : Prop :=
  ∃ p, am_mul Q e o h a p ∧ IntrinsicSum Q p b i


theorem thermal_index_below (w : rw_marked Q e o f M D P)
    (ph : ro_positive Q e o h) (ca : rc_count Q e o a) (cx : rc_count Q e o x)
    (ax : ro_less Q e o a x) (bh : ro_less Q e o b h)
    (tag : ProjectionIndex Q e o h a b i) (hx : am_mul Q e o h x t) :
    ro_less Q e o i t := by
  obtain ⟨p,ha,pb⟩ := tag
  obtain ⟨u,cu,nu,au⟩ := (roc_gap w ca cx).mp ax
  obtain ⟨v,cv,ve⟩ := (rc_cases cu).resolve_left nu
  obtain ⟨y,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  obtain ⟨g,hv,_⟩ := am_total w (ad_axis w ha) v
  obtain ⟨z,hy,_⟩ := am_total w (ad_axis w ha) y
  have ph' := ag_distrib w ae ha (am_one_right w (ad_axis w ha)) hy
  have yv := an_swap w (az_rotate w ve (an_swap w ae) (an_swap w au))
  exact thermal_strict_weak w ((thermal_translate w pb ph').mp bh)
    ⟨g,ro_product w ph.1 (roc_nonnegative w cv) hv,ag_distrib w yv hy hv hx⟩


/-- Two indices agree precisely when both projection readings agree. -/
theorem thermal_index_same (w : rw_marked Q e o f M D P)
    (ph : ro_positive Q e o h) (ca : rc_count Q e o a) (cx : rc_count Q e o x)
    (nb : ro_real_square Q e o b) (ny : ro_real_square Q e o y)
    (bh : ro_less Q e o b h) (yh : ro_less Q e o y h)
    (left : ProjectionIndex Q e o h a b i) (right : ProjectionIndex Q e o h x y j) :
    SameRow Q i j ↔ SameRow Q a x ∧ SameRow Q b y := by
  obtain ⟨p,ha,pb⟩ := left
  obtain ⟨q,hx,qy⟩ := right
  constructor
  · intro eq
    have ax : SameRow Q a x := by
      rcases ro_total w (rc_self w ca) (rc_self w cx) with same|lt|gt
      · exact same
      · have iq := thermal_index_below w ph ca cx lt bh ⟨p,ha,pb⟩ hx
        exact False.elim (ro_strict w (thermal_strict_weak w iq ⟨y,ny,qy⟩) eq)
      have jp := thermal_index_below w ph cx ca gt yh ⟨q,hx,qy⟩ ha
      exact False.elim (ro_strict w (thermal_strict_weak w jp ⟨b,nb,pb⟩) (am_rev eq))
    exact ⟨ax,(an_group w).cancel ((ag_rows w (am_congr w ha hx am_refl ax) am_refl eq).mp pb) qy am_refl⟩
  rintro ⟨ax,by'⟩
  exact (an_group w).single ((ag_rows w (am_congr w ha hx am_refl ax) by' am_refl).mp pb) qy

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ThermalProjectionGrid
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- All ordered pairs of count readings from the same shell.
    The inputs to the two slots may vary independently. -/
def ShellReports (Q : X → X → Prop) (e o m a b : X) : Prop :=
  rc_count Q e o a ∧ rc_count Q e o b ∧ ShellProjection Q e o m a ∧ ShellProjection Q e o m b


/-- This is the existing band grid up to row agreement. Every pair
    has an index and the index comparison detects both readings. -/
theorem thermal_projection_grid (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (em : IntrinsicSum Q e m h) (hh : am_mul Q e o h h c) :
    (∀ a b, ShellReports Q e o m a b ↔ ∃ u v, BandCell Q e o m a b u v) ∧
    (∀ a b, ShellReports Q e o m a b → ∃ i, ProjectionIndex Q e o h a b i) ∧
    (∀ a b x y i j, ShellReports Q e o m a b → ShellReports Q e o m x y →
      ProjectionIndex Q e o h a b i → ProjectionIndex Q e o h x y j →
        (SameRow Q i j ↔ SameRow Q a x ∧ SameRow Q b y)) ∧
    (∀ i, (∃ a b, ShellReports Q e o m a b ∧ ProjectionIndex Q e o h a b i) ↔
      rc_count Q e o i ∧ ro_less Q e o i c) := by
  have ch := rc_succ cm (an_swap w em)
  have ph := ro_rise w (roc_nonnegative w cm) (ro_unit w) (an_swap w em)
  have cut := fun a (ha : rc_count Q e o a) => thermal_projection_count w cm ha em
  refine ⟨?_,?_,?_,?_⟩
  · intro a b
    refine Iff.trans ?_ band_cell_iff.symm
    constructor
    · rintro ⟨ca,cb,aa,bb⟩
      exact ⟨ca,cb,((cut a ca).1.trans (cut a ca).2).mp aa,((cut b cb).1.trans (cut b cb).2).mp bb⟩
    rintro ⟨ca,cb,aa,bb⟩
    exact ⟨ca,cb,((cut a ca).1.trans (cut a ca).2).mpr aa,((cut b cb).1.trans (cut b cb).2).mpr bb⟩
  · intro a b _
    obtain ⟨p,ha,_⟩ := am_total w (ad_axis w hh) a
    obtain ⟨i,pb⟩ := (an_group w).reversible.toProbeSum.total p b
    exact ⟨i,p,ha,pb⟩
  · rintro a b x y i j ⟨ca,cb,_,bb⟩ ⟨cx,cy,_,yy⟩
    exact thermal_index_same w ph ca cx (roc_nonnegative w cb) (roc_nonnegative w cy)
      ((cut b cb).1.mp bb) ((cut y cy).1.mp yy)
  intro i
  constructor
  · rintro ⟨a,b,⟨ca,cb,aa,bb⟩,p,ha,pb⟩
    exact ⟨count_add w (count_mul w ch ca ha) cb pb,thermal_index_below w ph ca ch
      ((cut a ca).1.mp aa) ((cut b cb).1.mp bb) ⟨p,ha,pb⟩ hh⟩
  rintro ⟨ci,ic⟩
  obtain ⟨a,p,b,t,ca,ha,pb,cb,ct,bt,nt⟩ := count_remainder w ci ch ph.2
  have ah := (ro_dilate w ph ha hh).mpr (thermal_le_lt w ⟨b,roc_nonnegative w cb,pb⟩ ic)
  have bh : ro_less Q e o b h := ⟨t,⟨roc_nonnegative w ct,nt⟩,bt⟩
  exact ⟨a,b,⟨ca,cb,(cut a ca).1.mpr ah,(cut b cb).1.mpr bh⟩,p,ha,pb⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ThermalProjectionCensus
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Count the observed rows and ordered pairs by the ends of their
    ranges of indices. Neither endpoint is given a formula here. -/
def ProjectionCensus (Q : X → X → Prop) (e o m h c : X) : Prop :=
  rc_count Q e o h ∧ rc_count Q e o c ∧
    (∀ a, rc_count Q e o a → (ShellProjection Q e o m a ↔ ro_less Q e o a h)) ∧
    ∀ i, (∃ a b, ShellReports Q e o m a b ∧ ProjectionIndex Q e o h a b i) ↔
      rc_count Q e o i ∧ ro_less Q e o i c


theorem thermal_index_cut (w : rw_marked Q e o f M D P)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (cut : ∀ i, rc_count Q e o i → (ro_less Q e o i a ↔ ro_less Q e o i b)) :
    SameRow Q a b := by
  rcases ro_total w (rc_self w ca) (rc_self w cb) with eq|lt|gt
  · exact eq
  · exact False.elim (ro_strict w ((cut a ca).mpr lt) am_refl)
  exact False.elim (ro_strict w ((cut b cb).mp gt) am_refl)


theorem thermal_index_move (w : rw_marked Q e o f M D P) (same : SameRow Q h H) :
    ProjectionIndex Q e o h a b i → ProjectionIndex Q e o H a b i := by
  rintro ⟨p,ha,pb⟩
  exact ⟨p,am_move w ha same am_refl am_refl,pb⟩


/-- Both ranges end at measured values, uniquely as rows. The proof
    counts observations without using the interval weight. -/
theorem thermal_census_shape (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (em : IntrinsicSum Q e m h) (hh : am_mul Q e o h h c) :
    ProjectionCensus Q e o m A B ↔ SameRow Q A h ∧ SameRow Q B c := by
  have ch := rc_succ cm (an_swap w em)
  have cc := count_mul w ch ch hh
  have sides := fun a (ca : rc_count Q e o a) => (thermal_projection_count w cm ca em).1
  have grid := (thermal_projection_grid w cm em hh).2.2.2
  constructor
  · rintro ⟨ca,cb,left,both⟩
    have ah := thermal_index_cut w ca ch (fun i ci => (left i ci).symm.trans (sides i ci))
    refine ⟨ah,thermal_index_cut w cb cc ?_⟩
    intro i ci
    constructor
    · intro lt
      obtain ⟨a,b,pair,tag⟩ := (both i).mpr ⟨ci,lt⟩
      exact ((grid i).mp ⟨a,b,pair,thermal_index_move w ah tag⟩).2
    intro lt
    obtain ⟨a,b,pair,tag⟩ := (grid i).mpr ⟨ci,lt⟩
    exact ((both i).mp ⟨a,b,pair,thermal_index_move w (am_rev ah) tag⟩).2
  rintro ⟨ah,bc⟩
  refine ⟨count_move w ch (am_rev ah),count_move w cc (am_rev bc),?_,?_⟩
  · intro i ci
    exact (sides i ci).trans ⟨fun lt => ro_lt_rows w lt am_refl (am_rev ah),
      fun lt => ro_lt_rows w lt am_refl ah⟩
  intro i
  constructor
  · rintro ⟨a,b,pair,tag⟩
    obtain ⟨ci,lt⟩ := (grid i).mp ⟨a,b,pair,thermal_index_move w ah tag⟩
    exact ⟨ci,ro_lt_rows w lt am_refl (am_rev bc)⟩
  rintro ⟨ci,lt⟩
  obtain ⟨a,b,pair,tag⟩ := (grid i).mpr ⟨ci,ro_lt_rows w lt am_refl bc⟩
  exact ⟨a,b,pair,thermal_index_move w (am_rev ah) tag⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTruncate
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop} {K : X → X → X → Prop}
variable {e o f b j k l r t : X}

/-- The observed section orders fill the count interval before
    the fourth successor, with comparisons made on rows throughout. -/
theorem particle_order_range (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) :
    SectionOrder Q e o K j ↔ rc_count Q e o j ∧ ro_less Q e o j k := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have co : rc_count Q e o o := rc_null am_refl
  have ce := count_one w
  have cr := rc_succ ce two
  have ct := rc_succ cr three
  refine (particle_spectrum w kc two three).trans ?_
  constructor
  · have tk := roc_next w four
    have rk := ro_trans w (roc_next w three) tk
    have ek := ro_trans w (roc_next w two) rk
    have ok := ro_trans w (roc_next w (zero e).1) ek
    rintro (jo|je|jr|jt)
    · exact ⟨count_move w co (am_rev jo),ro_lt_rows w ok (am_rev jo) am_refl⟩
    · exact ⟨count_move w ce (am_rev je),ro_lt_rows w ek (am_rev je) am_refl⟩
    · exact ⟨count_move w cr (am_rev jr),ro_lt_rows w rk (am_rev jr) am_refl⟩
    exact ⟨count_move w ct (am_rev jt),ro_lt_rows w tk (am_rev jt) am_refl⟩
  rintro ⟨hj,jk⟩
  have descend : ∀ {a b}, rc_count Q e o a → IntrinsicSum Q a e b →
      ro_less Q e o j b → SameRow Q j a ∨ ro_less Q e o j a := by
    intro a b ha ab jb
    obtain ⟨d,hd,jd⟩ := (thermal_projection_count w ha hj (an_swap w ab)).2.mp jb
    rcases ro_cases w d with dz|nd
    · exact .inl ((rc_add_zero w dz).mp jd)
    exact .inr ((roc_gap w hj ha).mpr ⟨d,hd,nd,jd⟩)
  rcases descend ct four jk with jt|lt
  · exact .inr (.inr (.inr jt))
  rcases descend cr three lt with jr|lr
  · exact .inr (.inr (.inl jr))
  rcases descend ce two lr with je|le
  · exact .inr (.inl je)
  obtain ⟨d,hd,jd⟩ := (thermal_projection_count w co hj (zero e).2).2.mp le
  exact .inl (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w hd) jd).1

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleBlend
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f i j l m n p x y z A B C D E F G I J N W : X}

/-- Weight the four measured components and add the two parity sums. -/
def Blend (Q : X → X → Prop) (e o m B C D I J N W z : X) : Prop :=
  ∃ i j k l r s, am_mul Q e o m I i ∧ am_mul Q e o B J j ∧
    am_mul Q e o C N k ∧ am_mul Q e o D W l ∧
    IntrinsicSum Q i k r ∧ IntrinsicSum Q j l s ∧ IntrinsicSum Q r s z


theorem particle_blend_same (w : rw_marked Q e o f M D₀ P)
    (left : Blend Q e o m B C D I J N W x) (right : Blend Q e o m B C D I J N W y) :
    SameRow Q x y := by
  obtain ⟨_,_,_,_,_,_,mi,bj,cn,dw,ik,jl,rs⟩ := left
  obtain ⟨_,_,_,_,_,_,mi',bj',cn',dw',ik',jl',rs'⟩ := right
  have ii := am_congr w mi mi' am_refl am_refl
  have jj := am_congr w bj bj' am_refl am_refl
  have kk := am_congr w cn cn' am_refl am_refl
  have ll := am_congr w dw dw' am_refl am_refl
  have rr := (an_group w).single ((ag_rows w ii kk am_refl).mp ik) ik'
  have ss := (an_group w).single ((ag_rows w jj ll am_refl).mp jl) jl'
  exact (an_group w).single ((ag_rows w rr ss am_refl).mp rs) rs'


theorem particle_blend_add (w : rw_marked Q e o f M D₀ P)
    (left : Blend Q e o m B C D I J N W x) (right : Blend Q e o m B C D i j n p y)
    (ai : IntrinsicSum Q I i A) (bj : IntrinsicSum Q J j E)
    (cn : IntrinsicSum Q N n F) (dp : IntrinsicSum Q W p G) (xy : IntrinsicSum Q x y z) :
    Blend Q e o m B C D A E F G z := by
  obtain ⟨_,_,_,_,r,s,mI,bJ,cN,dW,ik,jl,rs⟩ := left
  obtain ⟨_,_,_,_,r',s',mi,bj',cn',dp',ik',jl',rs'⟩ := right
  obtain ⟨_,ma,_⟩ := am_total w (ad_axis w mI) A
  obtain ⟨_,be,_⟩ := am_total w (ad_axis w bJ) E
  obtain ⟨_,cf,_⟩ := am_total w (ad_axis w cN) F
  obtain ⟨_,dg,_⟩ := am_total w (ad_axis w dW) G
  obtain ⟨_,rr⟩ := (an_group w).reversible.toProbeSum.total r r'
  obtain ⟨_,ss⟩ := (an_group w).reversible.toProbeSum.total s s'
  exact ⟨_,_,_,_,_,_,ma,be,cf,dg,
    raq_medial w ik ik' (ag_distrib w ai mI mi ma) (ag_distrib w cn cN cn' cf) rr,
    raq_medial w jl jl' (ag_distrib w bj bJ bj' be) (ag_distrib w dp dW dp' dg) ss,
    raq_medial w rs rs' rr ss xy⟩


theorem particle_blend_scale (w : rw_marked Q e o f M D₀ P)
    (left : Blend Q e o m B C D I J N W x)
    (ai : am_mul Q e o l I A) (bj : am_mul Q e o l J E)
    (cn : am_mul Q e o l N F) (dp : am_mul Q e o l W G) (xy : am_mul Q e o l x y) :
    Blend Q e o m B C D A E F G y := by
  obtain ⟨a,b,c,d,r,s,mI,bJ,cN,dW,ac,bd,rs⟩ := left
  have rl := ad_axis w xy
  obtain ⟨_,la,_⟩ := am_total w rl a
  obtain ⟨_,lb,_⟩ := am_total w rl b
  obtain ⟨_,lc,_⟩ := am_total w rl c
  obtain ⟨_,ld,_⟩ := am_total w rl d
  obtain ⟨_,lr,_⟩ := am_total w rl r
  obtain ⟨_,ls,_⟩ := am_total w rl s
  exact ⟨_,_,_,_,_,_,raq_cross w ai mI la,raq_cross w bj bJ lb,
    raq_cross w cn cN lc,raq_cross w dp dW ld,
    ag_distrib w ac la lc lr,ag_distrib w bd lb ld ls,ag_distrib w rs lr ls xy⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleIncrements
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Read the same three summands from the opposite end. -/
theorem particle_regroup (w : rw_marked Q e o f M D₀ P) (ab : IntrinsicSum Q a b c)
    (bd : IntrinsicSum Q b d l) (af : IntrinsicSum Q a l g) :
    IntrinsicSum Q c d g :=
  an_swap w (az_rotate w (an_swap w bd) (an_swap w ab) (an_swap w af))


theorem particle_merge (w : rw_marked Q e o f M D₀ P) (ab : IntrinsicSum Q a b c)
    (ka : am_mul Q e o k a x) (kb : am_mul Q e o k b y) (xy : IntrinsicSum Q x y z) :
    am_mul Q e o k c z := by
  obtain ⟨_,kc,_⟩ := am_total w (ad_axis w ka) c
  exact am_move w kc am_refl am_refl ((an_group w).single (ag_distrib w ab ka kb kc) xy)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleExchangeMode
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {D₁ D₂ U₃ D₃ : X}

theorem particle_blend_move (w : rw_marked Q e o f M D₀ P)
    (read : Blend Q e o m B C D I J N W z)
    (eq : SameRow Q I A ∧ SameRow Q J E ∧ SameRow Q N F ∧ SameRow Q W G) :
    Blend Q e o m B C D A E F G z := by
  obtain ⟨_,_,_,_,_,_,mi,bj,cn,dw,ik,jl,rs⟩ := read
  exact ⟨_,_,_,_,_,_,am_move w mi am_refl eq.1 am_refl,am_move w bj am_refl eq.2.1 am_refl,
    am_move w cn am_refl eq.2.2.1 am_refl,am_move w dw am_refl eq.2.2.2 am_refl,ik,jl,rs⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRectangle
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f m n h k c C : X}

/-- The indices of ordered reports from the two shells fill the count
    range ending just before c. Use any representative of the second
    shell's stride. The endpoint has no prescribed formula. -/
def ReportRectangle (Q : X → X → Prop) (e o m n c : X) : Prop :=
  rc_count Q e o c ∧ ∀ k, IntrinsicSum Q n e k →
    ∀ i, (∃ a b, rc_count Q e o a ∧ rc_count Q e o b ∧
      ShellProjection Q e o m a ∧ ShellProjection Q e o n b ∧ ProjectionIndex Q e o k a b i) ↔
        rc_count Q e o i ∧ ro_less Q e o i c


/-- Each pair has an index. Agreement of indices detects agreement
    in both slots, and dividing by the stride recovers a pair at
    every count below the product. -/
theorem particle_rectangle_grid (w : rw_marked Q e o f M D₀ P)
    (cm : rc_count Q e o m) (cn : rc_count Q e o n)
    (mh : IntrinsicSum Q m e h) (nk : IntrinsicSum Q n e k) (hk : am_mul Q e o h k C) :
    (∀ a b, rc_count Q e o a → rc_count Q e o b → ShellProjection Q e o m a →
      ShellProjection Q e o n b → ∃ i, ProjectionIndex Q e o k a b i) ∧
    (∀ a b x y i j, rc_count Q e o a → rc_count Q e o b → rc_count Q e o x → rc_count Q e o y →
      ShellProjection Q e o n b → ShellProjection Q e o n y →
      ProjectionIndex Q e o k a b i → ProjectionIndex Q e o k x y j →
        (SameRow Q i j ↔ SameRow Q a x ∧ SameRow Q b y)) ∧
    ∀ i, (∃ a b, rc_count Q e o a ∧ rc_count Q e o b ∧
      ShellProjection Q e o m a ∧ ShellProjection Q e o n b ∧ ProjectionIndex Q e o k a b i) ↔
        rc_count Q e o i ∧ ro_less Q e o i C := by
  have ch := rc_succ cm mh
  have ck := rc_succ cn nk
  have pk := ro_rise w (roc_nonnegative w cn) (ro_unit w) nk
  have kh := aq_comm w hk (am_star_axis w (rc_self w ck))
  have left := fun a (ca : rc_count Q e o a) => (thermal_projection_count w cm ca (an_swap w mh)).1
  have right := fun b (cb : rc_count Q e o b) => (thermal_projection_count w cn cb (an_swap w nk)).1
  refine ⟨?_,?_,?_⟩
  · intro a b _ _ _ _
    obtain ⟨p,ka,_⟩ := am_total w (ad_axis w kh) a
    obtain ⟨i,pb⟩ := (an_group w).reversible.toProbeSum.total p b
    exact ⟨i,p,ka,pb⟩
  · intro a b x y i j ca cb cx cy bb yy
    exact thermal_index_same w pk ca cx (roc_nonnegative w cb) (roc_nonnegative w cy)
      ((right b cb).mp bb) ((right y cy).mp yy)
  intro i
  constructor
  · rintro ⟨a,b,ca,cb,aa,bb,p,ka,pb⟩
    exact ⟨count_add w (count_mul w ck ca ka) cb pb,thermal_index_below w pk ca ch
      ((left a ca).mp aa) ((right b cb).mp bb) ⟨p,ka,pb⟩ kh⟩
  rintro ⟨ci,ic⟩
  obtain ⟨a,p,b,t,ca,ka,pb,cb,ct,bt,nt⟩ := count_remainder w ci ck pk.2
  have ah := (ro_dilate w pk ka kh).mpr (thermal_le_lt w ⟨b,roc_nonnegative w cb,pb⟩ ic)
  have bk : ro_less Q e o b k := ⟨t,⟨roc_nonnegative w ct,nt⟩,bt⟩
  exact ⟨a,b,ca,cb,(left a ca).mpr ah,(right b cb).mpr bk,p,ka,pb⟩


/-- The unique stop of the two-shell census is the product of
    the two single-report counts, up to agreement of rows. -/
theorem particle_rectangle (w : rw_marked Q e o f M D₀ P)
    (cm : rc_count Q e o m) (cn : rc_count Q e o n)
    (mh : IntrinsicSum Q m e h) (nk : IntrinsicSum Q n e k) (hk : am_mul Q e o h k C) :
    ReportRectangle Q e o m n c ↔ SameRow Q c C := by
  have cc := count_mul w (rc_succ cm mh) (rc_succ cn nk) hk
  constructor
  · rintro ⟨count,cut⟩
    have grid := (particle_rectangle_grid w cm cn mh nk hk).2.2
    refine thermal_index_cut w count cc ?_
    intro i ci
    exact ⟨fun lt => ((grid i).mp ((cut k nk i).mpr ⟨ci,lt⟩)).2,
      fun lt => ((cut k nk i).mp ((grid i).mpr ⟨ci,lt⟩)).2⟩
  intro same
  refine ⟨count_move w cc (am_rev same),?_⟩
  intro K nK
  have hK := am_move w hk am_refl ((an_group w).single nk nK) (am_rev same)
  exact (particle_rectangle_grid w cm cn mh nK hK).2.2

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePlaneTerms
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Coordinates in the frame returned at the admitted unit. -/
def FramePoint (Q : X → X → Prop) (e o f x a b : X) : Prop :=
  Aligned Q e a ∧ Aligned Q e b ∧ ∃ y, am_mul Q e o b f y ∧ IntrinsicSum Q a y x


/-- Products of the frame readings. Their use as coefficients
    or as sections has to be justified separately. -/
def PlaneTerms (Q : X → X → Prop) (e o a b A B C D E F G : X) : Prop :=
  am_mul Q e o a a A ∧ am_mul Q e o a b B ∧ am_mul Q e o b b C ∧
  am_mul Q e o a A D ∧ am_mul Q e o b A E ∧ am_mul Q e o a C F ∧ am_mul Q e o b C G


theorem particle_plane_terms (w : rw_marked Q e o f M D₀ P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ A B C D E F G, PlaneTerms Q e o a b A B C D E F G := by
  obtain ⟨A,aa,_⟩ := am_total w ra a
  obtain ⟨B,ab,_⟩ := am_total w ra b
  obtain ⟨C,bb,_⟩ := am_total w rb b
  obtain ⟨_,ad,_⟩ := am_total w ra A
  obtain ⟨_,be,_⟩ := am_total w rb A
  obtain ⟨_,af,_⟩ := am_total w ra C
  obtain ⟨_,bg,_⟩ := am_total w rb C
  exact ⟨A,B,C,_,_,_,_,aa,ab,bb,ad,be,af,bg⟩


theorem particle_plane_aligned (w : rw_marked Q e o f M D₀ P)
    (terms : PlaneTerms Q e o a b A B C D E F G) :
    Aligned Q e A ∧ Aligned Q e B ∧ Aligned Q e C ∧
    Aligned Q e D ∧ Aligned Q e E ∧ Aligned Q e F ∧ Aligned Q e G := by
  obtain ⟨aa,ab,bb,ad,be,af,bg⟩ := terms
  have ra := am_closed w aa (ad_axis w aa)
  have rc := am_closed w bb (ad_axis w bb)
  exact ⟨ra,am_closed w ab (ad_axis w bb),rc,am_closed w ad ra,
    am_closed w be ra,am_closed w af rc,am_closed w bg rc⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleBlendRay
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}

/-- Evaluating against the successive powers of a scalar gives
    exactly the two parity sums on the corresponding ray. -/
theorem particle_blend_ray (w : rw_marked Q e o f M D₀ P)
    (ss : am_mul Q e o s s p) (sp : am_mul Q e o s p q) :
    Blend Q e o e s p q a b c d z ↔ RayValue Q e o s a b c d z := by
  have rs := ad_axis w ss
  constructor
  · rintro ⟨_,_,k,_,r,t,ea,sb,pc,qd,ik,jl,rt⟩
    obtain ⟨v,pd,_⟩ := am_total w (am_closed w ss rs) d
    obtain ⟨h,bv⟩ := (an_group w).reversible.toProbeSum.total b v
    have ia := am_congr w ea am_one_left am_refl am_refl
    have sv := particle_reassociate w sp pd qd
    exact ⟨p,k,v,r,h,t,ss,pc,pd,(ag_rows w ia am_refl am_refl).mp ik,bv,
      particle_merge w bv sb sv jl,rt⟩
  rintro ⟨_,u,v,g,_,k,ss',tc,td,au,bv,sh,gk⟩
  have tp := am_congr w ss' ss am_refl am_refl
  obtain ⟨j,sb,_⟩ := am_total w rs b
  obtain ⟨l,sv,_⟩ := am_total w rs v
  have qd := am_compose w sp (am_move w td tp am_refl am_refl) sv
  exact ⟨a,j,u,l,g,k,am_one_left,sb,am_move w tc tp am_refl am_refl,qd,
    au,ag_distrib w bv sb sv sh,gk⟩


/-- Changing the multiplier on a blank coefficient preserves
    every representative of its output row. -/
theorem particle_blend_blank (w : rw_marked Q e o f M D₀ P)
    (ru : Aligned Q e u) (vo : am_mul Q e o v o z) : am_mul Q e o u o z :=
  am_move w (am_zero_right w ru) am_refl am_refl (am_rev ((am_zero w vo).mpr (.inr am_refl)))


theorem particle_blend_linear (w : rw_marked Q e o f M D₀ P)
    (ss : am_mul Q e o s s p) (sp : am_mul Q e o s p q)
    (ru : Aligned Q e u) (rv : Aligned Q e v) :
    Blend Q e o e s u v a b o o z ↔ RayValue Q e o s a b o o z := by
  have rp := am_closed w ss (ad_axis w ss)
  have rq := am_closed w sp rp
  refine Iff.trans ?_ (particle_blend_ray w ss sp)
  constructor
  · rintro ⟨_,_,_,_,_,_,ea,sb,uo,vo,ik,jl,rt⟩
    exact ⟨_,_,_,_,_,_,ea,sb,particle_blend_blank w rp uo,particle_blend_blank w rq vo,ik,jl,rt⟩
  rintro ⟨_,_,_,_,_,_,ea,sb,po,qo,ik,jl,rt⟩
  exact ⟨_,_,_,_,_,_,ea,sb,particle_blend_blank w ru po,particle_blend_blank w rv qo,ik,jl,rt⟩


theorem particle_blend_quadratic (w : rw_marked Q e o f M D₀ P)
    (ss : am_mul Q e o s s p) (sp : am_mul Q e o s p q) (rv : Aligned Q e v) :
    Blend Q e o e s p v a b c o z ↔ RayValue Q e o s a b c o z := by
  have rq := am_closed w sp (am_closed w ss (ad_axis w ss))
  refine Iff.trans ?_ (particle_blend_ray w ss sp)
  constructor
  · rintro ⟨_,_,_,_,_,_,ea,sb,pc,vo,ik,jl,rt⟩
    exact ⟨_,_,_,_,_,_,ea,sb,pc,particle_blend_blank w rq vo,ik,jl,rt⟩
  rintro ⟨_,_,_,_,_,_,ea,sb,pc,qo,ik,jl,rt⟩
  exact ⟨_,_,_,_,_,_,ea,sb,pc,particle_blend_blank w rv qo,ik,jl,rt⟩


theorem particle_blend_swap (w : rw_marked Q e o f M D₀ P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (blend : Blend Q e o A B C D a b c d z) : Blend Q e o a b c d A B C D z := by
  obtain ⟨_,_,_,_,_,_,aa,bb,cc,dd,ik,jl,rt⟩ := blend
  exact ⟨_,_,_,_,_,_,aq_comm w aa ra,aq_comm w bb rb,aq_comm w cc rc,aq_comm w dd rd,ik,jl,rt⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSynthesis
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop} {K : X → X → X → Prop}
variable {e o f h i j l n r t x z : X}
variable {A' B' C' D' F' : X → X → Prop}

/-- One fixed set of coefficients gives an observed section value
    for every tuple of frame terms. -/
def PlaneFit (Q : X → X → Prop) (e o : X) (F' : X → X → Prop)
    (R : X → X → X → X → X → Prop) (i j n l : X) : Prop :=
  ∀ x a b c d, R x a b c d → ∃ z, F' x z ∧ Blend Q e o a b c d i j n l z


/-- The compact columns take scalar values. All operations generating
    their span preserve this fact, so each value can act as a multiplier. -/
theorem particle_section_aligned (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sec : SectionSpan Q e o (fun _ => True) K F') (hit : F' x z) :
    Aligned Q e z := by
  refine sec (fun H => ∀ y, H x y → Aligned Q e y) ?_ ?_ ?_ ?_ z hit
  · intro y _ v hv
    obtain ⟨_,_,_,aa,ab⟩ := (hs_compact w).mp ((kc x y v).mp hv.2)
    exact am_closed w ab (am_closed w aa (ad_axis w aa))
  · rintro _ _ _ ih _ ⟨a,ha,sa⟩
    exact am_closed w sa (ih a ha)
  · rintro _ _ left right _ ⟨a,b,ha,hb,sum⟩
    exact an_sum_axis w (left a ha) (right b hb) sum
  exact fun _ _ ih eq y hy => ih y ((eq x y).mpr hy)


/-- Form the two parity sums within the compact span. When all four
    entries transform with one power, the combined section transforms
    with that power too, even if some entries or coefficients vanish. -/
theorem particle_synthesis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (R : X → X → X → X → X → Prop) (cj : rc_count Q e o h)
    (hit : ∀ x, ∃ a b c d, R x a b c d)
    (move : ∀ s x y a b c d u, am_mul Q e o s x y → R x a b c d → rpow_at Q e o s h u →
      ∃ A B C D, R y A B C D ∧ am_mul Q e o u a A ∧ am_mul Q e o u b B ∧
        am_mul Q e o u c C ∧ am_mul Q e o u d D)
    (sec1 : SectionSpan Q e o (fun _ => True) K A')
    (sec2 : SectionSpan Q e o (fun _ => True) K B')
    (sec3 : SectionSpan Q e o (fun _ => True) K C')
    (sec4 : SectionSpan Q e o (fun _ => True) K D')
    (take : ∀ x a b c d, R x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rn : Aligned Q e n) (rl : Aligned Q e l) :
    ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' h ∧
      PlaneFit Q e o F' R i j n l := by
  let F := SectionAdd Q
    (SectionAdd Q (SectionScale Q e o i A') (SectionScale Q e o n C'))
    (SectionAdd Q (SectionScale Q e o j B') (SectionScale Q e o l D'))
  have sec : SectionSpan Q e o (fun _ => True) K F := by
    intro S col scale add eq
    exact add _ _
      (add _ _ (scale i A' ri (sec1 S col scale add eq)) (scale n C' rn (sec3 S col scale add eq)))
      (add _ _ (scale j B' rj (sec2 S col scale add eq)) (scale l D' rl (sec4 S col scale add eq)))
  have fit : PlaneFit Q e o F R i j n l := by
    intro x a b c d terms
    obtain ⟨ax,bx,cx,dx⟩ := take x a b c d terms
    obtain ⟨p,ia,_⟩ := am_total w ri a
    obtain ⟨q,jb,_⟩ := am_total w rj b
    obtain ⟨u,nc,_⟩ := am_total w rn c
    obtain ⟨v,ld,_⟩ := am_total w rl d
    have add := (an_group w).reversible.toProbeSum.total
    obtain ⟨g,pu⟩ := add p u
    obtain ⟨k,qv⟩ := add q v
    obtain ⟨z,gk⟩ := add g k
    exact ⟨z,⟨g,k,⟨p,u,⟨a,ax,ia⟩,⟨c,cx,nc⟩,pu⟩,⟨q,v,⟨b,bx,jb⟩,⟨d,dx,ld⟩,qv⟩,gk⟩,
      particle_blend_swap w (particle_section_aligned w kc sec1 ax) (particle_section_aligned w kc sec2 bx)
        (particle_section_aligned w kc sec3 cx) (particle_section_aligned w kc sec4 dx)
        ⟨p,q,u,v,g,k,ia,jb,nc,ld,pu,qv,gk⟩⟩
  refine ⟨F,sec,?_,fit⟩
  intro s x y z sx fz
  obtain ⟨u,ru,pow,_⟩ := rpow_total w (ad_axis w sx) cj
  obtain ⟨a,b,c,d,terms⟩ := hit x
  obtain ⟨A,B,C,D,next,ua,ub,uc,ud⟩ := move s x y a b c d u sx terms pow
  obtain ⟨ay,by',cy,dy⟩ := take y A B C D next
  obtain ⟨v,fv,p,q,m,o',g,k,ai,bj,cn,dl,pm,qo,gk⟩ := fit x a b c d terms
  have vz := particle_section_single w kc two three sec fv fz
  have mul := am_total w ru
  obtain ⟨_,up,_⟩ := mul p
  obtain ⟨_,uq,_⟩ := mul q
  obtain ⟨_,um,_⟩ := mul m
  obtain ⟨_,uo,_⟩ := mul o'
  obtain ⟨_,ug,_⟩ := mul g
  obtain ⟨_,uk,_⟩ := mul k
  obtain ⟨_,uv,_⟩ := mul v
  exact ⟨u,_,pow,am_move w uv am_refl vz am_refl,_,_,
    ⟨_,_,⟨A,ay,raq_cross w ua (aq_comm w ai ri) up⟩,
      ⟨C,cy,raq_cross w uc (aq_comm w cn rn) um⟩,ag_distrib w pm up um ug⟩,
    ⟨_,_,⟨B,by',raq_cross w ub (aq_comm w bj rj) uq⟩,
      ⟨D,dy,raq_cross w ud (aq_comm w dl rl) uo⟩,ag_distrib w qo uq uo uk⟩,
    ag_distrib w gk ug uk uv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFitSame
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop} {F' G' : X → X → Prop}
variable {e o f a b c d r t x y z A B C D : X}

/-- Every representative of an output row remains an output of
    the section. This holds throughout the compact column span. -/
theorem particle_section_rows (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (fx : F' x y) (yz : SameRow Q y z) : F' x z := by
  refine sec (fun H => H x y → H x z) ?_ ?_ ?_ ?_ fx
  · intro t _ hy
    exact ⟨hy.1,(kc x t z).mpr ((ac_move w am_refl am_refl yz).1 ((kc x t y).mp hy.2))⟩
  · rintro _ _ _ _ ⟨u,hu,au⟩
    exact ⟨u,hu,am_move w au am_refl am_refl yz⟩
  · rintro _ _ _ _ ⟨u,v,hu,hv,uv⟩
    exact ⟨u,v,hu,hv,(ag_rows w am_refl am_refl yz).mp uv⟩
  exact fun _ _ ih eq hy => (eq x z).mp (ih ((eq x y).mpr hy))


/-- Equal coefficient rows identify the entire section graph.
    Only a common tuple at each input is needed. -/
theorem particle_fit_same (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (R : X → X → X → X → X → Prop) (hit : ∀ x, ∃ a b c d, R x a b c d)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (sec' : SectionSpan Q e o (fun _ => True) K G')
    (first : PlaneFit Q e o F' R a b c d) (second : PlaneFit Q e o G' R A B C D)
    (same : SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) :
    Equivalent F' G' := by
  intro x z
  obtain ⟨i,j,n,l,terms⟩ := hit x
  obtain ⟨u,fu,read⟩ := first x i j n l terms
  obtain ⟨v,gv,read'⟩ := second x i j n l terms
  have uv := particle_blend_same w (particle_blend_move w read same) read'
  exact ⟨fun fz => particle_section_rows w kc sec' gv
      (am_trans (am_rev uv) (particle_section_single w kc two three sec fu fz)),
    fun gz => particle_section_rows w kc sec fu
      (am_trans uv (particle_section_single w kc two three sec' gv gz))⟩


theorem particle_constant_same (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (sec' : SectionSpan Q e o (fun _ => True) K G')
    (first : ∀ x z, F' x z → SameRow Q a z)
    (second : ∀ x z, G' x z → SameRow Q b z) (same : SameRow Q a b) :
    Equivalent F' G' := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨_,three⟩ := add r e
  intro x z
  obtain ⟨u,fu⟩ := (particle_span w kc two three sec x).1
  obtain ⟨v,gv⟩ := (particle_span w kc two three sec' x).1
  exact ⟨fun fz => particle_section_rows w kc sec' gv
      (am_trans (am_rev (second x v gv)) (am_trans (am_rev same) (first x z fz))),
    fun gz => particle_section_rows w kc sec fu
      (am_trans (am_rev (first x u fu)) (am_trans same (second x z gz)))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFrame
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d s u v x y : X}

/-- Multiplying a point by a scalar multiplies both frame readings. -/
theorem particle_frame_scale (w : rw_marked Q e o f M D₀ P)
    (point : FramePoint Q e o f x a b)
    (su : am_mul Q e o s a u) (sv : am_mul Q e o s b v) (sx : am_mul Q e o s x y) :
    FramePoint Q e o f y u v := by
  obtain ⟨ra,rb,t,bf,at'⟩ := point
  obtain ⟨z,st,_⟩ := am_total w (ad_axis w sx) t
  exact ⟨am_closed w su ra,am_closed w sv rb,z,am_compose w sv bf st,ag_distrib w at' su st sx⟩


/-- The returned frame spans every point. The coordinate description
    contains both frame elements and survives scaling and addition. -/
theorem particle_frame_at (w : rw_marked Q e o f M D₀ P) (x : X) :
    ∃ a b, FramePoint Q e o f x a b := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  refine raq_span w (fun z => ∃ a b, FramePoint Q e o f z a b)
    ⟨e,o,am_unit,am_null w,o,am_zero_left,(zero e).2⟩
    ⟨o,e,am_null w,am_unit,f,am_one_left,(zero f).1⟩ ?_ ?_ x
  · rintro s t z st ⟨a,b,point⟩
    obtain ⟨u,sa,_⟩ := am_total w (ad_axis w st) a
    obtain ⟨v,sb,_⟩ := am_total w (ad_axis w st) b
    exact ⟨u,v,particle_frame_scale w point sa sb st⟩
  rintro t y z ty ⟨a,b,ra,rb,p,bf,ap⟩ ⟨c,d,rc,rd,q,df,cq⟩
  obtain ⟨u,ac⟩ := law.reversible.toProbeSum.total a c
  obtain ⟨v,bd⟩ := law.reversible.toProbeSum.total b d
  have rv := an_sum_axis w rb rd bd
  obtain ⟨r,vf,_⟩ := am_total w rv f
  exact ⟨u,v,an_sum_axis w ra rc ac,rv,r,vf,
    raq_medial w ap cq ac (ad_right w law bd bf df vf) ty⟩


/-- Every aligned coordinate pair occurs. -/
theorem particle_frame_make (w : rw_marked Q e o f M D₀ P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ x, FramePoint Q e o f x a b := by
  obtain ⟨t,bf,_⟩ := am_total w rb f
  obtain ⟨x,ax⟩ := (an_group w).reversible.toProbeSum.total a t
  exact ⟨x,ra,rb,t,bf,ax⟩


/-- Pairing with the two frame elements determines both rows. -/
theorem particle_frame_unique (w : rw_marked Q e o f M D₀ P)
    (p : FramePoint Q e o f x a b) (q : FramePoint Q e o f x c d) :
    SameRow Q a c ∧ SameRow Q b d := by
  obtain ⟨ra,_,_,bf,ax⟩ := p
  obtain ⟨rc,_,_,df,cx⟩ := q
  obtain ⟨xe,xf⟩ := ap_coordinates w ax bf ra
  obtain ⟨ye,yf⟩ := ap_coordinates w cx df rc
  exact ⟨ap_unique w xe ye,ap_unique w xf yf⟩


/-- A fixed second point gives a linear pairing on the entire frame. -/
theorem particle_frame_pair (w : rw_marked Q e o f M D₀ P) (y : X) :
    ∃ u v, Aligned Q e u ∧ Aligned Q e v ∧
    ∀ x a b i j z, FramePoint Q e o f x a b →
      am_mul Q e o a u i → am_mul Q e o b v j → IntrinsicSum Q i j z → ap_value Q e o x y z := by
  obtain ⟨c,d,rc,rd,_,df,cy⟩ := particle_frame_at w y
  obtain ⟨u,ru,cu,_,_⟩ := am_star_total w rc
  obtain ⟨v,rv,dv,_,_⟩ := am_star_total w rd
  refine ⟨u,v,ru,rv,?_⟩
  rintro x a b i j z ⟨_,_,_,bf,ax⟩ au bv ij
  exact ap_formula w ax bf cy df cu dv au bv ij


/-- Conversely every pair of aligned coefficients comes from one
    second point, common to all arguments of the pairing. -/
theorem particle_frame_dual (w : rw_marked Q e o f M D₀ P)
    (ru : Aligned Q e u) (rv : Aligned Q e v) :
    ∃ y, ∀ x a b i j z, FramePoint Q e o f x a b →
      am_mul Q e o a u i → am_mul Q e o b v j → IntrinsicSum Q i j z → ap_value Q e o x y z := by
  obtain ⟨c,rc,_,cu,_⟩ := am_star_total w ru
  obtain ⟨d,rd,_,dv,_⟩ := am_star_total w rv
  obtain ⟨y,_,_,_,df,cy⟩ := particle_frame_make w rc rd
  refine ⟨y,?_⟩
  rintro x a b i j z ⟨_,_,_,bf,ax⟩ au bv ij
  exact ap_formula w ax bf cy df cu dv au bv ij

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleBinomial
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}

/-- Group the square into H + J and twice the mixed term I.
    Multiplying by x + y gives the two cubic pairs A + 3C
    and 3B + D. The expansion requires no division. -/
theorem particle_binomial_parity (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sum : IntrinsicSum Q x y z) (zz : am_mul Q e o z z p) (zzz : am_mul Q e o z p q)
    (xx : am_mul Q e o x x H) (xy : am_mul Q e o x y I) (yy : am_mul Q e o y y J)
    (ri : am_mul Q e o r I R)
    (xh : am_mul Q e o x H A) (yh : am_mul Q e o y H B)
    (xj : am_mul Q e o x J C) (yj : am_mul Q e o y J D)
    (tb : am_mul Q e o t B U) (tc : am_mul Q e o t C V) :
    ∃ s u v, IntrinsicSum Q H J s ∧ IntrinsicSum Q s R p ∧
      IntrinsicSum Q A V u ∧ IntrinsicSum Q U D v ∧ IntrinsicSum Q u v q := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have rx := ad_axis w xx
  have ry := ad_axis w yy
  have rr := ad_axis w ri
  have yx := aq_comm w xy ry
  obtain ⟨_,xz,_⟩ := am_total w rx z
  obtain ⟨_,yz,_⟩ := am_total w ry z
  obtain ⟨s,hj⟩ := add H J
  have sp := raq_medial w (ag_distrib w sum xx xy xz) (an_swap w (ag_distrib w sum yx yy yz))
    hj ((ri_double w two).mp ri) (ad_right w law sum xz yz zz)
  -- xI = yH and yI = xJ put the repeated products on the opposite sides.
  obtain ⟨b,rb,_⟩ := am_total w rr B
  obtain ⟨c,rc,_⟩ := am_total w rr C
  have xr := raq_cross w ri (raq_cross w yx xx yh) rb
  have yr := raq_cross w ri (raq_cross w xy yy xj) rc
  obtain ⟨l,xs,_⟩ := am_total w rx s
  obtain ⟨m,ys,_⟩ := am_total w ry s
  obtain ⟨_,xp,_⟩ := am_total w rx p
  obtain ⟨_,yp,_⟩ := am_total w ry p
  obtain ⟨u,lc⟩ := add l c
  obtain ⟨v,bm⟩ := add b m
  have av := az_rotate w (ag_distrib w hj xh xj xs)
    (ad_right w law (an_swap w three) am_one_left rc tc) lc
  have ud := particle_regroup w (ad_right w law three rb am_one_left tb)
    (ag_distrib w hj yh yj ys) bm
  exact ⟨s,u,v,hj,sp,av,ud,raq_medial w (ag_distrib w sp xs xr xp)
    (an_swap w (ag_distrib w sp ys yr yp)) lc bm (ad_right w law sum xp yp zzz)⟩


/-- The first three powers of the recovered pairing use the two,
    three and four plane terms respectively. The middle factors
    arise from the repeated products in the two parity sums. -/
theorem particle_binomial (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (left : PlaneTerms Q e o a b A B C D E F G)
    (right : PlaneTerms Q e o u v H I J N R S T)
    (au : am_mul Q e o a u x) (bv : am_mul Q e o b v y) (sum : IntrinsicSum Q x y z)
    (zz : am_mul Q e o z z p) (zzz : am_mul Q e o z p q)
    (rj : am_mul Q e o r I i) (tl : am_mul Q e o t R j) (tm : am_mul Q e o t S k) :
    Blend Q e o a b o o u v o o z ∧ Blend Q e o A B C o H i J o p ∧
      Blend Q e o D E F G N j k T q := by
  obtain ⟨aa,ab,bb,aA,bA,aC,bC⟩ := left
  obtain ⟨uu,uv,vv,uH,vH,uJ,vJ⟩ := right
  obtain ⟨X₁,ah,_⟩ := am_total w (am_closed w aa (ad_axis w aa)) H
  obtain ⟨X₂,bi,_⟩ := am_total w (am_closed w ab (ad_axis w bb)) I
  obtain ⟨X₃,cj,_⟩ := am_total w (am_closed w bb (ad_axis w bb)) J
  obtain ⟨Y₂,bi',_⟩ := am_total w (ad_axis w bi) i
  have xx := aq_quad w aa uu au au ah
  have xy := aq_quad w ab uv au bv bi
  have yy := aq_quad w bb vv bv bv cj
  obtain ⟨_,dn,_⟩ := am_total w (am_closed w aA (ad_axis w ah)) N
  obtain ⟨_,er,_⟩ := am_total w (am_closed w bA (ad_axis w ah)) R
  obtain ⟨_,fs,_⟩ := am_total w (am_closed w aC (ad_axis w cj)) S
  obtain ⟨_,gt,_⟩ := am_total w (am_closed w bC (ad_axis w cj)) T
  obtain ⟨_,ej,_⟩ := am_total w (ad_axis w er) j
  obtain ⟨_,fk,_⟩ := am_total w (ad_axis w fs) k
  obtain ⟨s,l,h,xx',sp,av,ud,lh⟩ := particle_binomial_parity w two three sum zz zzz
    xx xy yy (raq_cross w bi rj bi')
    (aq_quad w aA uH au ah dn) (aq_quad w bA vH bv ah er)
    (aq_quad w aC uJ au cj fs) (aq_quad w bC vJ bv cj gt)
    (raq_cross w er tl ej) (raq_cross w fs tm fk)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨⟨x,y,o,o,x,y,au,bv,am_zero_left,am_zero_left,(zero x).2,(zero y).2,sum⟩,
    ⟨X₁,Y₂,X₃,o,s,Y₂,ah,bi',cj,am_zero_left,xx',(zero Y₂).2,sp⟩,
    ⟨_,_,_,_,l,h,dn,ej,fk,gt,av,ud,lh⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePlaneColumn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- Four coefficient rows along each ray, expressed on a single
    common frame. Each column in a row is tested on all inputs. -/
def PlaneExpansion (Q : X → X → Prop) (e o f : X) (F' : X → X → Prop)
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : X) : Prop :=
  ∀ x a b A B C D E F G, FramePoint Q e o f x a b → PlaneTerms Q e o a b A B C D E F G →
    ∃ Y Z W, Blend Q e o a b o o v₁ v₂ o o Y ∧ Blend Q e o A B C o v₃ v₄ v₅ o Z ∧
      Blend Q e o D E F G v₆ v₇ v₈ v₉ W ∧ RayLaw Q e o F' x v₀ Y Z W


def PlaneCoefficients (Q : X → X → Prop) (e : X) (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : X) : Prop :=
  Aligned Q e v₀ ∧ Aligned Q e v₁ ∧ Aligned Q e v₂ ∧ Aligned Q e v₃ ∧ Aligned Q e v₄ ∧
  Aligned Q e v₅ ∧ Aligned Q e v₆ ∧ Aligned Q e v₇ ∧ Aligned Q e v₈ ∧ Aligned Q e v₉


/-- Recover ten scalar rows common to the whole column by
    expanding the two entries of its actual pairing. -/
theorem particle_plane_column (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (y : X) :
    ∃ v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉, PlaneCoefficients Q e v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ ∧
      PlaneExpansion Q e o f (fun x z => K x y z) v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ := by
  have rr := an_sum_axis w am_unit am_unit two
  have rt := an_sum_axis w rr am_unit three
  obtain ⟨u,v,ru,rv,pair⟩ := particle_frame_pair w y
  obtain ⟨H,I,J,N,R,S,T,right⟩ := particle_plane_terms w ru rv
  obtain ⟨rh,ri,rj,rn,rR,rs,rT⟩ := particle_plane_aligned w right
  obtain ⟨i,rI,_⟩ := am_total w rr I
  obtain ⟨j,tR,_⟩ := am_total w rt R
  obtain ⟨k,tS,_⟩ := am_total w rt S
  obtain ⟨_,tu,_⟩ := am_total w rt u
  obtain ⟨_,tv,_⟩ := am_total w rt v
  obtain ⟨_,th,_⟩ := am_total w rt H
  obtain ⟨_,ti,_⟩ := am_total w rt i
  obtain ⟨_,tj,_⟩ := am_total w rt J
  refine ⟨e,_,_,_,_,_,N,j,k,T,⟨am_unit,am_closed w tu ru,am_closed w tv rv,
    am_closed w th rh,am_closed w ti (am_closed w rI ri),am_closed w tj rj,
    rn,am_closed w tR rR,am_closed w tS rs,rT⟩,?_⟩
  intro x a b A B C D E F G point left
  obtain ⟨m,au,_⟩ := am_total w point.1 u
  obtain ⟨n,bv,_⟩ := am_total w point.2.1 v
  obtain ⟨z,sum⟩ := (an_group w).reversible.toProbeSum.total m n
  have rz := an_sum_axis w (am_closed w au ru) (am_closed w bv rv) sum
  obtain ⟨p,zz,_⟩ := am_total w rz z
  obtain ⟨_,zzz,_⟩ := am_total w rz p
  obtain ⟨_,tz,_⟩ := am_total w rt z
  obtain ⟨_,tp,_⟩ := am_total w rt p
  obtain ⟨lin,quad,cube⟩ := particle_binomial w two three left right au bv sum zz zzz rI tR tS
  have to' := am_zero_right w rt
  exact ⟨_,_,_,particle_blend_scale w lin tu tv to' to' tz,
    particle_blend_scale w quad th ti tj to' tp,cube,
    particle_column_law w kc two three (pair _ _ _ _ _ _ point au bv sum) zz zzz tz tp⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePlaneSpan
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- An expansion belongs to the section itself. A sum or a
    rescaling keeps the same coefficients at every point of the
    frame, including the axes and the origin. -/
theorem particle_plane_span (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F') :
    ∃ v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉, PlaneCoefficients Q e v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ ∧
      PlaneExpansion Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ := by
  have add := (an_group w).reversible.toProbeSum.total
  refine sec (fun H => ∃ v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉, PlaneCoefficients Q e v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ ∧
    PlaneExpansion Q e o f H v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉) ?_ ?_ ?_ ?_
  · intro y _
    obtain ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,axis,exp⟩ := particle_plane_column w kc two three y
    refine ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,axis,?_⟩
    intro x a b A B C D E F G point terms
    obtain ⟨_,_,_,lin,quad,cube,ray⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
    exact ⟨_,_,_,lin,quad,cube,fun s u z sx hit => ray s u z sx hit.2⟩
  · rintro l H' rl ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,r₈,r₉⟩,exp⟩
    obtain ⟨_,m₀,_⟩ := am_total w rl v₀
    obtain ⟨_,m₁,_⟩ := am_total w rl v₁
    obtain ⟨_,m₂,_⟩ := am_total w rl v₂
    obtain ⟨_,m₃,_⟩ := am_total w rl v₃
    obtain ⟨_,m₄,_⟩ := am_total w rl v₄
    obtain ⟨_,m₅,_⟩ := am_total w rl v₅
    obtain ⟨_,m₆,_⟩ := am_total w rl v₆
    obtain ⟨_,m₇,_⟩ := am_total w rl v₇
    obtain ⟨_,m₈,_⟩ := am_total w rl v₈
    obtain ⟨_,m₉,_⟩ := am_total w rl v₉
    refine ⟨_,_,_,_,_,_,_,_,_,_,⟨am_closed w m₀ r₀,
      am_closed w m₁ r₁,
      am_closed w m₂ r₂,
      am_closed w m₃ r₃,
      am_closed w m₄ r₄,
      am_closed w m₅ r₅,
      am_closed w m₆ r₆,
      am_closed w m₇ r₇,
      am_closed w m₈ r₈,
      am_closed w m₉ r₉⟩,?_⟩
    intro x a b A B C D E F G point terms
    obtain ⟨Y,Z,W,lin,quad,cube,ray⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
    obtain ⟨_,ly,_⟩ := am_total w rl Y
    obtain ⟨_,lz,_⟩ := am_total w rl Z
    obtain ⟨_,lw,_⟩ := am_total w rl W
    have lo := am_zero_right w rl
    refine ⟨_,_,_,particle_blend_scale w lin m₁ m₂ lo lo ly,
      particle_blend_scale w quad m₃ m₄ m₅ lo lz,particle_blend_scale w cube m₆ m₇ m₈ m₉ lw,?_⟩
    rintro _ _ _ sx ⟨_,hit,val⟩
    exact particle_ray_scale w (ray _ _ _ sx hit) m₀ ly lz lw val
  · rintro H' I' ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,r₈,r₉⟩,exp⟩
      ⟨u₀,u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈,u₉,⟨s₀,s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈,s₉⟩,exp'⟩
    obtain ⟨_,m₀⟩ := add v₀ u₀
    obtain ⟨_,m₁⟩ := add v₁ u₁
    obtain ⟨_,m₂⟩ := add v₂ u₂
    obtain ⟨_,m₃⟩ := add v₃ u₃
    obtain ⟨_,m₄⟩ := add v₄ u₄
    obtain ⟨_,m₅⟩ := add v₅ u₅
    obtain ⟨_,m₆⟩ := add v₆ u₆
    obtain ⟨_,m₇⟩ := add v₇ u₇
    obtain ⟨_,m₈⟩ := add v₈ u₈
    obtain ⟨_,m₉⟩ := add v₉ u₉
    refine ⟨_,_,_,_,_,_,_,_,_,_,⟨an_sum_axis w r₀ s₀ m₀,
      an_sum_axis w r₁ s₁ m₁,
      an_sum_axis w r₂ s₂ m₂,
      an_sum_axis w r₃ s₃ m₃,
      an_sum_axis w r₄ s₄ m₄,
      an_sum_axis w r₅ s₅ m₅,
      an_sum_axis w r₆ s₆ m₆,
      an_sum_axis w r₇ s₇ m₇,
      an_sum_axis w r₈ s₈ m₈,
      an_sum_axis w r₉ s₉ m₉⟩,?_⟩
    intro x a b A B C D E F G point terms
    obtain ⟨Y,Z,W,lin,quad,cube,ray⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
    obtain ⟨Y',Z',W',lin',quad',cube',ray'⟩ := exp' _ _ _ _ _ _ _ _ _ _ point terms
    obtain ⟨_,yy⟩ := add Y Y'
    obtain ⟨_,zz⟩ := add Z Z'
    obtain ⟨_,ww⟩ := add W W'
    have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
    refine ⟨_,_,_,particle_blend_add w lin lin' m₁ m₂ oo oo yy,
      particle_blend_add w quad quad' m₃ m₄ m₅ oo zz,particle_blend_add w cube cube' m₆ m₇ m₈ m₉ ww,?_⟩
    rintro _ _ _ sx ⟨_,_,hit,hit',val⟩
    exact particle_ray_add w (ray _ _ _ sx hit) (ray' _ _ _ sx hit') m₀ yy zz ww val
  rintro H' I' ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,axis,exp⟩ eq
  refine ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,axis,?_⟩
  intro x a b A B C D E F G point terms
  obtain ⟨_,_,_,lin,quad,cube,ray⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
  exact ⟨_,_,_,lin,quad,cube,fun s y z sx hit => ray _ _ _ sx ((eq y z).mpr hit)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePure
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- A section with a single scaling order has just one possible
    coefficient on each ray. The argument includes a blank output. -/
theorem particle_pure_coeff (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F') (hit : F' x z) (law : RayLaw Q e o F' x a b c d) :
    (SectionPower Q e o F' o → SameRow Q a z) ∧
    (SectionPower Q e o F' e → SameRow Q b z) ∧
    (SectionPower Q e o F' r → SameRow Q c z) ∧
    (SectionPower Q e o F' t → SameRow Q d z) := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have read : ∀ j s y v u, SectionPower Q e o F' j → am_mul Q e o s x y →
      F' y v → rpow_at Q e o s j u → am_mul Q e o u z v := by
    intro j s y v u power sx fy su
    obtain ⟨_,_,sw,wz,fy'⟩ := power s x y z sx hit
    exact am_move w wz (rpow_unique w sw su) am_refl (particle_section_single w kc two three sec fy' fy)
  refine ⟨?_,?_,?_,?_⟩
  · intro power
    have ray : RayLaw Q e o F' x z o o o := by
      intro s y v sx fy
      have rs := ad_axis w sx
      obtain ⟨_,ss,_⟩ := am_total w rs s
      have zo := am_zero_right w (am_closed w ss rs)
      have zv := am_congr w am_one_left (read _ _ _ _ _ power sx fy (rpow_zero rs)) am_refl am_refl
      exact ⟨_,o,o,z,o,o,ss,zo,zo,(zero z).2,(zero o).1,am_zero_right w rs,
        (rc_add_zero w am_refl).mpr zv⟩
    exact (particle_law_unique w kc two three sec law ray).1
  · intro power
    have ray : RayLaw Q e o F' x o z o o := by
      intro s y v sx fy
      have rs := ad_axis w sx
      obtain ⟨_,ss,_⟩ := am_total w rs s
      have zo := am_zero_right w (am_closed w ss rs)
      exact ⟨_,o,o,o,z,v,ss,zo,zo,(zero o).1,(zero z).2,
        read _ _ _ _ _ power sx fy (rpow_one w rs),(zero v).1⟩
    exact (particle_law_unique w kc two three sec law ray).2.1
  · intro power
    have ray : RayLaw Q e o F' x o o z o := by
      intro s y v sx fy
      have rs := ad_axis w sx
      obtain ⟨_,ss,_⟩ := am_total w rs s
      have sz := read _ _ _ _ _ power sx fy (rpow_succ (rpow_one w rs) two ss)
      exact ⟨_,v,o,v,o,o,ss,sz,am_zero_right w (am_closed w ss rs),
        (zero v).1,(zero o).1,am_zero_right w rs,(zero v).2⟩
    exact (particle_law_unique w kc two three sec law ray).2.2.1
  intro power
  have ray : RayLaw Q e o F' x o o o z := by
    intro s y v sx fy
    have rs := ad_axis w sx
    obtain ⟨p,ss,_⟩ := am_total w rs s
    obtain ⟨_,sp,_⟩ := am_total w rs p
    obtain ⟨j,pz,_⟩ := am_total w (am_closed w ss rs) z
    have sz := read _ _ _ _ _ power sx fy (rpow_succ (rpow_succ (rpow_one w rs) two ss) three sp)
    exact ⟨p,o,j,o,j,v,ss,am_zero_right w (am_closed w ss rs),pz,
      (zero o).1,(zero j).1,particle_reassociate w sp pz sz,(zero v).1⟩
  exact (particle_law_unique w kc two three sec law ray).2.2.2


theorem particle_blend_weights (w : rw_marked Q e o f M D₀ P)
    (read : Blend Q e o a b c d I J N W y)
    (aa : SameRow Q a A) (bb : SameRow Q b B) (cc : SameRow Q c C) (dd : SameRow Q d D)
    (yz : SameRow Q y z) : Blend Q e o A B C D I J N W z := by
  obtain ⟨_,_,_,_,_,_,ai,bj,cn,dw,ik,jl,mn⟩ := read
  exact ⟨_,_,_,_,_,_,am_move w ai aa am_refl am_refl,am_move w bj bb am_refl am_refl,
    am_move w cn cc am_refl am_refl,am_move w dw dd am_refl am_refl,ik,jl,
    (ag_rows w am_refl am_refl yz).mp mn⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleParts
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}

/-- Test that the proposed four sections give the direct
    coefficients of the original section on every scalar ray.
    The test itself does not impose a transformation law. -/
def RayParts (Q : X → X → Prop) (e o : X) (F' A' B' C' D' : X → X → Prop) : Prop :=
  ∀ x a b c d, RayLaw Q e o F' x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d


/-- Evaluate all four components at a single point. The components
    recover the original section, including every representative. -/
theorem particle_parts_sum (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (aa : SectionSpan Q e o (fun _ => True) K A') (bb : SectionSpan Q e o (fun _ => True) K B')
    (cc : SectionSpan Q e o (fun _ => True) K C') (dd : SectionSpan Q e o (fun _ => True) K D')
    (parts : RayParts Q e o F' A' B' C' D') :
    Equivalent F' (SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D')) := by
  have combined : SectionSpan Q e o (fun _ => True) K (SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D')) :=
    fun _ col mul add eq =>
      add _ _ (add _ _ (aa _ col mul add eq) (cc _ col mul add eq))
        (add _ _ (bb _ col mul add eq) (dd _ col mul add eq))
  intro x z
  obtain ⟨⟨v,fv⟩,a,b,c,d,ray⟩ := particle_span w kc two three sec x
  obtain ⟨ax,bx,cx,dx⟩ := parts x a b c d ray
  obtain ⟨_,_,_,_,g,h,ea,eb,ec,ed,ac,bd,gh⟩ :=
    (particle_blend_ray w am_one_left am_one_left).mpr (ray e x v am_one_left fv)
  have move : ∀ {u y}, am_mul Q e o e u y → SameRow Q y u :=
    fun mul => am_congr w mul am_one_left am_refl am_refl
  have hit : SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D') x v :=
    ⟨g,h,⟨a,c,ax,cx,(ag_rows w (move ea) (move ec) am_refl).mp ac⟩,
      ⟨b,d,bx,dx,(ag_rows w (move eb) (move ed) am_refl).mp bd⟩,gh⟩
  exact ⟨fun fz => particle_section_rows w kc combined hit (particle_section_single w kc two three sec fv fz),
    fun out => particle_section_rows w kc sec fv (particle_section_single w kc two three combined hit out)⟩


/-- The coefficient graphs are unique among sections. -/
theorem particle_parts_unique (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (aa : SectionSpan Q e o (fun _ => True) K A') (bb : SectionSpan Q e o (fun _ => True) K B')
    (cc : SectionSpan Q e o (fun _ => True) K C') (dd : SectionSpan Q e o (fun _ => True) K D')
    (gg : SectionSpan Q e o (fun _ => True) K G') (hh : SectionSpan Q e o (fun _ => True) K H')
    (ii : SectionSpan Q e o (fun _ => True) K I') (jj : SectionSpan Q e o (fun _ => True) K J')
    (first : RayParts Q e o F' A' B' C' D') (other : RayParts Q e o F' G' H' I' J') :
    Equivalent A' G' ∧ Equivalent B' H' ∧ Equivalent C' I' ∧ Equivalent D' J' := by
  have agree : ∀ {U V : X → X → Prop} {x y z}, SectionSpan Q e o (fun _ => True) K U →
      SectionSpan Q e o (fun _ => True) K V → U x y → V x y → (U x z ↔ V x z) :=
    fun u v uy vy =>
      ⟨fun uz => particle_section_rows w kc v vy (particle_section_single w kc two three u uy uz),
        fun vz => particle_section_rows w kc u uy (particle_section_single w kc two three v vy vz)⟩
  have atX : ∀ x z, (A' x z ↔ G' x z) ∧ (B' x z ↔ H' x z) ∧
      (C' x z ↔ I' x z) ∧ (D' x z ↔ J' x z) := by
    intro x z
    obtain ⟨_,_,_,_,ray⟩ := (particle_span w kc two three sec x).2
    obtain ⟨a,b,c,d⟩ := first _ _ _ _ _ ray
    obtain ⟨g,h,i,j⟩ := other _ _ _ _ _ ray
    exact ⟨agree aa gg a g,agree bb hh b h,agree cc ii c i,agree dd jj d j⟩
  exact ⟨fun x z => (atX x z).1,fun x z => (atX x z).2.1,
    fun x z => (atX x z).2.2.1,fun x z => (atX x z).2.2.2⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePartsJoin
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}

/-- There is no compatibility condition left between the four
    orders. Any four sections having the respective scaling laws
    occur as the ray coefficients of their sum. -/
theorem particle_parts_join (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (aa : SectionSpan Q e o (fun _ => True) K A') (bb : SectionSpan Q e o (fun _ => True) K B')
    (cc : SectionSpan Q e o (fun _ => True) K C') (dd : SectionSpan Q e o (fun _ => True) K D')
    (pa : SectionPower Q e o A' o) (pb : SectionPower Q e o B' e)
    (pc : SectionPower Q e o C' r) (pd : SectionPower Q e o D' t) :
    ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ RayParts Q e o F' A' B' C' D' := by
  let F' := SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D')
  have sec : SectionSpan Q e o (fun _ => True) K F' :=
    fun _ col mul add eq =>
      add _ _ (add _ _ (aa _ col mul add eq) (cc _ col mul add eq))
        (add _ _ (bb _ col mul add eq) (dd _ col mul add eq))
  refine ⟨F',sec,?_⟩
  intro x a b c d ray
  obtain ⟨A,ax⟩ := (particle_span w kc two three aa x).1
  obtain ⟨B,bx⟩ := (particle_span w kc two three bb x).1
  obtain ⟨C,cx⟩ := (particle_span w kc two three cc x).1
  obtain ⟨D,dx⟩ := (particle_span w kc two three dd x).1
  have actual : RayLaw Q e o F' x A B C D := by
    intro s y z sx output
    have rs := ad_axis w sx
    obtain ⟨p,ss,_⟩ := am_total w rs s
    obtain ⟨q,sp,_⟩ := am_total w rs p
    have rise : ∀ {H : X → X → Prop} {j v u}, SectionPower Q e o H j → H x v →
        rpow_at Q e o s j u → ∃ z, H y z ∧ am_mul Q e o u v z := by
      intro H j v u power hv su
      obtain ⟨_,_,st,tv,hy⟩ := power _ _ _ _ sx hv
      exact ⟨_,hy,am_move w tv (rpow_unique w st su) am_refl am_refl⟩
    have sq := rpow_succ (rpow_one w rs) two ss
    obtain ⟨i,ay,ea⟩ := rise pa ax (rpow_zero rs)
    obtain ⟨j,by',sb⟩ := rise pb bx (rpow_one w rs)
    obtain ⟨n,cy,pc'⟩ := rise pc cx sq
    obtain ⟨m,dy,qd⟩ := rise pd dx (rpow_succ sq three sp)
    have add := (an_group w).reversible.toProbeSum.total
    obtain ⟨g,ic⟩ := add i n
    obtain ⟨h,jd⟩ := add j m
    obtain ⟨v,gh⟩ := add g h
    have hit : F' y v := ⟨g,h,⟨i,n,ay,cy,ic⟩,⟨j,m,by',dy,jd⟩,gh⟩
    have vz := particle_section_single w kc two three sec hit output
    exact (particle_blend_ray w ss sp).mp
      ⟨i,j,n,m,g,h,ea,sb,pc',qd,ic,jd,(ag_rows w am_refl am_refl vz).mp gh⟩
  obtain ⟨av,bv,cv,dv⟩ := particle_law_unique w kc two three sec actual ray
  exact ⟨particle_section_rows w kc aa ax av,particle_section_rows w kc bb bx bv,
    particle_section_rows w kc cc cx cv,particle_section_rows w kc dd dx dv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDirectSum
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The compact column span splits uniquely into the four
    scaling orders and the four summands vary independently. -/
theorem particle_direct_sum (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    (∀ F', SectionSpan Q e o (fun _ => True) K F' →
      ∃ A' B' C' D', SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
        SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
        SectionPower Q e o A' o ∧ SectionPower Q e o B' e ∧
        SectionPower Q e o C' r ∧ SectionPower Q e o D' t ∧ RayParts Q e o F' A' B' C' D' ∧
        Equivalent F' (SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D')) ∧
        ∀ G' H' I' J', SectionSpan Q e o (fun _ => True) K G' → SectionSpan Q e o (fun _ => True) K H' →
          SectionSpan Q e o (fun _ => True) K I' → SectionSpan Q e o (fun _ => True) K J' → RayParts Q e o F' G' H' I' J' →
            Equivalent A' G' ∧ Equivalent B' H' ∧ Equivalent C' I' ∧ Equivalent D' J') ∧
    ∀ A' B' C' D', SectionSpan Q e o (fun _ => True) K A' → SectionSpan Q e o (fun _ => True) K B' →
      SectionSpan Q e o (fun _ => True) K C' → SectionSpan Q e o (fun _ => True) K D' →
      SectionPower Q e o A' o → SectionPower Q e o B' e →
      SectionPower Q e o C' r → SectionPower Q e o D' t →
        ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ RayParts Q e o F' A' B' C' D' := by
  refine ⟨?_,fun _ _ _ _ => particle_parts_join w kc two three⟩
  intro F' sec
  obtain ⟨_,turn⟩ := turn_exists w
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,take,_⟩ :=
    particle_components w kc two three sec turn
  refine ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,take,
    particle_parts_sum w kc two three sec aa bb cc dd take,?_⟩
  intro G' H' I' J' gg hh ii jj other
  exact particle_parts_unique w kc two three sec aa bb cc dd gg hh ii jj take other

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFamily
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop} {e o f i n p s : X}

/-- Two opposite members of a family separate the even and odd
    responses at their common square. The same two sections work
    for every tuple reported by the relation. -/
theorem particle_family_pair (w : rw_marked Q e o f M D₀ P)
    (R : X → X → X → X → X → Prop)
    (family : ∀ s, Aligned Q e s → ∃ F, SectionSpan Q e o (fun _ => True) K F ∧
      ∀ x a b c d, R x a b c d → ∃ z, F x z ∧ RayValue Q e o s a b c d z)
    (sp : IntrinsicSum Q s p o) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s n) :
    ∃ G H, SectionSpan Q e o (fun _ => True) K G ∧ SectionSpan Q e o (fun _ => True) K H ∧
      ∀ x a b c d, R x a b c d →
        ∃ g h k l, G x g ∧ H x h ∧ am_mul Q e o n c k ∧ am_mul Q e o n d l ∧
          IntrinsicSum Q a k g ∧ IntrinsicSum Q b l h := by
  have rs := ad_axis w ss
  obtain ⟨U,left,atS⟩ := family s rs
  obtain ⟨V,right,atP⟩ := family p (az_diff_axis w rs (am_null w) sp)
  obtain ⟨G,H,gg,hh,split⟩ := particle_bisect w sp rs ns left right
  refine ⟨G,H,gg,hh,?_⟩
  intro x a b c d hit
  obtain ⟨y,uy,sy⟩ := atS x a b c d hit
  obtain ⟨z,vz,pz⟩ := atP x a b c d hit
  obtain ⟨k,l,g,h,_,_,nc,nd,ak,bl,sh,ph,gy,gz⟩ := particle_ray_factor w sp ss sy pz
  obtain ⟨gx,hx⟩ := split x g h _ _ y z uy vz sh ph gy gz
  exact ⟨g,h,k,l,gx,hx,nc,nd,ak,bl⟩


/-- If each scalar evaluation of a cubic family occurs in the
    section span, every coefficient is realized there as a section.
    Only the unit, a quarter turn and their opposites are needed. -/
theorem particle_family (w : rw_marked Q e o f M D₀ P) (hi : Turn Q e o i)
    (R : X → X → X → X → X → Prop)
    (family : ∀ s, Aligned Q e s → ∃ F, SectionSpan Q e o (fun _ => True) K F ∧
      ∀ x a b c d, R x a b c d → ∃ z, F x z ∧ RayValue Q e o s a b c d z) :
    ∃ A' B' C' D' : X → X → Prop,
      SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
      ∀ x a b c d, R x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d := by
  obtain ⟨n,en,ii⟩ := hi
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  have ni : ¬ SameRow Q i o := fun io =>
    am_one_live w ((am_zero w (an_square_inverse w en ii ip)).mpr (.inl io))
  obtain ⟨G,H,gg,hh,plus⟩ := particle_family_pair w R family en (am_one_live w) am_one_left
  obtain ⟨U,V,uu,vv,minus⟩ := particle_family_pair w R family ip ni ii
  obtain ⟨A',C',aa,cc,even⟩ := particle_bisect w en am_unit (am_one_live w) gg uu
  obtain ⟨B',D',bb,dd,odd⟩ := particle_bisect w en am_unit (am_one_live w) hh vv
  refine ⟨A',B',C',D',aa,bb,cc,dd,?_⟩
  intro x a b c d hit
  obtain ⟨g,h,_,_,gx,hx,ec,ed,ac,bd⟩ := plus x a b c d hit
  obtain ⟨u,v,_,_,ux,vx,nc,nd,ac',bd'⟩ := minus x a b c d hit
  obtain ⟨ax,cx⟩ := even x a c _ _ g u gx ux ec nc ac ac'
  obtain ⟨bx,dx⟩ := odd x b d _ _ h v hx vx ed nd bd bd'
  exact ⟨ax,bx,cx,dx⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleBlocks
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b h k r s t x y A B C D E F G : X}

/-- Store the two frame coordinates in the first two places. -/
def BlockOne (Q : X → X → Prop) (e o f x a b c d : X) : Prop :=
  FramePoint Q e o f x a b ∧ SameRow Q c o ∧ SameRow Q d o


/-- Read the three quadratic products with a blank fourth place. -/
def BlockTwo (Q : X → X → Prop) (e o f x A B C z : X) : Prop :=
  ∃ a b D E F G, FramePoint Q e o f x a b ∧ PlaneTerms Q e o a b A B C D E F G ∧ SameRow Q z o


/-- Read the four cubic products from the same frame. -/
def BlockThree (Q : X → X → Prop) (e o f x D E F G : X) : Prop :=
  ∃ a b A B C, FramePoint Q e o f x a b ∧ PlaneTerms Q e o a b A B C D E F G


/-- A single scaled point realizes both sets of scaled products. -/
theorem particle_blocks_scale (w : rw_marked Q e o f M D₀ P)
    (point : FramePoint Q e o f x a b) (terms : PlaneTerms Q e o a b A B C D E F G)
    (sx : am_mul Q e o s x y) (ss : am_mul Q e o s s h) (sh : am_mul Q e o s h k) :
    ∃ p q H I J N R S T, FramePoint Q e o f y p q ∧ PlaneTerms Q e o p q H I J N R S T ∧
      am_mul Q e o h A H ∧ am_mul Q e o h B I ∧ am_mul Q e o h C J ∧
      am_mul Q e o k D N ∧ am_mul Q e o k E R ∧ am_mul Q e o k F S ∧ am_mul Q e o k G T := by
  obtain ⟨aa,ab,bb,aA,bA,aC,bC⟩ := terms
  have rs := ad_axis w sx
  have rh := am_closed w ss rs
  have rk := am_closed w sh rh
  obtain ⟨p,sa,_⟩ := am_total w rs a
  obtain ⟨q,sb,_⟩ := am_total w rs b
  obtain ⟨H,hA,_⟩ := am_total w rh A
  obtain ⟨I,hB,_⟩ := am_total w rh B
  obtain ⟨J,hC,_⟩ := am_total w rh C
  obtain ⟨N,kD,_⟩ := am_total w rk D
  obtain ⟨R,kE,_⟩ := am_total w rk E
  obtain ⟨S,kF,_⟩ := am_total w rk F
  obtain ⟨T,kG,_⟩ := am_total w rk G
  exact ⟨p,q,H,I,J,N,R,S,T,particle_frame_scale w point sa sb sx,
    ⟨aq_quad w ss aa sa sa hA,aq_quad w ss ab sa sb hB,aq_quad w ss bb sb sb hC,
      aq_quad w sh aA sa hA kD,aq_quad w sh bA sb hA kE,
      aq_quad w sh aC sa hC kF,aq_quad w sh bC sb hC kG⟩,hA,hB,hC,kD,kE,kF,kG⟩


theorem particle_block_one (w : rw_marked Q e o f M D₀ P) :
    (∀ x, ∃ a b c d, BlockOne Q e o f x a b c d) ∧
    (∀ s x y a b c d u, am_mul Q e o s x y → BlockOne Q e o f x a b c d →
      rpow_at Q e o s e u → ∃ A B C D, BlockOne Q e o f y A B C D ∧
        am_mul Q e o u a A ∧ am_mul Q e o u b B ∧ am_mul Q e o u c C ∧ am_mul Q e o u d D) := by
  constructor
  · intro x
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    exact ⟨a,b,o,o,point,am_refl,am_refl⟩
  rintro s x y a b c d u sx ⟨point,co,do'⟩ pow
  have rs := ad_axis w sx
  have su := rpow_congr w (rpow_one w rs) pow am_refl am_refl
  obtain ⟨A,sa,_⟩ := am_total w rs a
  obtain ⟨B,sb,_⟩ := am_total w rs b
  have uo := am_zero_right w (rpow_axis w pow)
  exact ⟨A,B,o,o,⟨particle_frame_scale w point sa sb sx,am_refl,am_refl⟩,
    am_move w sa su am_refl am_refl,am_move w sb su am_refl am_refl,
    am_move w uo am_refl (am_rev co) am_refl,am_move w uo am_refl (am_rev do') am_refl⟩


theorem particle_block_two (w : rw_marked Q e o f M D₀ P) (two : IntrinsicSum Q e e r) :
    (∀ x, ∃ a b c d, BlockTwo Q e o f x a b c d) ∧
    (∀ s x y a b c d u, am_mul Q e o s x y → BlockTwo Q e o f x a b c d →
      rpow_at Q e o s r u → ∃ A B C D, BlockTwo Q e o f y A B C D ∧
        am_mul Q e o u a A ∧ am_mul Q e o u b B ∧ am_mul Q e o u c C ∧ am_mul Q e o u d D) := by
  constructor
  · intro x
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    obtain ⟨A,B,C,D,E,F,G,terms⟩ := particle_plane_terms w point.1 point.2.1
    exact ⟨A,B,C,o,a,b,D,E,F,G,point,terms,am_refl⟩
  rintro s x y A B C z u sx ⟨a,b,D,E,F,G,point,terms,zo⟩ pow
  have rs := ad_axis w sx
  obtain ⟨_,ss,_⟩ := am_total w rs s
  have square := rpow_succ (rpow_one w rs) two ss
  have ss' := am_move w ss am_refl am_refl (rpow_congr w square pow am_refl am_refl)
  obtain ⟨_,su,_⟩ := am_total w rs u
  obtain ⟨p,q,H,I,J,N,R,S,T,pt,scaled,hA,hB,hC,_⟩ := particle_blocks_scale w point terms sx ss' su
  exact ⟨H,I,J,o,⟨p,q,N,R,S,T,pt,scaled,am_refl⟩,hA,hB,hC,
    am_move w (am_zero_right w (rpow_axis w pow)) am_refl (am_rev zo) am_refl⟩


theorem particle_block_three (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    (∀ x, ∃ a b c d, BlockThree Q e o f x a b c d) ∧
    (∀ s x y a b c d u, am_mul Q e o s x y → BlockThree Q e o f x a b c d →
      rpow_at Q e o s t u → ∃ A B C D, BlockThree Q e o f y A B C D ∧
        am_mul Q e o u a A ∧ am_mul Q e o u b B ∧ am_mul Q e o u c C ∧ am_mul Q e o u d D) := by
  constructor
  · intro x
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    obtain ⟨A,B,C,D,E,F,G,terms⟩ := particle_plane_terms w point.1 point.2.1
    exact ⟨D,E,F,G,a,b,A,B,C,point,terms⟩
  rintro s x y D E F G u sx ⟨a,b,A,B,C,point,terms⟩ pow
  have rs := ad_axis w sx
  obtain ⟨h,ss,_⟩ := am_total w rs s
  obtain ⟨_,sh,_⟩ := am_total w rs h
  have cube := rpow_succ (rpow_succ (rpow_one w rs) two ss) three sh
  have sh' := am_move w sh am_refl am_refl (rpow_congr w cube pow am_refl am_refl)
  obtain ⟨p,q,H,I,J,N,R,S,T,pt,scaled,_,_,_,kD,kE,kF,kG⟩ :=
    particle_blocks_scale w point terms sx ss sh'
  exact ⟨N,R,S,T,⟨p,q,H,I,J,pt,scaled⟩,kD,kE,kF,kG⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLabelSlices
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Change the second entry of the column label while keeping its
    first entry at the unit. Project the resulting column by total
    order and undo the common third count on the two inner orders.
    The three resulting sections use one common column label. -/
theorem particle_label_slices (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (hi : Turn Q e o i) (ht : am_mul Q e o h t e) (rs : Aligned Q e s) :
    ∃ F' G' H', SectionSpan Q e o (fun _ => True) K F' ∧ SectionSpan Q e o (fun _ => True) K G' ∧ SectionSpan Q e o (fun _ => True) K H' ∧
      ∀ x a b A B C D E F G I J N,
        FramePoint Q e o f x a b → PlaneTerms Q e o a b A B C D E F G →
        am_mul Q e o r B I → am_mul Q e o t E J → am_mul Q e o t F N →
        ∃ Y Z W, F' x Y ∧ G' x Z ∧ H' x W ∧
          RayValue Q e o s a b o o Y ∧ RayValue Q e o s A I C o Z ∧ RayValue Q e o s D J N G W := by
  obtain ⟨y,pair⟩ := particle_frame_dual w am_unit rs
  obtain ⟨_,F',G',H',_,ff,gg,hh,_,_,_,_,take,_⟩ :=
    particle_components w kc two three (particle_column Q e o K y) hi
  have rh := ad_axis w ht
  refine ⟨SectionScale Q e o h F',SectionScale Q e o h G',H',
    fun _ col mul add eq => mul _ _ rh (ff _ col mul add eq),
    fun _ col mul add eq => mul _ _ rh (gg _ col mul add eq),hh,?_⟩
  intro x a b A B C D E F G I J N point terms rB tE tF
  obtain ⟨p,ss,_⟩ := am_total w rs s
  obtain ⟨q,sp,_⟩ := am_total w rs p
  have left : PlaneTerms Q e o e s e s p e s p q :=
    ⟨am_one_left,am_one_left,ss,am_one_left,am_one_right w rs,am_one_left,sp⟩
  obtain ⟨v,sb,_⟩ := am_total w rs b
  obtain ⟨z,sum⟩ := (an_group w).reversible.toProbeSum.total a v
  have pxy := pair x a b a v z point (am_one_right w point.1) (aq_comm w sb point.2.1) sum
  have rz := an_sum_axis w point.1 (am_closed w sb point.2.1) sum
  obtain ⟨u,zz,_⟩ := am_total w rz z
  obtain ⟨l,zu,_⟩ := am_total w rz u
  obtain ⟨_,tz,_⟩ := am_total w (ad_axis w tE) z
  obtain ⟨_,tu,_⟩ := am_total w (ad_axis w tE) u
  obtain ⟨_,first,second,last⟩ := take _ _ _ _ _ (particle_column_law w kc two three pxy zz zu tz tu)
  obtain ⟨lin,quad,cub⟩ := particle_binomial w two three left terms am_one_left sb sum zz zu rB tE tF
  exact ⟨z,u,l,⟨_,first,particle_reassociate w ht tz am_one_left⟩,
    ⟨_,second,particle_reassociate w ht tu am_one_left⟩,last,
    (particle_blend_linear w ss sp (am_null w) (am_null w)).mp lin,
    (particle_blend_quadratic w ss sp (am_null w)).mp quad,(particle_blend_ray w ss sp).mp cub⟩


theorem particle_ray_rows (w : rw_marked Q e o f M D₀ P)
    (read : RayValue Q e o s a b c d z)
    (same : SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) :
    RayValue Q e o s A B C D z := by
  have saved := read
  obtain ⟨p,_,_,_,_,_,ss,_⟩ := saved
  obtain ⟨_,sp,_⟩ := am_total w (ad_axis w ss) p
  exact (particle_blend_ray w ss sp).mp (particle_blend_move w ((particle_blend_ray w ss sp).mpr read) same)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFrameBasis
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Every slot of a row is represented simultaneously by a
    section. Blank padding is allowed and carries no free scalar. -/
def FrameBasis (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (R : X → X → X → X → X → Prop) : Prop :=
  ∃ F' G' H' I', SectionSpan Q e o (fun _ => True) K F' ∧ SectionSpan Q e o (fun _ => True) K G' ∧
    SectionSpan Q e o (fun _ => True) K H' ∧ SectionSpan Q e o (fun _ => True) K I' ∧
    ∀ x a b c d, R x a b c d → F' x a ∧ G' x b ∧ H' x c ∧ I' x d


/-- Varying the column, including the quarter-turn columns, isolates
    both first-order readings. -/
theorem particle_first_basis (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (hi : Turn Q e o i) (ht : am_mul Q e o h t e) :
    FrameBasis Q e o K (BlockOne Q e o f) := by
  apply particle_family w hi
  intro s rs
  obtain ⟨F',_,_,ff,_,_,take⟩ := particle_label_slices w kc two three hi ht rs
  refine ⟨F',ff,?_⟩
  rintro x a b c d ⟨point,co,do'⟩
  obtain ⟨_,B,_,_,E,F,_,terms⟩ := particle_plane_terms w point.1 point.2.1
  have rr := an_sum_axis w am_unit am_unit two
  have rt := an_sum_axis w rr am_unit three
  obtain ⟨_,rB,_⟩ := am_total w rr B
  obtain ⟨_,tE,_⟩ := am_total w rt E
  obtain ⟨_,tF,_⟩ := am_total w rt F
  obtain ⟨_,_,_,fz,_,_,read,_⟩ := take _ _ _ _ _ _ _ _ _ _ _ _ _ point terms rB tE tF
  exact ⟨_,fz,particle_ray_rows w read ⟨am_refl,am_refl,am_rev co,am_rev do'⟩⟩


/-- The mixed square occurs twice. Remove that exact multiplicity
    using the inverse of the recovered second count. -/
theorem particle_second_basis (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (hi : Turn Q e o i) (ht : am_mul Q e o h t e) :
    FrameBasis Q e o K (BlockTwo Q e o f) := by
  let R := fun (x a j c d : X) => ∃ b, BlockTwo Q e o f x a b c d ∧ am_mul Q e o r b j
  have rr := an_sum_axis w am_unit am_unit two
  have rt := an_sum_axis w rr am_unit three
  have marked : FrameBasis Q e o K R := by
    apply particle_family w hi
    intro s rs
    obtain ⟨_,G',_,_,gg,_,take⟩ := particle_label_slices w kc two three hi ht rs
    refine ⟨G',gg,?_⟩
    rintro x A I C d ⟨B,⟨_,_,_,E,F,_,point,terms,do'⟩,rB⟩
    obtain ⟨_,tE,_⟩ := am_total w rt E
    obtain ⟨_,tF,_⟩ := am_total w rt F
    obtain ⟨_,_,_,_,gz,_,_,read,_⟩ := take _ _ _ _ _ _ _ _ _ _ _ _ _ point terms rB tE tF
    exact ⟨_,gz,particle_ray_rows w read ⟨am_refl,am_refl,am_refl,am_rev do'⟩⟩
  obtain ⟨F',G',H',I',ff,gg,hh,ii,take⟩ := marked
  obtain ⟨p,rp,_,_,_,pr,_⟩ := am_inverse w rr (ri_two_live w two)
  refine ⟨F',SectionScale Q e o p G',H',I',ff,
    fun _ col mul add eq => mul _ _ rp (gg _ col mul add eq),hh,ii,?_⟩
  intro x a b c d row
  obtain ⟨j,rb,_⟩ := am_total w rr b
  obtain ⟨fx,gx,hx,ix⟩ := take x a j c d ⟨b,row,rb⟩
  exact ⟨fx,⟨j,gx,particle_reassociate w pr rb am_one_left⟩,hx,ix⟩


/-- Both inner cubic entries have exactly the same factor. -/
theorem particle_third_basis (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (hi : Turn Q e o i) (ht : am_mul Q e o h t e) :
    FrameBasis Q e o K (BlockThree Q e o f) := by
  let R := fun (x a j k d : X) => ∃ b c, BlockThree Q e o f x a b c d ∧
    am_mul Q e o t b j ∧ am_mul Q e o t c k
  have rr := an_sum_axis w am_unit am_unit two
  have rt := an_sum_axis w rr am_unit three
  have marked : FrameBasis Q e o K R := by
    apply particle_family w hi
    intro s rs
    obtain ⟨_,_,H',_,_,hh,take⟩ := particle_label_slices w kc two three hi ht rs
    refine ⟨H',hh,?_⟩
    rintro x D J N G ⟨E,F,⟨_,_,_,B,_,point,terms⟩,tE,tF⟩
    obtain ⟨_,rB,_⟩ := am_total w rr B
    obtain ⟨_,_,_,_,_,hz,_,_,read⟩ := take _ _ _ _ _ _ _ _ _ _ _ _ _ point terms rB tE tF
    exact ⟨_,hz,read⟩
  obtain ⟨F',G',H',I',ff,gg,hh,ii,take⟩ := marked
  have rh := ad_axis w ht
  refine ⟨F',SectionScale Q e o h G',SectionScale Q e o h H',I',ff,
    fun _ col mul add eq => mul _ _ rh (gg _ col mul add eq),
    fun _ col mul add eq => mul _ _ rh (hh _ col mul add eq),ii,?_⟩
  intro x a b c d row
  obtain ⟨j,tb,_⟩ := am_total w rt b
  obtain ⟨k,tc,_⟩ := am_total w rt c
  obtain ⟨fx,gx,hx,ix⟩ := take x a j k d ⟨b,c,row,tb,tc⟩
  exact ⟨fx,⟨j,gx,particle_reassociate w ht tb am_one_left⟩,
    ⟨k,hx,particle_reassociate w ht tc am_one_left⟩,ix⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleBlockRealize
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Every tuple in the indicated slots occurs in a section of the
    stated order. The quarter turn and the inverses are recovered
    inside the proof. -/
theorem particle_block_realize (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    (∀ a b, Aligned Q e a → Aligned Q e b →
      ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' e ∧
      PlaneFit Q e o F' (BlockOne Q e o f) a b o o) ∧
    (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' r ∧
      PlaneFit Q e o F' (BlockTwo Q e o f) a b c o) ∧
    ∀ a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
      ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' t ∧
      PlaneFit Q e o F' (BlockThree Q e o f) a b c d := by
  have ce := count_one w
  have cr := rc_succ ce two
  have ct := rc_succ cr three
  obtain ⟨_,hi⟩ := turn_exists w
  obtain ⟨_,_,_,_,_,ht,_⟩ := am_inverse w (am_star_axis w (rc_self w ct)) (roc_live w cr three)
  refine ⟨?_,?_,?_⟩
  · intro a b ra rb
    obtain ⟨_,_,_,_,ff,gg,hh,ii,take⟩ := particle_first_basis w kc two three hi ht
    obtain ⟨hit,move⟩ := particle_block_one w
    exact particle_synthesis w kc two three _ ce hit move ff gg hh ii take ra rb (am_null w) (am_null w)
  · intro a b c ra rb rc
    obtain ⟨_,_,_,_,ff,gg,hh,ii,take⟩ := particle_second_basis w kc two three hi ht
    obtain ⟨hit,move⟩ := particle_block_two w two
    exact particle_synthesis w kc two three _ cr hit move ff gg hh ii take ra rb rc (am_null w)
  intro a b c d ra rb rc rd
  obtain ⟨_,_,_,_,ff,gg,hh,ii,take⟩ := particle_third_basis w kc two three hi ht
  obtain ⟨hit,move⟩ := particle_block_three w two three
  exact particle_synthesis w kc two three _ ct hit move ff gg hh ii take ra rb rc rd

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleBlockComplete
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- Each of the four scaling tests picks out its own row
    from the expansion of the same section. -/
theorem particle_block_complete (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F') :
    (SectionPower Q e o F' o → ∃ i, Aligned Q e i ∧ ∀ x z, F' x z → SameRow Q i z) ∧
    (SectionPower Q e o F' e → ∃ i j, Aligned Q e i ∧ Aligned Q e j ∧
      PlaneFit Q e o F' (BlockOne Q e o f) i j o o) ∧
    (SectionPower Q e o F' r → ∃ i j n, Aligned Q e i ∧ Aligned Q e j ∧ Aligned Q e n ∧
      PlaneFit Q e o F' (BlockTwo Q e o f) i j n o) ∧
    (SectionPower Q e o F' t → ∃ i j n l, Aligned Q e i ∧ Aligned Q e j ∧ Aligned Q e n ∧
      Aligned Q e l ∧ PlaneFit Q e o F' (BlockThree Q e o f) i j n l) := by
  obtain ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,r₈,r₉⟩,exp⟩ :=
    particle_plane_span w kc two three sec
  refine ⟨?_,?_,?_,?_⟩
  · intro power
    refine ⟨v₀,r₀,?_⟩
    intro x z hit
    obtain ⟨_,_,point⟩ := particle_frame_at w x
    obtain ⟨_,_,_,_,_,_,_,terms⟩ := particle_plane_terms w point.1 point.2.1
    obtain ⟨_,_,_,_,_,_,law⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
    exact (particle_pure_coeff w kc two three sec hit law).1 power
  · intro power
    refine ⟨v₁,v₂,r₁,r₂,?_⟩
    rintro x a b c d ⟨point,co,do'⟩
    obtain ⟨_,_,_,_,_,_,_,terms⟩ := particle_plane_terms w point.1 point.2.1
    obtain ⟨_,_,_,lin,_,_,law⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
    obtain ⟨z,hit⟩ := (particle_span w kc two three sec x).1
    have same := (particle_pure_coeff w kc two three sec hit law).2.1 power
    exact ⟨z,hit,particle_blend_weights w lin am_refl am_refl (am_rev co) (am_rev do') same⟩
  · intro power
    refine ⟨v₃,v₄,v₅,r₃,r₄,r₅,?_⟩
    rintro x A B C d ⟨_,_,_,_,_,_,point,terms,do'⟩
    obtain ⟨_,_,_,_,quad,_,law⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
    obtain ⟨z,hit⟩ := (particle_span w kc two three sec x).1
    have same := (particle_pure_coeff w kc two three sec hit law).2.2.1 power
    exact ⟨z,hit,particle_blend_weights w quad am_refl am_refl am_refl (am_rev do') same⟩
  intro power
  refine ⟨v₆,v₇,v₈,v₉,r₆,r₇,r₈,r₉,?_⟩
  rintro x D E F G ⟨_,_,_,_,_,point,terms⟩
  obtain ⟨_,_,_,_,_,cube,law⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
  obtain ⟨z,hit⟩ := (particle_span w kc two three sec x).1
  have same := (particle_pure_coeff w kc two three sec hit law).2.2.2 power
  exact ⟨z,hit,particle_blend_weights w cube am_refl am_refl am_refl am_refl same⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSlope
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop} {K : X → X → X → Prop}
variable {F' G' : X → X → Prop} {e o f a b c d i j n l r t A B C D : X}

/-- Hold the first frame coordinate at the unit and vary the
    second. One tuple of coefficients describes every such reading. -/
def SectionChart (Q : X → X → Prop) (e o f : X) (F' : X → X → Prop) (a b c d : X) : Prop :=
  ∀ s x, FramePoint Q e o f x e s → ∃ z, F' x z ∧ RayValue Q e o s a b c d z


/-- Every scalar slope occurs on the chart. At each of four slopes
    the same section forces agreement of the two reported values. -/
theorem particle_chart_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (first : SectionChart Q e o f F' a b c d)
    (second : SectionChart Q e o f F' A B C D) :
    SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D := by
  have sample : ∀ s, Aligned Q e s →
      ∃ z, RayValue Q e o s a b c d z ∧ RayValue Q e o s A B C D z := by
    intro s rs
    obtain ⟨x,point⟩ := particle_frame_make w am_unit rs
    obtain ⟨y,fy,left⟩ := first s x point
    obtain ⟨z,fz,right⟩ := second s x point
    have yz := particle_section_single w kc two three sec fy fz
    obtain ⟨_,_,_,_,_,_,ss,tc,td,au,bv,sh,gk⟩ := left
    exact ⟨z,⟨_,_,_,_,_,_,ss,tc,td,au,bv,sh,(ag_rows w am_refl am_refl yz).mp gk⟩,right⟩
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨m,em,_⟩ := (an_group w).inverse e
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  have ri := turn_axis w hi
  exact particle_interpolate w hi em ip (sample e am_unit)
    (sample m (az_diff_axis w am_unit (am_null w) em)) (sample i ri)
    (sample p (az_diff_axis w ri (am_null w) ip))


theorem particle_chart_add (w : rw_marked Q e o f M D₀ P)
    (first : SectionChart Q e o f F' a b c d)
    (second : SectionChart Q e o f G' A B C D)
    (aa : IntrinsicSum Q a A i) (bb : IntrinsicSum Q b B j)
    (cc : IntrinsicSum Q c C n) (dd : IntrinsicSum Q d D l) :
    SectionChart Q e o f (SectionAdd Q F' G') i j n l := by
  intro s x point
  obtain ⟨y,fy,left⟩ := first s x point
  obtain ⟨z,gz,right⟩ := second s x point
  obtain ⟨u,yz⟩ := (an_group w).reversible.toProbeSum.total y z
  exact ⟨u,⟨y,z,fy,gz,yz⟩,particle_ray_add w left right aa bb cc dd yz⟩


theorem particle_chart_scale (w : rw_marked Q e o f M D₀ P)
    (first : SectionChart Q e o f F' a b c d)
    (la : am_mul Q e o l a A) (lb : am_mul Q e o l b B)
    (lc : am_mul Q e o l c C) (ld : am_mul Q e o l d D) :
    SectionChart Q e o f (SectionScale Q e o l F') A B C D := by
  intro s x point
  obtain ⟨y,fy,read⟩ := first s x point
  obtain ⟨z,ly,_⟩ := am_total w (ad_axis w la) y
  exact ⟨z,⟨y,fy,ly⟩,particle_ray_scale w read la lb lc ld ly⟩


theorem particle_chart_equiv (first : SectionChart Q e o f F' a b c d)
    (eq : Equivalent F' G') : SectionChart Q e o f G' a b c d := by
  intro s x point
  obtain ⟨z,fz,read⟩ := first s x point
  exact ⟨z,(eq x z).mp fz,read⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleBlockChart
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- On the actual affine line with first coordinate the unit,
    the three blocks use consecutive powers of the second coordinate. -/
theorem particle_block_chart (w : rw_marked Q e o f M D₀ P) :
    (PlaneFit Q e o F' (BlockOne Q e o f) a b o o → SectionChart Q e o f F' a b o o) ∧
    (PlaneFit Q e o F' (BlockTwo Q e o f) a b c o → SectionChart Q e o f F' a b c o) ∧
    (PlaneFit Q e o F' (BlockThree Q e o f) a b c d → SectionChart Q e o f F' a b c d) := by
  have eval : ∀ s, Aligned Q e s → ∃ p q, am_mul Q e o s s p ∧ am_mul Q e o s p q ∧
      PlaneTerms Q e o e s e s p e s p q := by
    intro s rs
    obtain ⟨p,ss,_⟩ := am_total w rs s
    obtain ⟨q,sp,_⟩ := am_total w rs p
    exact ⟨p,q,ss,sp,am_one_left,am_one_left,ss,am_one_left,am_one_right w rs,am_one_left,sp⟩
  refine ⟨?_,?_,?_⟩
  · intro fit s x point
    obtain ⟨_,_,ss,sp,_⟩ := eval s point.2.1
    obtain ⟨z,hit,val⟩ := fit x e s o o ⟨point,am_refl,am_refl⟩
    exact ⟨z,hit,(particle_blend_linear w ss sp (am_null w) (am_null w)).mp val⟩
  · intro fit s x point
    obtain ⟨p,_,ss,sp,terms⟩ := eval s point.2.1
    obtain ⟨z,hit,val⟩ := fit x e s p o ⟨e,s,_,_,_,_,point,terms,am_refl⟩
    exact ⟨z,hit,(particle_blend_quadratic w ss sp (am_null w)).mp val⟩
  intro fit s x point
  obtain ⟨p,q,ss,sp,terms⟩ := eval s point.2.1
  obtain ⟨z,hit,val⟩ := fit x e s p q ⟨e,s,_,_,_,point,terms⟩
  exact ⟨z,hit,(particle_blend_ray w ss sp).mp val⟩


theorem particle_chart_rows (w : rw_marked Q e o f M D₀ P)
    (chart : SectionChart Q e o f F' a b c d)
    (same : SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) :
    SectionChart Q e o f F' A B C D := by
  intro s x point
  obtain ⟨z,hit,read⟩ := chart s x point
  exact ⟨z,hit,particle_ray_rows w read same⟩


theorem particle_constant_chart (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F') (fixed : ∀ x z, F' x z → SameRow Q a z) :
    SectionChart Q e o f F' a o o o := by
  intro s x point
  obtain ⟨z,hit⟩ := (particle_span w kc two three sec x).1
  have rs := point.2.1
  obtain ⟨_,ss,_⟩ := am_total w rs s
  have po := am_zero_right w (am_closed w ss rs)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨z,hit,_,o,o,a,o,o,ss,po,po,(zero a).2,(zero o).1,am_zero_right w rs,
    (rc_add_zero w am_refl).mpr (fixed x z hit)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSlots
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop} {K : X → X → X → Prop}
variable {e o f a b c d i j k r t : X}

/-- Each nonblank coordinate must have a projection report at its
    index. A reported index may still carry a blank coordinate. -/
def ReportSlots (Q : X → X → Prop) (e o r t j a b c d : X) : Prop :=
  (¬ SameRow Q a o → ShellProjection Q e o j o) ∧
  (¬ SameRow Q b o → ShellProjection Q e o j e) ∧
  (¬ SameRow Q c o → ShellProjection Q e o j r) ∧
  (¬ SameRow Q d o → ShellProjection Q e o j t)


/-- Determine the blank coordinates required by each shell from
    its measured range of count reports. -/
theorem particle_slots (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    (SameRow Q j o → (ReportSlots Q e o r t j a b c d ↔ SameRow Q b o ∧ SameRow Q c o ∧ SameRow Q d o)) ∧
    (SameRow Q j e → (ReportSlots Q e o r t j a b c d ↔ SameRow Q c o ∧ SameRow Q d o)) ∧
    (SameRow Q j r → (ReportSlots Q e o r t j a b c d ↔ SameRow Q d o)) ∧
    (SameRow Q j t → ReportSlots Q e o r t j a b c d) := by
  have seen : ∀ {m h i}, rc_count Q e o m → IntrinsicSum Q m e h → SameRow Q j m →
      rc_count Q e o i → ro_less Q e o i h → ShellProjection Q e o j i := by
    intro m h i cm mh jm ci ih
    have jh := (ag_rows w jm am_refl am_refl).mpr mh
    exact (thermal_projection_count w (count_move w cm (am_rev jm)) ci (an_swap w jh)).1.mpr ih
  have blank : ∀ {m i p}, SameRow Q j m → ro_less Q e o m i →
      (¬ SameRow Q p o → ShellProjection Q e o j i) → SameRow Q p o := by
    intro m i p jm mi test
    apply (ro_cases w p).resolve_right
    intro live
    have ij := ((thermal_projection_iff w).mp (test live)).2
    exact ro_strict w (thermal_le_lt w ij (ro_lt_rows w mi (am_rev jm) am_refl)) am_refl
  have one := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have co : rc_count Q e o o := rc_null am_refl
  have ce := count_one w
  have cr := rc_succ ce two
  have ct := rc_succ cr three
  have oe := roc_next w one
  have er := roc_next w two
  have rt := roc_next w three
  have tk := roc_next w four
  have or' := ro_trans w oe er
  have et := ro_trans w er rt
  have ot := ro_trans w or' rt
  refine ⟨?_,?_,?_,?_⟩
  · intro jo
    constructor
    · rintro ⟨_,b',c',d'⟩
      exact ⟨blank jo oe b',blank jo or' c',blank jo ot d'⟩
    rintro ⟨bo,co',do'⟩
    exact ⟨fun _ => seen co one jo co oe,fun nb => (nb bo).elim,
      fun nc => (nc co').elim,fun nd => (nd do').elim⟩
  · intro je
    constructor
    · rintro ⟨_,_,c',d'⟩
      exact ⟨blank je er c',blank je et d'⟩
    rintro ⟨co',do'⟩
    exact ⟨fun _ => seen ce two je co or',fun _ => seen ce two je ce er,
      fun nc => (nc co').elim,fun nd => (nd do').elim⟩
  · intro jr
    exact ⟨fun slots => blank jr rt slots.2.2.2,fun dz =>
      ⟨fun _ => seen cr three jr co ot,fun _ => seen cr three jr ce et,
        fun _ => seen cr three jr cr rt,fun nd => (nd dz).elim⟩⟩
  intro jt
  exact ⟨fun _ => seen ct four jt co (ro_trans w ot tk),
    fun _ => seen ct four jt ce (ro_trans w et tk),
    fun _ => seen ct four jt cr (ro_trans w rt tk),fun _ => seen ct four jt ct tk⟩


/-- Every count reported on an observed section order is itself
    one of the four observed orders. -/
theorem particle_slot_index (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (ci : rc_count Q e o i) (report : ShellProjection Q e o j i) :
    SameRow Q i o ∨ SameRow Q i e ∨ SameRow Q i r ∨ SameRow Q i t := by
  have jk := ((particle_order_range w kc two three four).mp order).2
  have ik := thermal_le_lt w ((thermal_projection_iff w).mp report).2 jk
  exact (particle_spectrum w kc two three).mp ((particle_order_range w kc two three four).mpr ⟨ci,ik⟩)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSlotRealize
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

theorem particle_power_rows (w : rw_marked Q e o f M D₀ P) (power : SectionPower Q e o F' i)
    (ij : SameRow Q i j) : SectionPower Q e o F' j := by
  intro s x y z sx fx
  obtain ⟨_,_,sp,pz,fy⟩ := power _ _ _ _ sx fx
  exact ⟨_,_,rpow_move w sp am_refl ij am_refl,pz,fy⟩


/-- Starting from an order-zero column and multiplying it by the
    given scalar realizes the constant reading, including zero. -/
theorem particle_constant_section (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (ra : Aligned Q e a) :
    ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' o ∧ SectionChart Q e o f F' a o o o := by
  let F' := SectionScale Q e o a (fun x z => K x o z)
  have sec : SectionSpan Q e o (fun _ => True) K F' := fun _ col mul add eq =>
    mul _ _ ra (particle_column Q e o K o _ col mul add eq)
  have hit : ∀ x, F' x a := fun x =>
    ⟨e,(kc _ _ _).mpr (ac_unit w (ap_null w (ra_origin w) x)).1,am_one_right w ra⟩
  have fixed : ∀ x z, F' x z → SameRow Q a z :=
    fun x _ hz => particle_section_single w kc two three sec (hit x) hz
  refine ⟨F',sec,?_,particle_constant_chart w kc two three sec fixed⟩
  intro s x y z sx hz
  exact ⟨e,a,rpow_zero (ad_axis w sx),am_move w am_one_left am_refl (fixed x z hz) am_refl,hit y⟩


/-- All independently assigned scalar values on the reported slots
    are attained. Different names for the same blank row work too. -/
theorem particle_slots_realize (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (slots : ReportSlots Q e o r t j a b c d) :
    ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' j ∧ SectionChart Q e o f F' a b c d := by
  obtain ⟨s₀,s₁,s₂,_⟩ := particle_slots (j:=j) (a:=a) (b:=b) (c:=c) (d:=d) w two three four
  obtain ⟨one,second,last⟩ := particle_block_realize w kc two three
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · obtain ⟨bo,co,do'⟩ := (s₀ jo).mp slots
    obtain ⟨F',sec,power,chart⟩ := particle_constant_section w kc two three ra
    exact ⟨F',sec,particle_power_rows w power (am_rev jo),
      particle_chart_rows w chart ⟨am_refl,am_rev bo,am_rev co,am_rev do'⟩⟩
  · obtain ⟨co,do'⟩ := (s₁ je).mp slots
    obtain ⟨F',sec,power,fit⟩ := one a b ra rb
    have chart := (particle_block_chart (c:=o) (d:=o) w).1 fit
    exact ⟨F',sec,particle_power_rows w power (am_rev je),
      particle_chart_rows w chart ⟨am_refl,am_refl,am_rev co,am_rev do'⟩⟩
  · obtain ⟨F',sec,power,fit⟩ := second a b c ra rb rc
    have chart := (particle_block_chart (d:=o) w).2.1 fit
    exact ⟨F',sec,particle_power_rows w power (am_rev jr),
      particle_chart_rows w chart ⟨am_refl,am_refl,am_refl,am_rev ((s₂ jr).mp slots)⟩⟩
  obtain ⟨F',sec,power,fit⟩ := last a b c d ra rb rc rd
  exact ⟨F',sec,particle_power_rows w power (am_rev jt),(particle_block_chart w).2.2 fit⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleChartComplete
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- A section in one order is determined on the whole carrier
    by its chart on the unit slice. The comparison includes points
    with blank first coordinate, with no division by that coordinate. -/
theorem particle_chart_complete (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (sec : SectionSpan Q e o (fun _ => True) K F')
    (power : SectionPower Q e o F' j) :
    ∃ a b c d, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧
      SectionChart Q e o f F' a b c d ∧ ReportSlots Q e o r t j a b c d ∧
      ∀ G', SectionSpan Q e o (fun _ => True) K G' → SectionPower Q e o G' j →
        ∀ A B C D, SectionChart Q e o f G' A B C D →
          (Equivalent F' G' ↔ SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) := by
  have close : ∀ {a b c d}, SectionChart Q e o f F' a b c d →
      (∀ G', SectionSpan Q e o (fun _ => True) K G' → SectionPower Q e o G' j →
        SectionChart Q e o f G' a b c d → Equivalent F' G') →
      ∀ G', SectionSpan Q e o (fun _ => True) K G' → SectionPower Q e o G' j →
        ∀ A B C D, SectionChart Q e o f G' A B C D →
          (Equivalent F' G' ↔ SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) := by
    intro a b c d chart back G' gg other A B C D read
    refine ⟨fun same => particle_chart_unique w kc two three gg (particle_chart_equiv chart same) read,?_⟩
    rintro ⟨aa,bb,cc,dd⟩
    exact back G' gg other (particle_chart_rows w read ⟨am_rev aa,am_rev bb,am_rev cc,am_rev dd⟩)
  have blocks := particle_block_complete w kc two three sec
  have ro := am_null w
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · obtain ⟨a,ra,fixed⟩ := blocks.1 (particle_power_rows w power jo)
    have chart := particle_constant_chart w kc two three sec fixed
    refine ⟨a,o,o,o,ra,ro,ro,ro,chart,
      ((particle_slots w two three four).1 jo).mpr ⟨am_refl,am_refl,am_refl⟩,close chart ?_⟩
    intro G' gg other read
    obtain ⟨_,_,fixed'⟩ := (particle_block_complete w kc two three gg).1 (particle_power_rows w other jo)
    have eq := particle_chart_unique w kc two three gg read (particle_constant_chart w kc two three gg fixed')
    exact particle_constant_same w kc sec gg fixed fixed' eq.1
  · obtain ⟨a,b,ra,rb,fit⟩ := blocks.2.1 (particle_power_rows w power je)
    have chart := (particle_block_chart (c:=o) (d:=o) w).1 fit
    refine ⟨a,b,o,o,ra,rb,ro,ro,chart,
      ((particle_slots w two three four).2.1 je).mpr ⟨am_refl,am_refl⟩,close chart ?_⟩
    intro G' gg other read
    obtain ⟨_,_,_,_,fit'⟩ := (particle_block_complete w kc two three gg).2.1 (particle_power_rows w other je)
    have eq := particle_chart_unique w kc two three gg read ((particle_block_chart (c:=o) (d:=o) w).1 fit')
    exact particle_fit_same w kc two three _ (particle_block_one w).1 sec gg fit fit' eq
  · obtain ⟨a,b,c,ra,rb,rc,fit⟩ := blocks.2.2.1 (particle_power_rows w power jr)
    have chart := (particle_block_chart (d:=o) w).2.1 fit
    refine ⟨a,b,c,o,ra,rb,rc,ro,chart,
      ((particle_slots w two three four).2.2.1 jr).mpr am_refl,close chart ?_⟩
    intro G' gg other read
    obtain ⟨_,_,_,_,_,_,fit'⟩ := (particle_block_complete w kc two three gg).2.2.1 (particle_power_rows w other jr)
    have eq := particle_chart_unique w kc two three gg read ((particle_block_chart (d:=o) w).2.1 fit')
    exact particle_fit_same w kc two three _ (particle_block_two w two).1 sec gg fit fit' eq
  obtain ⟨a,b,c,d,ra,rb,rc,rd,fit⟩ := blocks.2.2.2 (particle_power_rows w power jt)
  have chart := (particle_block_chart w).2.2 fit
  refine ⟨a,b,c,d,ra,rb,rc,rd,chart,(particle_slots w two three four).2.2.2 jt,close chart ?_⟩
  intro G' gg other read
  obtain ⟨_,_,_,_,_,_,_,_,fit'⟩ := (particle_block_complete w kc two three gg).2.2.2 (particle_power_rows w other jt)
  have eq := particle_chart_unique w kc two three gg read ((particle_block_chart w).2.2 fit')
  exact particle_fit_same w kc two three _ (particle_block_three w two three).1 sec gg fit fit' eq

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSlotIff
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- The proposed four readings are the chart of a section of
    the given order exactly when they are scalar and every live
    reading indexes a report attained on the matching shell. -/
theorem particle_slot_iff (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) :
    (∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' j ∧ SectionChart Q e o f F' a b c d) ↔
      Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧ ReportSlots Q e o r t j a b c d := by
  constructor
  · rintro ⟨F',sec,power,read⟩
    obtain ⟨_,_,_,_,ra,rb,rc,rd,chart,⟨s₀,s₁,s₂,s₃⟩,_⟩ :=
      particle_chart_complete w kc two three four order sec power
    obtain ⟨aa,bb,cc,dd⟩ := particle_chart_unique w kc two three sec chart read
    have move : ∀ {x y}, Aligned Q e x → SameRow Q x y → Aligned Q e y := by
      intro x y rx eq
      exact ad_axis w (am_move w (am_one_right w rx) eq am_refl am_refl)
    exact ⟨move ra aa,move rb bb,move rc cc,move rd dd,
      fun h => s₀ (fun eq => h (am_trans (am_rev aa) eq)),
      fun h => s₁ (fun eq => h (am_trans (am_rev bb) eq)),
      fun h => s₂ (fun eq => h (am_trans (am_rev cc) eq)),
      fun h => s₃ (fun eq => h (am_trans (am_rev dd) eq))⟩
  rintro ⟨ra,rb,rc,rd,slots⟩
  exact particle_slots_realize w kc two three four order ra rb rc rd slots


/-- Scalar multiplication of the coefficients comes from applying
    one and the same multiplier to the section at every point. -/
theorem particle_slot_scale (w : rw_marked Q e o f M D₀ P)
    (sec : SectionSpan Q e o (fun _ => True) K F') (power : SectionPower Q e o F' h)
    (first : SectionChart Q e o f F' a b c d)
    (la : am_mul Q e o l a A) (lb : am_mul Q e o l b B)
    (lc : am_mul Q e o l c C) (ld : am_mul Q e o l d D) :
    SectionSpan Q e o (fun _ => True) K (SectionScale Q e o l F') ∧ SectionPower Q e o (SectionScale Q e o l F') h ∧
      SectionChart Q e o f (SectionScale Q e o l F') A B C D := by
  refine ⟨fun _ col mul add eq => mul l _ (ad_axis w la) (sec _ col mul add eq),
    ?_,particle_chart_scale w first la lb lc ld⟩
  rintro s x y z sx ⟨m,fm,lm⟩
  obtain ⟨u,v,su,um,fy⟩ := power _ _ _ _ sx fm
  obtain ⟨_,uz,_⟩ := am_total w (ad_axis w um) z
  exact ⟨u,_,su,uz,v,fy,raq_cross w um lm uz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSector
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- Closure under the two operations on sections. -/
def LinearFamily (Q : X → X → Prop) (e o : X) (𝒮 : (X → X → Prop) → Prop) : Prop :=
  (∀ a F', Aligned Q e a → 𝒮 F' → 𝒮 (SectionScale Q e o a F')) ∧
  (∀ F' G', 𝒮 F' → 𝒮 G' → 𝒮 (SectionAdd Q F' G'))


/-- Test all simultaneous comparison symmetries on a family
    of compact sections. No choice of frame or scaling order. -/
def SharedSpace (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (𝒮 : (X → X → Prop) → Prop) : Prop :=
  (∀ F', 𝒮 F' → SectionSpan Q e o (fun _ => True) K F') ∧ LinearFamily Q e o 𝒮 ∧
  (∀ F' G', 𝒮 F' → Equivalent F' G' → 𝒮 G') ∧
  ∀ R F' G', TableAction K R → TableAction L R → 𝒮 F' → SectionMove R F' G' → 𝒮 G'


/-- A family is live when some evaluation distinguishes
    its value from the blank row. -/
def LiveFamily (Q : X → X → Prop) (o : X) (𝒮 : (X → X → Prop) → Prop) : Prop :=
  ∃ F' x z, 𝒮 F' ∧ F' x z ∧ ¬ SameRow Q z o


/-- Minimality under inclusion among live invariant subspaces. -/
def SharedAtom (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (𝒮 : (X → X → Prop) → Prop) : Prop :=
  SharedSpace Q e o K L 𝒮 ∧ LiveFamily Q o 𝒮 ∧
  ∀ 𝒯, SharedSpace Q e o K L 𝒯 → LiveFamily Q o 𝒯 → (∀ F', 𝒯 F' → 𝒮 F') → ∀ F', 𝒮 F' → 𝒯 F'


/-- A different test on the same sections, using only scaling. -/
def PowerSpace (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (j : X) (F' : X → X → Prop) : Prop :=
  SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' j


theorem particle_space_pull (space : SharedSpace Q e o K L 𝒮)
    (kr : TableAction K F') (lr : TableAction L F') (mem : 𝒮 G') :
    ∃ H', 𝒮 H' ∧ ∀ x y z, F' x y → (H' x z ↔ G' y z) := by
  obtain ⟨H',_,mv⟩ := section_image (B:=fun _ => True) (hs_action_reverse kr)
    (fun _ => Iff.rfl) (space.1 G' mem)
  exact ⟨H',space.2.2.2 _ _ _ (hs_action_reverse kr) (hs_action_reverse lr) mem mv,
    fun _ _ z xy => (mv xy z).symm⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSectorMotion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- Any label is a scalar displacement of the moved unit.
    The common action exists also for a blank label. -/
theorem particle_label_orbit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x : X) :
    ∃ R' s u, TableAction K R' ∧ TableAction L R' ∧ R' e u ∧ am_mul Q e o s u x := by
  obtain ⟨_,xx,_⟩ := ap_total w x x
  obtain ⟨a,star,aa⟩ := ro_diag w xx
  have an := norm_pair_axis w (p:=a) ⟨a,star,aa⟩
  obtain ⟨R',kr,lr,ax⟩ := (shell_orbit w kc lp an).2.1.mp xx
  obtain ⟨u,eu⟩ := kr.total e
  exact ⟨R',a,u,kr,lr,eu,(hs_action_linear w kc lp kr).2.2.2 eu ax (am_one_right w (ad_axis w aa))⟩


/-- At every admitted unit, every unit phase is realized by a
    joint symmetry acting on just the second coordinate. -/
theorem particle_transverse (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (unit : NormAt Q e o i e) :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧
      ∀ x z a b c, R' x z → FramePoint Q e o f x a b → am_mul Q e o i b c →
        FramePoint Q e o f z a c := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have basis : PlaneFrame Q e o e e f :=
    ⟨am_one_live w,ap_scalar w am_unit,(ap_coordinates w (zero f).1 am_one_left (am_null w)).2,
      (ap_coordinates w (zero e).2 am_zero_left am_unit).2⟩
  obtain ⟨R',⟨kr,re,y,fy,iy⟩,lr,_⟩ := fix_realize w kc lp basis unit
  obtain ⟨_,_,add,mul⟩ := hs_action_linear w kc lp kr
  refine ⟨R',kr,lr,re,?_⟩
  rintro x z a b c xz ⟨ra,rb,t,bf,at'⟩ ib
  obtain ⟨A,aa⟩ := kr.total a
  obtain ⟨T,tt⟩ := kr.total t
  have eq := am_congr w (mul re aa (am_one_right w ra)) (am_one_right w ra) am_refl am_refl
  exact ⟨ra,am_closed w ib rb,T,am_compose w (aq_comm w ib rb) iy (mul fy tt bf),
    (ag_rows w eq am_refl am_refl).mp (add aa tt xz at')⟩


/-- Move a live reading to the unit without any assertion that
    an arbitrary point itself has unit length. -/
theorem particle_at_unit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F') (power : SectionPower Q e o F' j)
    (hit : F' x z) (nz : ¬ SameRow Q z o) :
    ∃ G' a, 𝒮 G' ∧ G' e a ∧ ¬ SameRow Q a o := by
  obtain ⟨_,s,u,kr,lr,eu,su⟩ := particle_label_orbit w kc lp x
  obtain ⟨a,ua⟩ := (particle_span w kc two three (space.1 _ mem) u).1
  obtain ⟨_,b,_,va,xb⟩ := power s u x a su ua
  obtain ⟨G',gg,move⟩ := particle_space_pull space kr lr mem
  refine ⟨G',a,gg,(move e u a eu).mpr ua,?_⟩
  intro ao
  exact nz (am_trans (particle_section_single w kc two three (space.1 _ mem) hit xb)
    ((am_zero w va).mpr (.inr ao)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSectorColumns
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- Rotate the chosen coefficient of the unit column to every
    direction. Absorb a change of length on the label side by
    the conjugate scalar on the input side. This also works at zero. -/
theorem particle_space_columns (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (π : X → X → X → X → X)
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F') (power : SectionPower Q e o F' j)
    (cj : rc_count Q e o j)
    (take : ∀ x a b c d, RayLaw Q e o (fun u z => K u e z) x a b c d → F' x (π a b c d))
    (y : X) : ∃ G', 𝒮 G' ∧ ∀ x, ∃ a b c d, RayLaw Q e o (fun u z => K u y z) x a b c d ∧ G' x (π a b c d) := by
  obtain ⟨R',s,u,kr,lr,eu,su⟩ := particle_label_orbit w kc lp y
  obtain ⟨m,rm,sm,_⟩ := am_star_total w (ad_axis w su)
  obtain ⟨p,rp,pow,_⟩ := rpow_total w rm cj
  have sec := space.1 F' mem
  obtain ⟨H',_,mv⟩ := section_image (B:=fun _ => True) kr (fun _ => Iff.rfl) sec
  have hh := space.2.2.2 R' F' H' kr lr mem mv
  refine ⟨SectionScale Q e o p H',space.2.1.1 p H' rp hh,?_⟩
  intro x
  obtain ⟨v,vx⟩ := kr.onto x
  obtain ⟨l,ve,_⟩ := ap_total w v e
  have xu := (hs_action_linear w kc lp kr).1 vx eu ve
  obtain ⟨z,mv',_⟩ := am_total w rm v
  obtain ⟨a,ml,_⟩ := am_total w rm l
  have xy := aq_second w xu sm su ml
  have ze := ap_linear w ve mv' ml
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨h,ah,_⟩ := am_total w xy.1 a
  obtain ⟨d,ad,_⟩ := am_total w xy.1 h
  obtain ⟨b,ta,_⟩ := am_total w rt a
  obtain ⟨c,th,_⟩ := am_total w rt h
  have fz := take z e b c d (particle_column_law w kc two three ze ah ad ta th)
  obtain ⟨q,fq⟩ := (particle_span w kc two three sec v).1
  obtain ⟨_,pb,fb⟩ := particle_power_gain w power pow _ _ _ mv' fq
  exact ⟨e,b,c,d,particle_column_law w kc two three xy ah ad ta th,
    q,(mv vx q).mp fq,am_move w pb am_refl am_refl (particle_section_single w kc two three sec fb fz)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSectorSpan
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- Extend a selected coordinate from the actual columns to
    every linear combination of them. The four coordinate maps
    preserve each of the pointwise product and sum relations. -/
theorem particle_space_span (w : rw_marked Q e o f M D₀ P) (π : X → X → X → X → X)
    (proj : ∀ (T : X → X → X → Prop) a b c d A B C D i l m n,
      T a A i → T b B l → T c C m → T d D n → T (π a b c d) (π A B C D) (π i l m n))
    (lin : LinearFamily Q e o 𝒮)
    (columns : ∀ y, ∃ G', 𝒮 G' ∧ ∀ x, ∃ a b c d, RayLaw Q e o (fun u z => K u y z) x a b c d ∧ G' x (π a b c d))
    (sec : SectionSpan Q e o (fun _ => True) K F') :
    ∃ G', 𝒮 G' ∧ ∀ x, ∃ a b c d, RayLaw Q e o F' x a b c d ∧ G' x (π a b c d) := by
  have add := (an_group w).reversible.toProbeSum.total
  refine sec (fun H' => ∃ G', 𝒮 G' ∧ ∀ x, ∃ a b c d,
    RayLaw Q e o H' x a b c d ∧ G' x (π a b c d)) ?_ ?_ ?_ ?_
  · intro y _
    obtain ⟨G',gg,read⟩ := columns y
    refine ⟨G',gg,?_⟩
    intro x
    obtain ⟨a,b,c,d,law,hit⟩ := read x
    exact ⟨a,b,c,d,fun s v z sx vz => law s v z sx vz.2,hit⟩
  · rintro p H' rp ⟨G',gg,read⟩
    refine ⟨_,lin.1 p _ rp gg,?_⟩
    intro x
    obtain ⟨a,b,c,d,law,hit⟩ := read x
    obtain ⟨A,pa,_⟩ := am_total w rp a
    obtain ⟨B,pb,_⟩ := am_total w rp b
    obtain ⟨C,pc,_⟩ := am_total w rp c
    obtain ⟨D,pd,_⟩ := am_total w rp d
    refine ⟨A,B,C,D,?_,_,hit,proj (fun a _ i => am_mul Q e o p a i)
      a b c d a b c d A B C D pa pb pc pd⟩
    rintro s y _ sx ⟨v,hv,pv⟩
    exact particle_ray_scale w (law s y v sx hv) pa pb pc pd pv
  · rintro H' J' ⟨G',gg,read⟩ ⟨I',ii,read'⟩
    refine ⟨_,lin.2 _ _ gg ii,?_⟩
    intro x
    obtain ⟨a,b,c,d,law,hit⟩ := read x
    obtain ⟨A,B,C,D,law',hit'⟩ := read' x
    obtain ⟨i,aa⟩ := add a A
    obtain ⟨l,bb⟩ := add b B
    obtain ⟨m,cc⟩ := add c C
    obtain ⟨n,dd⟩ := add d D
    refine ⟨i,l,m,n,?_,_,_,hit,hit',proj (IntrinsicSum Q) a b c d A B C D i l m n aa bb cc dd⟩
    rintro s y _ sx ⟨u,v,hu,jv,uv⟩
    exact particle_ray_add w (law _ _ _ sx hu) (law' _ _ _ sx jv) aa bb cc dd uv
  rintro H' J' ⟨G',gg,read⟩ eq
  refine ⟨G',gg,?_⟩
  intro x
  obtain ⟨a,b,c,d,law,hit⟩ := read x
  exact ⟨a,b,c,d,fun s y v sx jv => law s y v sx ((eq y v).mpr jv),hit⟩


/-- For a homogeneous target the selected coordinate recovers
    the target itself, up to agreement of the full graphs. -/
theorem particle_space_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (π : X → X → X → X → X)
    (proj : ∀ (T : X → X → X → Prop) a b c d A B C D i l m n,
      T a A i → T b B l → T c C m → T d D n → T (π a b c d) (π A B C D) (π i l m n))
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 H') (power : SectionPower Q e o H' j)
    (cj : rc_count Q e o j)
    (take : ∀ x a b c d, RayLaw Q e o (fun u z => K u e z) x a b c d → H' x (π a b c d))
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (matchValue : ∀ x z a b c d, F' x z → RayLaw Q e o F' x a b c d → SameRow Q (π a b c d) z) : 𝒮 F' := by
  have columns := particle_space_columns w kc lp two three π space mem power cj take
  obtain ⟨G',gg,read⟩ := particle_space_span w π proj space.2.1 columns sec
  have sec' := space.1 _ gg
  refine space.2.2.1 _ _ gg ?_
  intro x z
  obtain ⟨a,b,c,d,law,hit⟩ := read x
  constructor
  · intro gz
    obtain ⟨y,fy⟩ := (particle_span w kc two three sec x).1
    exact particle_section_rows w kc sec fy (am_trans (am_rev (matchValue _ _ _ _ _ _ fy law))
      (particle_section_single w kc two three sec' hit gz))
  exact fun fz => particle_section_rows w kc sec' hit (matchValue _ _ _ _ _ _ fz law)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSectorPair
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- Separate opposite samples inside an arbitrary linear family.
    The proof of particle_bisect only needs the two closure rules. -/
theorem particle_linear_pair (w : rw_marked Q e o f M D₀ P)
    (lin : LinearFamily Q e o 𝒮) (st : IntrinsicSum Q s t o) (rs : Aligned Q e s) (ns : ¬ SameRow Q s o)
    (left : 𝒮 F')
    (right : 𝒮 G') :
    ∃ U V, 𝒮 U ∧
      𝒮 V ∧
      ∀ x a b k l y z, F' x y → G' x z → am_mul Q e o s b k → am_mul Q e o t b l →
        IntrinsicSum Q a k y → IntrinsicSum Q a l z → U x a ∧ V x b := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨d,ee⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨h,rh,_,_,_,hd,_⟩ :=
    am_inverse w (an_sum_axis w am_unit am_unit ee) (ri_two_live w ee)
  obtain ⟨r,rr,_,_,_,rS,_⟩ := am_inverse w rs ns
  obtain ⟨n,en,_⟩ := g.inverse e
  have rn := am_star_axis w (an_self w en)
  let U := SectionScale Q e o h (SectionAdd Q F' G')
  let V := SectionScale Q e o r (SectionAdd Q (SectionScale Q e o n U) F')
  have got : 𝒮 U := lin.1 _ _ rh (lin.2 _ _ left right)
  refine ⟨U,V,got,lin.1 _ _ rr (lin.2 _ _ (lin.1 _ _ rn got) left),?_⟩
  have undo : ∀ {u v a b}, am_mul Q e o u v e → am_mul Q e o v a b →
      am_mul Q e o u b a := by
    intro u v a b uv va
    obtain ⟨c,ub,_⟩ := am_total w (ad_axis w uv) b
    exact am_move w ub am_refl am_refl (am_rev (am_assoc w uv va am_one_left ub))
  intro x a b k l y z fy gz sb tb ak al
  obtain ⟨m,aa⟩ := g.reversible.toProbeSum.total a a
  have kl := ad_right w g st sb tb am_zero_left
  have yz := raq_medial w aa kl ak al (zero m).2
  have ua : U x a := ⟨m,⟨y,z,fy,gz,yz⟩,undo hd ((ri_double w ee).mpr aa)⟩
  obtain ⟨p,na,_⟩ := am_total w rn a
  have ap := ad_right w g en am_one_left na am_zero_left
  have py := az_rotate w (an_swap w ap) ak (zero k).1
  exact ⟨ua,k,⟨p,y,⟨a,ua,na⟩,fy,py⟩,undo rS sb⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSectorPhases
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- Two opposite members of a family separate the even and odd
    responses at their common square. The same two sections work
    for every tuple reported by the relation. -/
theorem particle_phase_pair (w : rw_marked Q e o f M D₀ P)
    (lin : LinearFamily Q e o 𝒮) (R : X → X → X → X → X → Prop)
    (family : ∀ s, NormAt Q e o s e → ∃ F, 𝒮 F ∧
      ∀ x a b c d, R x a b c d → ∃ z, F x z ∧ RayValue Q e o s a b c d z)
    (us : NormAt Q e o s e) (up : NormAt Q e o p e)
    (sp : IntrinsicSum Q s p o) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s n) :
    ∃ G H, 𝒮 G ∧ 𝒮 H ∧
      ∀ x a b c d, R x a b c d →
        ∃ g h k l, G x g ∧ H x h ∧ am_mul Q e o n c k ∧ am_mul Q e o n d l ∧
          IntrinsicSum Q a k g ∧ IntrinsicSum Q b l h := by
  have rs := ad_axis w ss
  obtain ⟨U,left,atS⟩ := family s us
  obtain ⟨V,right,atP⟩ := family p up
  obtain ⟨G,H,gg,hh,split⟩ := particle_linear_pair w lin sp rs ns left right
  refine ⟨G,H,gg,hh,?_⟩
  intro x a b c d hit
  obtain ⟨y,uy,sy⟩ := atS x a b c d hit
  obtain ⟨z,vz,pz⟩ := atP x a b c d hit
  obtain ⟨k,l,g,h,_,_,nc,nd,ak,bl,sh,ph,gy,gz⟩ := particle_ray_factor w sp ss sy pz
  obtain ⟨gx,hx⟩ := split x g h _ _ y z uy vz sh ph gy gz
  exact ⟨g,h,k,l,gx,hx,nc,nd,ak,bl⟩


/-- If each unit phase evaluation of a cubic family occurs in the
    section span, every coefficient is realized there as a section.
    Only the unit, a quarter turn and their opposites are needed. -/
theorem particle_phase_family (w : rw_marked Q e o f M D₀ P) (hi : Turn Q e o i)
    (lin : LinearFamily Q e o 𝒮) (R : X → X → X → X → X → Prop)
    (family : ∀ s, NormAt Q e o s e → ∃ F, 𝒮 F ∧
      ∀ x a b c d, R x a b c d → ∃ z, F x z ∧ RayValue Q e o s a b c d z) :
    ∃ A' B' C' D' : X → X → Prop,
      𝒮 A' ∧ 𝒮 B' ∧
      𝒮 C' ∧ 𝒮 D' ∧
      ∀ x a b c d, R x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d := by
  obtain ⟨p,_,star,_⟩ := am_star_total w (turn_axis w hi)
  obtain ⟨ip,unit⟩ := turn_star w hi star
  obtain ⟨n,en,ii⟩ := hi
  obtain ⟨z,nn,_⟩ := am_total w (am_star_axis w (an_self w en)) n
  have nz := ad_right w (an_group w) en am_one_left nn am_zero_left
  have un : NormAt Q e o n e := ⟨n,an_self w en,am_move w nn am_refl am_refl (an_unique w nz (an_swap w en))⟩
  have ni : ¬ SameRow Q i o := fun io =>
    am_one_live w ((am_zero w (an_square_inverse w en ii ip)).mpr (.inl io))
  obtain ⟨G,H,gg,hh,plus⟩ := particle_phase_pair w lin R family ⟨e,am_star_one,am_one_left⟩ un en (am_one_live w) am_one_left
  obtain ⟨U,V,uu,vv,minus⟩ := particle_phase_pair w lin R family
    ⟨p,star,unit⟩ ⟨i,am_star_rev w star,am_reverse w unit⟩ ip ni ii
  obtain ⟨A',C',aa,cc,even⟩ := particle_linear_pair w lin en am_unit (am_one_live w) gg uu
  obtain ⟨B',D',bb,dd,odd⟩ := particle_linear_pair w lin en am_unit (am_one_live w) hh vv
  refine ⟨A',B',C',D',aa,bb,cc,dd,?_⟩
  intro x a b c d hit
  obtain ⟨g,h,_,_,gx,hx,ec,ed,ac,bd⟩ := plus x a b c d hit
  obtain ⟨u,v,_,_,ux,vx,nc,nd,ac',bd'⟩ := minus x a b c d hit
  obtain ⟨ax,cx⟩ := even x a c _ _ g u gx ux ec nc ac ac'
  obtain ⟨bx,dx⟩ := odd x b d _ _ h v hx vx ed nd bd bd'
  exact ⟨ax,bx,cx,dx⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTransverseRead
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- On the affine slice, turning the second axis through the
    unit phases extracts the constant term as an actual member.
    It remains a whole section, defined away from the slice too. -/
theorem particle_transverse_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F')
    (chart : SectionChart Q e o f F' a b c d) :
    ∃ G', 𝒮 G' ∧ ∀ s x, FramePoint Q e o f x e s → G' x a := by
  let test := fun x A B C D => ∃ s p q, FramePoint Q e o f x e s ∧ SameRow Q a A ∧
    am_mul Q e o s s p ∧ am_mul Q e o s p q ∧ am_mul Q e o s b B ∧
    am_mul Q e o p c C ∧ am_mul Q e o q d D
  have family : ∀ i, NormAt Q e o i e → ∃ G', 𝒮 G' ∧
      ∀ x A B C D, test x A B C D → ∃ z, G' x z ∧ RayValue Q e o i A B C D z := by
    intro i unit
    obtain ⟨R',kr,lr,_,act⟩ := particle_transverse w kc lp unit
    obtain ⟨G',gg,read⟩ := particle_space_pull space kr lr mem
    refine ⟨G',gg,?_⟩
    rintro x A B C D ⟨s,p,q,point,aa,ss,sp,sb,pc,qd⟩
    obtain ⟨y,xy⟩ := kr.total x
    obtain ⟨_,_,prod⟩ := unit
    obtain ⟨h,ih,_⟩ := am_total w (ad_axis w prod) s
    obtain ⟨z,fz,ray⟩ := chart h y (act _ _ _ _ _ xy point ih)
    exact ⟨z,(read x y z xy).mpr fz,particle_ray_rows w
      (particle_dilate w ss sp sb pc qd (ad_axis w prod) ih ray) ⟨aa,am_refl,am_refl,am_refl⟩⟩
  obtain ⟨_,turn⟩ := turn_exists w
  obtain ⟨G',_,_,_,gg,_,_,_,take⟩ := particle_phase_family w turn space.2.1 test family
  refine ⟨G',gg,?_⟩
  intro s x point
  have rs := point.2.1
  obtain ⟨p,ss,_⟩ := am_total w rs s
  obtain ⟨q,sp,_⟩ := am_total w rs p
  obtain ⟨_,sb,_⟩ := am_total w rs b
  obtain ⟨_,pc,_⟩ := am_total w (am_closed w ss rs) c
  obtain ⟨_,qd,_⟩ := am_total w (am_closed w sp (am_closed w ss rs)) d
  exact (take x a _ _ _ ⟨s,p,q,point,am_refl,ss,sp,sb,pc,qd⟩).1


theorem particle_unit_slice (w : rw_marked Q e o f M D₀ P) :
    FramePoint Q e o f e e o :=
  ⟨am_unit,am_null w,o,am_zero_left,((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2⟩


theorem particle_flat_chart (w : rw_marked Q e o f M D₀ P)
    (flat : ∀ s x, FramePoint Q e o f x e s → F' x a) :
    SectionChart Q e o f F' a o o o := by
  intro s x point
  have rs := point.2.1
  obtain ⟨_,ss,_⟩ := am_total w rs s
  have pz := am_zero_right w (am_closed w ss rs)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨a,flat s x point,_,o,o,a,o,o,ss,pz,pz,(zero a).2,(zero o).1,
    am_zero_right w rs,(zero a).2⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePowerSpace
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- Every simultaneous symmetry transports each order into itself.
    The scalar compatibility is a consequence of table preservation. -/
theorem particle_power_space (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (j : X) :
    SharedSpace Q e o K L (PowerSpace Q e o K j) := by
  refine ⟨fun _ h => h.1,⟨?_,?_⟩,?_,?_⟩
  · rintro a F' ra ⟨sec,power⟩
    refine ⟨fun _ col mul add eq => mul a _ ra (sec _ col mul add eq),?_⟩
    rintro s x y z sx ⟨m,fm,am⟩
    obtain ⟨u,v,su,um,fy⟩ := power _ _ _ _ sx fm
    obtain ⟨_,uz,_⟩ := am_total w (ad_axis w um) z
    exact ⟨u,_,su,uz,v,fy,raq_cross w um am uz⟩
  · rintro F' G' ⟨sec,power⟩ ⟨sec',power'⟩
    refine ⟨fun _ col mul add eq => add _ _ (sec _ col mul add eq) (sec' _ col mul add eq),?_⟩
    rintro s x y z sx ⟨m,p,fm,gp,mp⟩
    obtain ⟨u,_,su,um,fy⟩ := power _ _ _ _ sx fm
    obtain ⟨_,_,sv,vp,gy⟩ := power' _ _ _ _ sx gp
    obtain ⟨v,uz,_⟩ := am_total w (ad_axis w um) z
    exact ⟨u,v,su,uz,_,_,fy,gy,ag_distrib w mp um
      (am_move w vp (rpow_unique w sv su) am_refl am_refl) uz⟩
  · rintro F' G' ⟨sec,power⟩ same
    refine ⟨fun _ col mul add eq => eq _ _ (sec _ col mul add eq) same,?_⟩
    intro s x y z sx hit
    obtain ⟨_,v,su,uz,fy⟩ := power _ _ _ _ sx ((same x z).mpr hit)
    exact ⟨_,v,su,uz,(same y v).mp fy⟩
  rintro R' F' G' kr _ ⟨sec,power⟩ mv
  have pull := section_pull (B:=fun _ => True) kr (fun _ => Iff.rfl) sec
  refine ⟨fun _ col mul add eq => eq _ _ (pull.1 _ col mul add eq)
    (fun x z => (section_graph kr mv x z).symm),?_⟩
  intro s x y z sx hit
  obtain ⟨a,ax⟩ := kr.onto x
  obtain ⟨b,by'⟩ := kr.onto y
  have sa := (hs_action_linear w kc lp (hs_action_reverse kr)).2.2.2 ax by' sx
  obtain ⟨u,v,su,uz,fb⟩ := power _ _ _ _ sa ((mv ax z).mpr hit)
  exact ⟨u,v,su,uz,(mv by' v).mp fb⟩


theorem particle_space_both (first : SharedSpace Q e o K L 𝒮)
    (second : SharedSpace Q e o K L 𝒯) :
    SharedSpace Q e o K L (fun F' => 𝒮 F' ∧ 𝒯 F') :=
  ⟨fun _ h => first.1 _ h.1,
    ⟨fun _ _ ra h => ⟨first.2.1.1 _ _ ra h.1,second.2.1.1 _ _ ra h.2⟩,
     fun _ _ h g => ⟨first.2.1.2 _ _ h.1 g.1,second.2.1.2 _ _ h.2 g.2⟩⟩,
    fun _ _ h eq => ⟨first.2.2.1 _ _ h.1 eq,second.2.2.1 _ _ h.2 eq⟩,
    fun _ _ _ kr lr h mv => ⟨first.2.2.2 _ _ _ kr lr h.1 mv,second.2.2.2 _ _ _ kr lr h.2 mv⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAxisGenerate
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- A live homogeneous member suffices to include every section
    of this order which is constant on the unit slice. The action
    used to isolate the axis does not assume an invariant axis. -/
theorem particle_axis_generate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F') (power : SectionPower Q e o F' j)
    (hit : F' x z) (nz : ¬ SameRow Q z o)
    (target : PowerSpace Q e o K j H') (flat : ∀ s x, FramePoint Q e o f x e s → H' x h) : 𝒮 H' := by
  have sec := space.1 _ mem
  have order : SectionOrder Q e o K j := ⟨F',sec,⟨x,z,hit,nz⟩,power⟩
  have both := particle_space_both space (particle_power_space w kc lp j)
  obtain ⟨G',y,gg,ey,ny⟩ := particle_at_unit w kc lp two three both ⟨mem,sec,power⟩ power hit nz
  obtain ⟨a,b,c,d,ra,_,_,_,chart,_,_⟩ := particle_chart_complete w kc two three four order gg.2.1 gg.2.2
  obtain ⟨v,ev,ray⟩ := chart o e (particle_unit_slice w)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have blank : RayValue Q e o o a b c d a :=
    ⟨o,o,o,a,b,o,am_zero_left,am_zero_left,am_zero_left,(zero a).2,(zero b).2,am_zero_left,(zero a).2⟩
  have ya := am_trans (particle_section_single w kc two three gg.2.1 ey ev) (particle_ray_same w ray blank)
  obtain ⟨u,ru,_,_,_,ua,_⟩ := am_inverse w ra (fun ao => ny (am_trans ya ao))
  obtain ⟨I',ii,fixed⟩ := particle_transverse_read w kc lp both gg chart
  have rh := particle_section_aligned w kc target.1 (flat o e (particle_unit_slice w))
  obtain ⟨p,hu,_⟩ := am_total w rh u
  have pa := am_compose w hu ua (am_one_right w rh)
  have scaled := both.2.1.1 p I' (ad_axis w pa) ii
  have slice : ∀ s x, FramePoint Q e o f x e s → SectionScale Q e o p I' x h :=
    fun s x pt => ⟨a,fixed s x pt,pa⟩
  obtain ⟨_,_,_,_,_,_,_,_,read,_,test⟩ :=
    particle_chart_complete w kc two three four order scaled.2.1 scaled.2.2
  have rows := particle_chart_unique w kc two three scaled.2.1 read (particle_flat_chart w slice)
  exact space.2.2.1 _ _ scaled.1
    ((test H' target.1 target.2 h o o o (particle_flat_chart w flat)).mpr rows)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleGenerate
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- One live homogeneous section generates the entire scaling
    order under joint motions, addition and scalar multiplication. -/
theorem particle_generate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F') (power : SectionPower Q e o F' j)
    (hit : F' x z) (nz : ¬ SameRow Q z o)
    (target : PowerSpace Q e o K j G') : 𝒮 G' := by
  have order : SectionOrder Q e o K j := ⟨F',space.1 _ mem,⟨x,z,hit,nz⟩,power⟩
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,_,_,_,_,take⟩ := particle_reference w kc two three
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have flat : ∀ s y, FramePoint Q e o f y e s → A' y e ∧ B' y t ∧ C' y t ∧ D' y e := by
    rintro s y ⟨_,_,_,sf,ey⟩
    exact take y e t t e (particle_column_law w kc two three (ap_coordinates w ey sf am_unit).1
      am_one_left am_one_left (am_one_right w rt) (am_one_right w rt))
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · have mem' : 𝒮 A' := particle_axis_generate w kc lp two three four space mem
      (particle_power_rows w power jo) hit nz ⟨aa,pa⟩ (fun _ _ pt => (flat _ _ pt).1)
    exact particle_space_recover w kc lp two three (fun x _ _ _ => x)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ x _ _ _ => x)
      space mem' pa (rc_null am_refl)
      (fun _ _ _ _ _ law => (take _ _ _ _ _ law).1) target.1
      (fun _ _ _ _ _ _ val law => (particle_pure_coeff w kc two three target.1 val law).1
        (particle_power_rows w target.2 jo))
  · have mem' : 𝒮 B' := particle_axis_generate w kc lp two three four space mem
      (particle_power_rows w power je) hit nz ⟨bb,pb⟩ (fun _ _ pt => (flat _ _ pt).2.1)
    exact particle_space_recover w kc lp two three (fun _ x _ _ => x)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ _ => x)
      space mem' pb (count_one w)
      (fun _ _ _ _ _ law => (take _ _ _ _ _ law).2.1) target.1
      (fun _ _ _ _ _ _ val law => (particle_pure_coeff w kc two three target.1 val law).2.1
        (particle_power_rows w target.2 je))
  · have mem' : 𝒮 C' := particle_axis_generate w kc lp two three four space mem
      (particle_power_rows w power jr) hit nz ⟨cc,pc⟩ (fun _ _ pt => (flat _ _ pt).2.2.1)
    exact particle_space_recover w kc lp two three (fun _ _ x _ => x)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ => x)
      space mem' pc (rc_succ (count_one w) two)
      (fun _ _ _ _ _ law => (take _ _ _ _ _ law).2.2.1) target.1
      (fun _ _ _ _ _ _ val law => (particle_pure_coeff w kc two three target.1 val law).2.2.1
        (particle_power_rows w target.2 jr))
  have mem' : 𝒮 D' := particle_axis_generate w kc lp two three four space mem
    (particle_power_rows w power jt) hit nz ⟨dd,pd⟩ (fun _ _ pt => (flat _ _ pt).2.2.2)
  exact particle_space_recover w kc lp two three (fun _ _ _ x => x)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x => x)
    space mem' pd (rc_succ (rc_succ (count_one w) two) three)
    (fun _ _ _ _ _ law => (take _ _ _ _ _ law).2.2.2) target.1
    (fun _ _ _ _ _ _ val law => (particle_pure_coeff w kc two three target.1 val law).2.2.2
      (particle_power_rows w target.2 jt))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSectorSplit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- Whole-point unit phases already suffice to split every member.
    The four projected graphs are members of the original family. -/
theorem particle_space_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F')
    (aa : SectionSpan Q e o (fun _ => True) K A') (bb : SectionSpan Q e o (fun _ => True) K B')
    (cc : SectionSpan Q e o (fun _ => True) K C') (dd : SectionSpan Q e o (fun _ => True) K D')
    (parts : RayParts Q e o F' A' B' C' D') :
    𝒮 A' ∧ 𝒮 B' ∧ 𝒮 C' ∧ 𝒮 D' := by
  obtain ⟨i,hi⟩ := turn_exists w
  have sec := space.1 F' mem
  have all : ∀ s, NormAt Q e o s e → ∃ G', 𝒮 G' ∧
      ∀ x a b c d, RayLaw Q e o F' x a b c d → ∃ z, G' x z ∧ RayValue Q e o s a b c d z := by
    rintro s ⟨t',star,prod⟩
    have kr : TableAction K (am_mul Q e o s) :=
      (hs_phase_central w kc lp star prod (R:=am_mul Q e o s) (fun _ _ => Iff.rfl)).1
    have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
    obtain ⟨G',gg,move⟩ := particle_space_pull space kr ((hs_same_group sol _).2.mp kr) mem
    refine ⟨G',gg,?_⟩
    intro x a b c d ray
    obtain ⟨y,sx,_⟩ := am_total w (ad_axis w prod) x
    obtain ⟨z,fz⟩ := (particle_span w kc two three sec y).1
    exact ⟨z,(move x y z sx).mpr fz,ray s y z sx fz⟩
  obtain ⟨_,_,_,_,gg,hh,ii,jj,take⟩ :=
    particle_phase_family w hi space.2.1 (RayLaw Q e o F') all
  obtain ⟨ga,hb,ic,jd⟩ := particle_parts_unique w kc two three sec (space.1 _ gg)
    (space.1 _ hh) (space.1 _ ii) (space.1 _ jj) aa bb cc dd take parts
  exact ⟨space.2.2.1 _ _ gg ga,space.2.2.1 _ _ hh hb,
    space.2.2.1 _ _ ii ic,space.2.2.1 _ _ jj jd⟩


/-- A live family contains a live homogeneous section. Only four
    actual values need to be checked for blankness. -/
theorem particle_space_live (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (space : SharedSpace Q e o K L 𝒮) (live : LiveFamily Q o 𝒮) :
    ∃ j F' x z, 𝒮 F' ∧ SectionPower Q e o F' j ∧ F' x z ∧ ¬ SameRow Q z o := by
  obtain ⟨F',x,z,mem,hit,nz⟩ := live
  obtain ⟨_,turn⟩ := turn_exists w
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,take,_⟩ :=
    particle_components w kc two three (space.1 F' mem) turn
  obtain ⟨sa,sb,sc,sd⟩ := particle_space_split w kc lp two three space mem aa bb cc dd take
  obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three (space.1 _ mem) x).2
  obtain ⟨ax,bx,cx,dx⟩ := take _ _ _ _ _ law
  rcases particle_ray_live w nz (law e x z am_one_left hit) with na|nb|nc|nd
  · exact ⟨o,A',x,a,sa,pa,ax,na⟩
  · exact ⟨e,B',x,b,sb,pb,bx,nb⟩
  · exact ⟨r,C',x,c,sc,pc,cx,nc⟩
  exact ⟨t,D',x,d,sd,pd,dx,nd⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAtoms
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- A shared invariant family is minimal and live exactly when
    it consists of all sections with one attainable scaling law. -/
theorem particle_atoms (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    SharedAtom Q e o K L 𝒮 ↔
      ∃ j, SectionOrder Q e o K j ∧ ∀ F', 𝒮 F' ↔ PowerSpace Q e o K j F' := by
  constructor
  · rintro ⟨space,live,minimal⟩
    obtain ⟨j,F',x,z,mem,power,hit,nz⟩ := particle_space_live w kc lp two three space live
    have sec := space.1 _ mem
    have all : ∀ G', PowerSpace Q e o K j G' → 𝒮 G' :=
      fun _ => particle_generate w kc lp two three four space mem power hit nz
    have back := minimal _ (particle_power_space w kc lp j) ⟨F',x,z,⟨sec,power⟩,hit,nz⟩ all
    exact ⟨j,⟨F',sec,⟨x,z,hit,nz⟩,power⟩,fun G' => ⟨back G',all G'⟩⟩
  rintro ⟨j,⟨F',sec,⟨x,z,hit,nz⟩,power⟩,same⟩
  have base := particle_power_space w kc lp j
  refine ⟨⟨fun G' h => ((same G').mp h).1,
    ⟨fun _ _ ra h => (same _).mpr (base.2.1.1 _ _ ra ((same _).mp h)),
      fun _ _ h g => (same _).mpr (base.2.1.2 _ _ ((same _).mp h) ((same _).mp g))⟩,
    fun _ _ h eq => (same _).mpr (base.2.2.1 _ _ ((same _).mp h) eq),
    fun _ _ _ kr lr h mv => (same _).mpr (base.2.2.2 _ _ _ kr lr ((same _).mp h) mv)⟩,
    ⟨F',x,z,(same _).mpr ⟨sec,power⟩,hit,nz⟩,?_⟩
  rintro 𝒯 sub ⟨G',y,v,mem,gv,nv⟩ within H' hh
  exact particle_generate w kc lp two three four sub mem
    ((same _).mp (within _ mem)).2 gv nv ((same H').mp hh)


/-- One live evaluation cannot belong to two different orders.
    Double its input and use faithfulness of the recovered powers. -/
theorem particle_order_separate (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : PowerSpace Q e o K j F') (second : PowerSpace Q e o K n F')
    (hit : F' x z) (nz : ¬ SameRow Q z o) : SameRow Q j n := by
  obtain ⟨_,rx,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) x
  obtain ⟨_,_,ra,az,va⟩ := first.2 _ _ _ _ rx hit
  obtain ⟨_,_,rb,bz,vb⟩ := second.2 _ _ _ _ rx hit
  have rz := particle_section_aligned w kc first.1 hit
  have eq := particle_section_single w kc two three first.1 va vb
  exact (rpow_faithful w two ra rb).mp
    ((am_cancel w nz (aq_comm w az rz) (aq_comm w bz rz)).mpr eq)


theorem particle_sector_equal (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (order : SectionOrder Q e o K j) :
    (∀ F', PowerSpace Q e o K j F' ↔ PowerSpace Q e o K n F') ↔ SameRow Q j n := by
  constructor
  · intro eq
    obtain ⟨F',sec,⟨_,_,hit,nz⟩,power⟩ := order
    have first : PowerSpace Q e o K j F' := ⟨sec,power⟩
    exact particle_order_separate w kc two three first ((eq F').mp first) hit nz
  intro jn F'
  exact ⟨fun h => ⟨h.1,particle_power_rows w h.2 jn⟩,
    fun h => ⟨h.1,particle_power_rows w h.2 (am_rev jn)⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFourAtoms
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- All four minimal spaces occur. No two have the same
    membership, and every live minimal space is one of them. -/
theorem particle_four_atoms (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    SharedAtom Q e o K L (PowerSpace Q e o K o) ∧
    SharedAtom Q e o K L (PowerSpace Q e o K e) ∧
    SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
    SharedAtom Q e o K L (PowerSpace Q e o K t) ∧
    (¬ ∀ F', PowerSpace Q e o K o F' ↔ PowerSpace Q e o K e F') ∧
    (¬ ∀ F', PowerSpace Q e o K o F' ↔ PowerSpace Q e o K r F') ∧
    (¬ ∀ F', PowerSpace Q e o K o F' ↔ PowerSpace Q e o K t F') ∧
    (¬ ∀ F', PowerSpace Q e o K e F' ↔ PowerSpace Q e o K r F') ∧
    (¬ ∀ F', PowerSpace Q e o K e F' ↔ PowerSpace Q e o K t F') ∧
    (¬ ∀ F', PowerSpace Q e o K r F' ↔ PowerSpace Q e o K t F') ∧
    ∀ 𝒮, SharedAtom Q e o K L 𝒮 →
      (∀ F', 𝒮 F' ↔ PowerSpace Q e o K o F') ∨
      (∀ F', 𝒮 F' ↔ PowerSpace Q e o K e F') ∨
      (∀ F', 𝒮 F' ↔ PowerSpace Q e o K r F') ∨
      (∀ F', 𝒮 F' ↔ PowerSpace Q e o K t F') := by
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have oe := roc_next w zero
  have er := roc_next w two
  have rt := roc_next w three
  have s₀ : SectionOrder Q e o K o := (particle_spectrum w kc two three).mpr (.inl am_refl)
  have s₁ : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  have s₂ : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
  have s₃ : SectionOrder Q e o K t := (particle_spectrum w kc two three).mpr (.inr (.inr (.inr am_refl)))
  have make : ∀ {j}, SectionOrder Q e o K j → SharedAtom Q e o K L (PowerSpace Q e o K j) :=
    fun {_} order => (particle_atoms w kc lp two three four).mpr ⟨_,order,fun _ => Iff.rfl⟩
  have sep : ∀ {j n}, SectionOrder Q e o K j → ro_less Q e o j n →
      ¬ ∀ F', PowerSpace Q e o K j F' ↔ PowerSpace Q e o K n F' :=
    fun {_ _} order lt eq => ro_strict w lt ((particle_sector_equal w kc two three order).mp eq)
  refine ⟨make s₀,make s₁,make s₂,make s₃,sep s₀ oe,sep s₀ (ro_trans w oe er),
    sep s₀ (ro_trans w oe (ro_trans w er rt)),sep s₁ er,sep s₁ (ro_trans w er rt),sep s₂ rt,?_⟩
  intro 𝒮 atom
  obtain ⟨j,order,same⟩ := (particle_atoms w kc lp two three four).mp atom
  have move : ∀ {n}, SameRow Q j n → ∀ F', 𝒮 F' ↔ PowerSpace Q e o K n F' :=
    fun {_} jn F' => (same F').trans ((particle_sector_equal w kc two three order).mpr jn F')
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · exact .inl (move jo)
  · exact .inr (.inl (move je))
  · exact .inr (.inr (.inl (move jr)))
  exact .inr (.inr (.inr (move jt)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSectorBlank
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- A nonempty invariant space contains the blank section,
    which has every attainable scaling law. -/
theorem particle_space_blank (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F') (cj : rc_count Q e o j) :
    ∃ G', 𝒮 G' ∧ PowerSpace Q e o K j G' ∧ ∀ x, G' x o := by
  let G' := SectionScale Q e o o F'
  have gg : 𝒮 G' := space.2.1.1 _ _ (am_null w) mem
  have blank : ∀ x, G' x o := by
    intro x
    obtain ⟨_,hit⟩ := (particle_span w kc two three (space.1 _ mem) x).1
    exact ⟨_,hit,am_zero_left⟩
  have sec := space.1 _ gg
  refine ⟨G',gg,⟨sec,?_⟩,blank⟩
  intro s x y z sx hit
  obtain ⟨p,rp,pow,_⟩ := rpow_total w (ad_axis w sx) cj
  have oz := particle_section_single w kc two three sec (blank x) hit
  exact ⟨p,o,pow,am_move w (am_zero_right w rp) am_refl oz am_refl,blank y⟩


/-- Four explicit slope observations suffice to find a live value
    or identify the entire homogeneous graph with a blank section. -/
theorem particle_space_test (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (order : SectionOrder Q e o K j)
    (member : PowerSpace Q e o K j F') (test : PowerSpace Q e o K j G')
    (blank : ∀ x, G' x o) :
    (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∨ Equivalent F' G' := by
  obtain ⟨a,b,c,d,_,_,_,_,chart,_,same⟩ :=
    particle_chart_complete w kc two three four order member.1 member.2
  have check : ∀ s, Aligned Q e s →
      (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∨
      ∃ z, RayValue Q e o s a b c d z ∧ RayValue Q e o s o o o o z := by
    intro s rs
    obtain ⟨x,pt⟩ := particle_frame_make w am_unit rs
    obtain ⟨z,hit,ray⟩ := chart s x pt
    rcases ro_cases w z with zo|nz
    · obtain ⟨_,ss,_⟩ := am_total w rs s
      have po := am_zero_right w (am_closed w ss rs)
      have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
      exact .inr ⟨z,ray,_,o,o,o,o,o,ss,po,po,zero,zero,am_zero_right w rs,
        (rc_add_zero w am_refl).mpr (am_rev zo)⟩
    exact .inl ⟨x,z,hit,nz⟩
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨m,em,_⟩ := (an_group w).inverse e
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  have ri := turn_axis w hi
  rcases check e am_unit with live|a₀
  · exact .inl live
  rcases check m (az_diff_axis w am_unit (am_null w) em) with live|a₁
  · exact .inl live
  rcases check i ri with live|a₂
  · exact .inl live
  rcases check p (az_diff_axis w ri (am_null w) ip) with live|a₃
  · exact .inl live
  have flat : SectionChart Q e o f G' o o o o := particle_flat_chart w (fun _ x _ => blank x)
  exact .inr ((same G' test.1 test.2 o o o o flat).mpr (particle_interpolate w hi em ip a₀ a₁ a₂ a₃))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSectorInclusion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- Test inclusion of two invariant spaces by the minimal
    families contained in them. No decision procedure for
    membership in either family is assumed. -/
theorem particle_sector_inclusion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (source : SharedSpace Q e o K L 𝒮) (target : SharedSpace Q e o K L 𝒯)
    (nonempty : ∃ F', 𝒯 F') :
    (∀ F', 𝒮 F' → 𝒯 F') ↔
      ∀ 𝒜, SharedAtom Q e o K L 𝒜 → (∀ F', 𝒜 F' → 𝒮 F') → ∀ F', 𝒜 F' → 𝒯 F' := by
  constructor
  · exact fun sub _ _ inner F' h => sub F' (inner F' h)
  intro test F' mem
  obtain ⟨G',gg⟩ := nonempty
  have take : ∀ {j H'}, SectionOrder Q e o K j → 𝒮 H' → SectionPower Q e o H' j → 𝒯 H' := by
    intro j H' order hh power
    have cj := ((particle_order_range w kc two three four).mp order).1
    obtain ⟨Z',zz,member,blank⟩ := particle_space_blank w kc two three target gg cj
    have here : PowerSpace Q e o K j H' := ⟨source.1 _ hh,power⟩
    rcases particle_space_test w kc two three four order here member blank with ⟨_,_,hit,nz⟩|same
    · have atom : SharedAtom Q e o K L (PowerSpace Q e o K j) :=
        (particle_atoms w kc lp two three four).mpr ⟨j,order,fun _ => Iff.rfl⟩
      exact test _ atom (fun _ => particle_generate w kc lp two three four source hh power hit nz) H' here
    exact target.2.2.1 _ _ zz (fun x z => (same x z).symm)
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,parts,eq,_⟩ :=
    (particle_direct_sum w kc two three).1 F' (source.1 _ mem)
  obtain ⟨sa,sb,sc,sd⟩ := particle_space_split w kc lp two three source mem aa bb cc dd parts
  have ta := take ((particle_spectrum w kc two three).mpr (.inl am_refl)) sa pa
  have tb := take ((particle_spectrum w kc two three).mpr (.inr (.inl am_refl))) sb pb
  have tc := take ((particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))) sc pc
  have td := take ((particle_spectrum w kc two three).mpr (.inr (.inr (.inr am_refl)))) sd pd
  have add := target.2.1.2
  exact target.2.2.1 _ _ (add _ _ (add _ _ ta tc) (add _ _ tb td)) (fun x z => (eq x z).symm)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSectorCensus
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- Use any live member with an observable scaling order as the
    probe. Read both thermal counts without giving a response label. -/
def SectorCensus (Q : X → X → Prop) (e o : X) (𝒮 : (X → X → Prop) → Prop) (h c : X) : Prop :=
  ∃ F' x z j, 𝒮 F' ∧ F' x z ∧ (¬ SameRow Q z o) ∧ SectionPower Q e o F' j ∧
    ProjectionCensus Q e o j h c

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOperatorProduct
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Test multiplication at every evaluation. The three sections
    are separately required to exist in the span by the caller. -/
def SectionProduct (Q : X → X → Prop) (e o : X) (F' G' H' : X → X → Prop) : Prop :=
  ∀ x a b c, F' x a → G' x b → H' x c → am_mul Q e o a b c


/-- Derive the order of an existing product from the two scaling
    laws. Products of arbitrary sections need not be in the span. -/
theorem particle_product_power (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (left : PowerSpace Q e o K i F') (right : PowerSpace Q e o K j G')
    (sec : SectionSpan Q e o (fun _ => True) K H') (mul : SectionProduct Q e o F' G' H')
    (ij : IntrinsicSum Q i j n) : SectionPower Q e o H' n := by
  intro s x y c sx hc
  obtain ⟨a,fa⟩ := (particle_span w kc two three left.1 x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three right.1 x).1
  obtain ⟨d,hd⟩ := (particle_span w kc two three sec y).1
  obtain ⟨p,u,ip,pa,fu⟩ := left.2 _ _ _ _ sx fa
  obtain ⟨q,v,jq,qb,gv⟩ := right.2 _ _ _ _ sx gb
  have ab := mul _ _ _ _ fa gb hc
  have uv := mul _ _ _ _ fu gv hd
  obtain ⟨r,pq,_⟩ := am_total w (rpow_axis w ip) q
  obtain ⟨l,av,_⟩ := am_total w (ad_axis w ab) v
  have qc := particle_reassociate w qb (aq_comm w ab (particle_section_aligned w kc right.1 gb))
    (aq_comm w av (particle_section_aligned w kc right.1 gv))
  exact ⟨r,d,rpow_add w ip jq ij pq,am_compose w pq qc (particle_reassociate w pa av uv),hd⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePhaseGrade
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- The four responses of either orientation of the quarter turn.
    The square is the additive inverse of the unit, and the cube
    agrees with the adjoint of the turn. -/
theorem particle_phase_values (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (hi : Turn Q e o i) :
    ∃ g p, IntrinsicSum Q e g o ∧ IntrinsicSum Q i p o ∧ am_star Q e o i p ∧
      rpow_at Q e o i o e ∧ rpow_at Q e o i e i ∧ rpow_at Q e o i r g ∧ rpow_at Q e o i t p ∧
      (¬ SameRow Q e i) ∧ (¬ SameRow Q e g) ∧ (¬ SameRow Q e p) ∧
      (¬ SameRow Q i g) ∧ (¬ SameRow Q i p) ∧ ¬ SameRow Q g p := by
  have ri := turn_axis w hi
  obtain ⟨p,_,star,_⟩ := am_star_total w ri
  have ip := (turn_star w hi star).1
  obtain ⟨g,eg,ii⟩ := hi
  obtain ⟨v,iv,_⟩ := am_total w ri g
  have vp := an_unique w (an_twice w eg ii ii iv) ip
  have one := rpow_one w ri
  have pair := rpow_succ one two ii
  have cube := rpow_succ pair three (am_move w iv am_refl am_refl vp)
  have no : ¬ am_star Q e o i i := an_no_real_root w eg ii
  have apart : ¬ SameRow Q i p := fun eq => no (am_star_move w star am_refl (am_rev eq))
  have real : ∀ {x}, am_star Q e o x x → (¬ SameRow Q x i) ∧ ¬ SameRow Q x p := by
    intro x self
    exact ⟨fun xi => no (am_star_move w self xi xi),
      fun xp => apart (am_trans (am_rev (am_star_congr w self (am_star_rev w star) xp)) xp)⟩
  have a := real am_star_one
  have b := real (an_self w eg)
  exact ⟨g,p,eg,ip,star,rpow_zero ri,one,pair,cube,a.1,an_distinct w eg,a.2,
    fun ig => b.1 (am_rev ig),apart,b.2⟩


/-- A single turn separates all attained orders. Its fourth power
    cannot be confused with order zero because the compact span
    does not admit order four. -/
theorem particle_phase_distinct (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (hi : Turn Q e o i)
    (left : SectionOrder Q e o K j) (right : SectionOrder Q e o K n)
    (first : rpow_at Q e o i j u) (second : rpow_at Q e o i n v) :
    SameRow Q u v ↔ SameRow Q j n := by
  refine ⟨?_,rpow_congr w first second am_refl⟩
  intro uv
  obtain ⟨g,p,_,_,_,zero,one,pair,cube,ei,eg,ep,ig,ip,gp⟩ := particle_phase_values w two three hi
  have same : ∀ {a b x y}, rpow_at Q e o i a x → rpow_at Q e o i b y →
      SameRow Q j a → SameRow Q n b → SameRow Q x y :=
    fun {_ _ _ _} ax by' ja nb =>
      am_trans (am_rev (rpow_congr w first ax am_refl ja)) (am_trans uv (rpow_congr w second by' am_refl nb))
  rcases (particle_spectrum w kc two three).mp left with jo|je|jr|jt
  · rcases (particle_spectrum w kc two three).mp right with no|ne|nr|nt
    · exact am_trans jo (am_rev no)
    · exact False.elim (ei (same zero one jo ne))
    · exact False.elim (eg (same zero pair jo nr))
    · exact False.elim (ep (same zero cube jo nt))
  · rcases (particle_spectrum w kc two three).mp right with no|ne|nr|nt
    · exact False.elim (ei (am_rev (same one zero je no)))
    · exact am_trans je (am_rev ne)
    · exact False.elim (ig (same one pair je nr))
    · exact False.elim (ip (same one cube je nt))
  · rcases (particle_spectrum w kc two three).mp right with no|ne|nr|nt
    · exact False.elim (eg (am_rev (same pair zero jr no)))
    · exact False.elim (ig (am_rev (same pair one jr ne)))
    · exact am_trans jr (am_rev nr)
    · exact False.elim (gp (same pair cube jr nt))
  · rcases (particle_spectrum w kc two three).mp right with no|ne|nr|nt
    · exact False.elim (ep (am_rev (same cube zero jt no)))
    · exact False.elim (ip (am_rev (same cube one jt ne)))
    · exact False.elim (gp (am_rev (same cube pair jt nr)))
    · exact am_trans jt (am_rev nt)


/-- The response equation for a single scalar defines a shared
    space. This step uses no grading and no special scalar. -/
theorem particle_gain_space (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (i u : X) :
    SharedSpace Q e o K L (fun F' =>
      SectionSpan Q e o (fun _ => True) K F' ∧ SectionGain Q e o F' i u) := by
  refine ⟨fun _ h => h.1,⟨?_,?_⟩,?_,?_⟩
  · rintro a F' ra ⟨sec,gain⟩
    refine ⟨fun _ col mul add eq => mul a _ ra (sec _ col mul add eq),?_⟩
    rintro x y z ix ⟨m,fm,am⟩
    obtain ⟨v,um,fy⟩ := gain _ _ _ ix fm
    obtain ⟨_,uz,_⟩ := am_total w (ad_axis w um) z
    exact ⟨_,uz,v,fy,raq_cross w um am uz⟩
  · rintro F' G' ⟨sec,gain⟩ ⟨sec',gain'⟩
    refine ⟨fun _ col mul add eq => add _ _ (sec _ col mul add eq) (sec' _ col mul add eq),?_⟩
    rintro x y z ix ⟨m,p,fm,gp,mp⟩
    obtain ⟨_,um,fy⟩ := gain _ _ _ ix fm
    obtain ⟨_,up,gy⟩ := gain' _ _ _ ix gp
    obtain ⟨_,uz,_⟩ := am_total w (ad_axis w um) z
    exact ⟨_,uz,_,_,fy,gy,ag_distrib w mp um up uz⟩
  · rintro F' G' ⟨sec,gain⟩ same
    refine ⟨fun _ col mul add eq => eq _ _ (sec _ col mul add eq) same,?_⟩
    intro x y z ix hit
    obtain ⟨v,uz,fy⟩ := gain _ _ _ ix ((same x z).mpr hit)
    exact ⟨v,uz,(same y v).mp fy⟩
  rintro R' F' G' kr _ ⟨sec,gain⟩ mv
  have pull := section_pull (B:=fun _ => True) kr (fun _ => Iff.rfl) sec
  refine ⟨fun _ col mul add eq => eq _ _ (pull.1 _ col mul add eq)
    (fun x z => (section_graph kr mv x z).symm),?_⟩
  intro x y z ix hit
  obtain ⟨a,ax⟩ := kr.onto x
  obtain ⟨b,by'⟩ := kr.onto y
  have ia := (hs_action_linear w kc lp (hs_action_reverse kr)).2.2.2 ax by' ix
  obtain ⟨v,uz,fb⟩ := gain _ _ _ ia ((mv ax z).mpr hit)
  exact ⟨v,uz,(mv by' v).mp fb⟩


/-- On the entire span, measuring a single quarter turn at every
    input detects a full scaling law. Test each minimal family in
    the response space using one live member. The inclusion theorem
    then reassembles all components, including blank ones. -/
theorem particle_phase_grade (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (hi : Turn Q e o i) (order : SectionOrder Q e o K j)
    (sec : SectionSpan Q e o (fun _ => True) K F') :
    SectionPower Q e o F' j ↔ ∃ u, rpow_at Q e o i j u ∧ SectionGain Q e o F' i u := by
  constructor
  · intro power
    have cj := ((particle_order_range w kc two three four).mp order).1
    obtain ⟨u,_,pow,_⟩ := rpow_total w (turn_axis w hi) cj
    exact ⟨u,pow,particle_power_gain w power pow⟩
  rintro ⟨u,pow,gain⟩
  have witness : ∃ G', PowerSpace Q e o K j G' := by
    obtain ⟨G',gg,_,pg⟩ := order
    exact ⟨G',gg,pg⟩
  have includeAll := particle_sector_inclusion w kc lp two three four
    (particle_gain_space w kc lp i u) (particle_power_space w kc lp j) witness
  suffices sub : ∀ G', (SectionSpan Q e o (fun _ => True) K G' ∧ SectionGain Q e o G' i u) →
      PowerSpace Q e o K j G' from (sub F' ⟨sec,gain⟩).2
  apply includeAll.mpr
  intro 𝒜 atom inside G' member
  obtain ⟨n,ord,same⟩ := (particle_atoms w kc lp two three four).mp atom
  obtain ⟨H',x,z,mem,hit,nz⟩ := atom.2.1
  obtain ⟨hh,ph⟩ := (same H').mp mem
  obtain ⟨y,ix,_⟩ := am_total w (turn_axis w hi) x
  obtain ⟨_,_,other,vz,hy⟩ := ph _ _ _ _ ix hit
  obtain ⟨_,uz,hy'⟩ := (inside H' mem).2 _ _ _ ix hit
  have eq := particle_section_single w kc two three hh hy hy'
  have vu := particle_action_cancel w nz (am_move w vz am_refl am_refl eq) uz
  have nj := (particle_phase_distinct w kc two three hi ord order other pow).mp vu
  exact ((particle_sector_equal w kc two three ord).mpr nj G').mp ((same G').mp member)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleGradePhase
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The four observed powers exhaust the live responses of one
    turn. A live member of any gain space supplies a live pure
    component in that very space. -/
theorem particle_phase_live (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∀ i u, Turn Q e o i →
        (LiveFamily Q o (fun F' => SectionSpan Q e o (fun _ => True) K F' ∧ SectionGain Q e o F' i u) ↔
          ∃ j, SectionOrder Q e o K j ∧ rpow_at Q e o i j u) := by
  intro i u hi
  constructor
  · intro live
    obtain ⟨j,F',x,z,⟨sec,gain⟩,power,hit,nz⟩ :=
      particle_space_live w kc lp two three (particle_gain_space w kc lp i u) live
    obtain ⟨y,ix,_⟩ := am_total w (turn_axis w hi) x
    obtain ⟨_,_,pow,vz,hy⟩ := power _ _ _ _ ix hit
    obtain ⟨_,uz,hy'⟩ := gain _ _ _ ix hit
    have eq := particle_section_single w kc two three sec hy hy'
    have vu := particle_action_cancel w nz (am_move w vz am_refl am_refl eq) uz
    exact ⟨j,⟨F',sec,⟨x,z,hit,nz⟩,power⟩,rpow_move w pow am_refl am_refl vu⟩
  rintro ⟨j,⟨F',sec,⟨x,z,hit,nz⟩,power⟩,pow⟩
  exact ⟨F',x,z,⟨sec,particle_power_gain w power pow⟩,hit,nz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleGradeAdjoint
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The reversed product in the adjoint law can be restored
    to its original order for the recovered scalar rows. -/
theorem particle_grade_star_mul (w : rw_marked Q e o f M D₀ P)
    (ha : am_star Q e o a A) (hb : am_star Q e o b B)
    (ab : am_mul Q e o a b x) (other : am_mul Q e o A B y) :
    am_star Q e o x y :=
  am_anti w ha hb ab (aq_comm w other (am_star_axis w (am_star_rev w hb)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePrimitiveReverse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A correspondence defined everywhere that reproduces both tables
    with the two inputs interchanged. No order, adjoint formula,
    orthogonality, choice of phase or partner is prescribed. -/
def ReverseReading (K L : X → X → X → Prop) (R' : X → X → Prop) : Prop :=
  (∀ x, ∃ y, R' x y) ∧
    ∀ {x y u v}, R' x u → R' y v → hs_match K L x y v u


theorem particle_reverse_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (all : ∀ x, ∃ y, R' x y) :
    ReverseReading K L R' ↔
    ∀ {x y u v}, R' x u → R' y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a := by
  constructor
  · intro rev x y u v xu yv a
    have law : hs_reversal Q e o true (hs_extend Q e (am_star Q e o) R') := hs_table_reversal w kc lp all rev.2 true
    have au : hs_extend Q e (am_star Q e o) R' (o,x) (o,u) := ⟨am_null w,am_star_zero,xu⟩
    have bv : hs_extend Q e (am_star Q e o) R' (o,y) (o,v) := ⟨am_null w,am_star_zero,yv⟩
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have lift {p q b : X} (h : ap_value Q e o p q b) :
        hs_form Q e o true (o,p) (o,q) b :=
      ⟨o,o,b,b,am_star_zero,am_zero_left,h,am_refl,(zero b).1⟩
    constructor
    · intro xy
      obtain ⟨b,vu,_⟩ := ap_total w v u
      exact ap_compat w vu am_refl am_refl (hs_unique w (lift vu) ((law au bv a).mp (lift xy)))
    intro vu
    obtain ⟨b,xy,_⟩ := ap_total w x y
    exact ap_compat w xy am_refl am_refl (hs_unique w (lift xy) ((law au bv a).mpr (lift vu)))
  intro flip
  refine ⟨all,?_⟩
  intro x y u v xu yv
  apply hs_match_of_cells w kc lp
  · intro z h
    obtain ⟨a,xy,shift⟩ := (kc _ _ _).mp h
    exact (kc _ _ _).mpr ⟨a,(flip xu yv a).mp xy,shift⟩
  intro z h
  obtain ⟨a,b,c,xy,rest⟩ := (lp _ _ _).mp h
  exact (lp _ _ _).mpr ⟨a,b,c,(flip xu yv a).mp xy,rest⟩


/-- The reversed action adds ordinarily and acts on each scalar
    through its recovered adjoint. -/
theorem particle_reverse_linear (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (rev : ReverseReading K L R') :
    (∀ {x y z u v p}, R' x u → R' y v → R' z p →
      IntrinsicSum Q x y z → IntrinsicSum Q u v p) ∧
    (∀ {x y u v a b}, R' x u → R' y v → am_star Q e o a b →
      am_mul Q e o a x y → am_mul Q e o b u v) := by
  have law : hs_reversal Q e o true (hs_extend Q e (am_star Q e o) R') := hs_table_reversal w kc lp rev.1 rev.2 true
  have all : hs_defined Q e (hs_extend Q e (am_star Q e o) R') := by
    apply hs_extend_total rev.1
    intro a ra
    obtain ⟨b,_,ab,_⟩ := am_star_total w ra
    exact ⟨b,ab⟩
  have rigid := hs_reversing_rigid w law all
  have lift {x y : X} (xy : R' x y) : hs_extend Q e (am_star Q e o) R' (o,x) (o,y) :=
    ⟨am_null w,am_star_zero,xy⟩
  constructor
  · intro x y z u v p xu yv zp xy
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    exact (rigid.2.2.1 (o,x) (o,y) (o,z) (o,u) (o,v) (o,p) (am_null w) (am_null w)
      (lift xu) (lift yv) (lift zp) (zero o).1 xy).2
  intro x y u v a b xu yv ab ax
  exact (rigid.2.2.2 (o,x) (o,y) (o,u) (o,v) a b (am_null w) (lift xu) (lift yv) ab
    ⟨am_zero_right w (am_star_axis w ab),ax⟩).2


/-- Simultaneously reading the common unit on both faces detects
    orthogonality. One face alone can have a cubic ambiguity. -/
theorem particle_unit_cells (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    K x u e ∧ L x u e ↔ ap_value Q e o x u o := by
  have base := ap_zero w o
  have one := ac_unit w base
  constructor
  · rintro ⟨left,right⟩
    exact hs_match_real w base am_star_zero
      ⟨⟨e,one.1,(kc _ _ _).mp left⟩,⟨e,one.2,(lp _ _ _).mp right⟩⟩
  intro xu
  exact ⟨(kc _ _ _).mpr (ac_unit w xu).1,(lp _ _ _).mpr (ac_unit w xu).2⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePrimitiveSquare
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Test the sum of the two inputs. The two diagonal terms vanish,
    leaving a skew relation on the two mixed comparisons. -/
theorem particle_reverse_skew (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (rev : ReverseReading K L R')
    (cells : ∀ x y, R' x y → K x y e ∧ L x y e) :
    ∀ x y u v a b, R' x u → R' y v → ap_value Q e o x v a →
      ap_value Q e o y u b → IntrinsicSum Q a b o := by
  have add : (∀ {x y z u v p}, R' x u → R' y v → R' z p →
      IntrinsicSum Q x y z → IntrinsicSum Q u v p) := (particle_reverse_linear w kc lp rev).1
  have total := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have perp := fun x y h => (particle_unit_cells w kc lp).mp (cells x y h)
  intro x y u v a b xu yv xv yu
  obtain ⟨z,xy⟩ := total x y
  obtain ⟨p,zp⟩ := rev.1 z
  have uv := add xu yv zp xy
  have xp := ah_add_right w (perp x u xu) xv uv (zero a).1
  have yp := ah_add_right w yu (perp y v yv) uv (zero b).2
  obtain ⟨c,ab⟩ := total a b
  have co := ap_unique w (ap_add w xp yp xy ab) (perp z p zp)
  exact (ag_rows w am_refl am_refl co).mp ab


/-- For simultaneous reversal, the two unit cells are equivalent to
    sign reversal on the second application. -/
theorem particle_reverse_square (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (rev : ReverseReading K L R') :
    (∀ x y, R' x y → K x y e ∧ L x y e) ↔
    ∀ x u v, R' x u → R' u v → IntrinsicSum Q x v o := by
  have flip : ∀ {x y u v}, R' x u → R' y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a :=
    (particle_reverse_pair w kc lp rev.1).mp rev
  constructor
  · intro cells x u v xu uv
    obtain ⟨y,xv⟩ := (an_group w).reversible.toProbeSum.total x v
    obtain ⟨p,yp⟩ := rev.1 y
    obtain ⟨a,yx,_⟩ := ap_total w y x
    obtain ⟨b,yv,_⟩ := ap_total w y v
    have ab := particle_reverse_skew w kc lp rev cells u y v p a b uv yp ((flip yp xu a).mp yx) yv
    have yo := (ah_anisotropic w (ah_add_right w yx yv xv ab)).mp am_refl
    exact (ag_rows w am_refl am_refl yo).mp xv
  intro square x u xu
  obtain ⟨v,uv⟩ := rev.1 u
  obtain ⟨a,h,_⟩ := ap_total w x u
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  have va := (flip xu uv a).mp h
  have vb := hs_negate_pair w (square x u v xu uv) ab h
  have aa := (ag_rows w am_refl (ap_unique w vb va) am_refl).mp ab
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ao := ri_half_unique w aa (zero o).1 am_refl
  exact (particle_unit_cells w kc lp).mpr (ap_compat w h am_refl am_refl ao)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePrimitiveOrbit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P R : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f x y a b : X}

/-- Moving a column and a test point together preserves their pairing
    for every representative of the measured value. -/
theorem particle_primitive_move (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kr : TableAction K R) (xy : R x y) :
    ∀ u v, R u v → ∀ a, ap_value Q e o u x a ↔ ap_value Q e o v y a := by
  intro u v uv a
  obtain ⟨move,_⟩ := hs_action_linear w kc lp kr
  refine ⟨fun ux => move uv xy ux,?_⟩
  intro vy
  obtain ⟨_,ux,_⟩ := ap_total w u x
  exact ap_compat w ux am_refl am_refl (ap_unique w (move uv xy ux) vy)


/-- Two labels lie in one orbit of the shared table actions exactly
    when their diagonal pairings have the same row. This includes zero. -/
theorem particle_primitive_orbit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b) :
    (∃ R, TableAction K R ∧ TableAction L R ∧ R x y) ↔ SameRow Q a b := by
  constructor
  · rintro ⟨_,kr,_,xy⟩
    exact ap_unique w ((particle_primitive_move w kc lp kr xy x y xy a).mp xx) yy
  intro ab
  exact (shell_orbit w kc lp xx (y:=y)).2.1.mp (ap_compat w yy am_refl am_refl (am_rev ab))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePrimitivePhase
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The previously recovered perpendicular motion supplies an actual
    reversed action. Its sign law gives the unit cells by the converse. -/
theorem particle_reverse_exists (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e := by
  obtain ⟨R,rot,twice,flip⟩ := hs_perp_exists w
  have rev := (particle_reverse_pair w kc lp (R':=R) rot.1.left).mpr flip
  exact ⟨R,rev,(particle_reverse_square w kc lp rev).mpr (fun _ _ _ h k => twice h k)⟩


theorem particle_reverse_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (rev : ReverseReading K L R')
    (cells : ∀ x y, R' x y → K x y e ∧ L x y e) (uu : ap_value Q e o u u e) (uv : R' u v) :
    PlaneFrame Q e o e u v := by
  have flip : ∀ {x y u v}, R' x u → R' y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a :=
    (particle_reverse_pair w kc lp rev.1).mp rev
  exact ⟨am_one_live w,uu,(flip uv uv e).mp uu,(particle_unit_cells w kc lp).mp (cells u v uv)⟩


/-- One scalar of unit norm can change the orientation of every
    output together. The resulting map still passes both tests. -/
theorem particle_reverse_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (rev : ReverseReading K L R')
    (cells : ∀ x y, R' x y → K x y e ∧ L x y e) (phase : NormAt Q e o a e) :
    ∃ S', ReverseReading K L S' ∧ (∀ x y, S' x y → K x y e ∧ L x y e) ∧
      ∀ x y, S' x y ↔ ∃ z, R' x z ∧ am_mul Q e o a z y := by
  let S := fun x y => ∃ z, R' x z ∧ am_mul Q e o a z y
  obtain ⟨b,ab,prod⟩ := phase
  have ra := ad_axis w prod
  have all : ∀ x, ∃ y, S x y := by
    intro x
    obtain ⟨z,xz⟩ := rev.1 x
    obtain ⟨y,az,_⟩ := am_total w ra z
    exact ⟨y,z,xz,az⟩
  have act := (hs_phase_central w kc lp ab prod (R:=am_mul Q e o a) (fun _ _ => Iff.rfl)).1
  have flip : ∀ {x y u v}, R' x u → R' y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a :=
    (particle_reverse_pair w kc lp rev.1).mp rev
  refine ⟨S,(particle_reverse_pair w kc lp all).mpr ?_,?_,fun _ _ => Iff.rfl⟩
  · rintro x y p q ⟨u,xu,au⟩ ⟨v,yv,av⟩ c
    exact (flip xu yv c).trans (particle_primitive_move w kc lp act au v q av c)
  rintro x y ⟨z,xz,az⟩
  have perp := (particle_unit_cells w kc lp).mp (cells x z xz)
  exact (particle_unit_cells w kc lp).mpr (ah_right w perp ab az am_zero_left)


/-- Every allowed ordered unit pair occurs on a global reversal.
    The construction uses one phase for the whole action. -/
theorem particle_reverse_all (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (uu : ap_value Q e o u u e) :
    PlaneFrame Q e o e u v ↔
    (∃ R', ReverseReading K L R' ∧ (∀ x y, R' x y → K x y e ∧ L x y e) ∧ R' u v) := by
  constructor
  · intro basis
    obtain ⟨R,rev,cells⟩ := particle_reverse_exists w kc lp
    obtain ⟨y,uy⟩ := rev.1 u
    obtain ⟨a,unit,ay⟩ := frame_phase w (particle_reverse_frame w kc lp rev cells uu uy) basis
    obtain ⟨S,other,hits,graph⟩ := particle_reverse_phase w kc lp rev cells unit
    exact ⟨S,other,hits,(graph _ _).mpr ⟨y,uy,ay⟩⟩
  rintro ⟨R,rev,cells,uv⟩
  exact particle_reverse_frame w kc lp rev cells uu uv

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePrimitivePin
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Fixing the image of one unit fixes a whole reversing correspondence
    up to row names. The two independent probes are the unit itself
    and its partner. -/
theorem particle_reverse_pin (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (other : ReverseReading K L S') (hits : ∀ x y, S' x y → K x y e ∧ L x y e)
    (uu : ap_value Q e o u u e) (first : R' u v) (second : S' u v) :
    ∀ x y z, R' x y → S' x z → SameRow Q y z := by
  have basis := particle_reverse_frame w kc lp rev cells uu first
  intro x y z xy xz
  obtain ⟨a,xu,_⟩ := ap_total w x u
  obtain ⟨b,xv,_⟩ := ap_total w x v
  obtain ⟨c,uy,_⟩ := ap_total w u y
  obtain ⟨d,uz,_⟩ := ap_total w u z
  have bc := particle_reverse_skew w kc lp rev cells x u y v b c xy first xv uy
  have bd := particle_reverse_skew w kc lp other hits x u z v b d xz second xv uz
  have cd := an_unique w bc bd
  have vy := ((particle_reverse_pair w kc lp rev.1).mp rev xy first a).mp xu
  have vz := ((particle_reverse_pair w kc lp other.1).mp other xz second a).mp xu
  obtain ⟨p,_,cp,_⟩ := am_star_total w uy.1
  obtain ⟨q,_,aq,_⟩ := am_star_total w vy.1
  exact frame_separates w basis (ap_swap w uy cp) (ap_swap w uz (am_star_move w cp cd am_refl))
    (ap_swap w vy aq) (ap_swap w vz aq)


/-- There is exactly one relative scalar across the whole carrier.
    It has unit norm, and every such scalar can be used. -/
theorem particle_reverse_global (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (other : ReverseReading K L S') (hits : ∀ x y, S' x y → K x y e ∧ L x y e) :
    ∃ a, NormAt Q e o a e ∧
      (∀ x y z, R' x y → S' x z → am_mul Q e o a y z) ∧
      ∀ b, (∀ x y z, R' x y → S' x z → am_mul Q e o b y z) → SameRow Q b a := by
  have ee : ap_value Q e o e e e := ap_scalar w am_unit
  obtain ⟨u,eu⟩ := rev.1 e
  obtain ⟨v,ev⟩ := other.1 e
  have p := particle_reverse_frame w kc lp rev cells ee eu
  have q := particle_reverse_frame w kc lp other hits ee ev
  obtain ⟨a,unit,au⟩ := frame_phase w p q
  obtain ⟨T,third,tests,graph⟩ := particle_reverse_phase w kc lp rev cells unit
  have pin := particle_reverse_pin w kc lp third tests other hits ee ((graph _ _).mpr ⟨u,eu,au⟩) ev
  refine ⟨a,unit,?_,?_⟩
  · intro x y z xy xz
    obtain ⟨b,ay,_⟩ := am_total w (ad_axis w au) y
    have bz := pin _ _ _ ((graph _ _).mpr ⟨y,xy,ay⟩) xz
    exact am_move w ay am_refl am_refl bz
  intro b all
  have nu := fun h => am_one_live w ((ah_anisotropic w p.2.2.1).mpr h)
  exact particle_action_cancel w nu (all e u v eu ev) au

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePrimitiveLabel
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop} {F' : X → X → Prop}
variable {e o f r t : X}

/-- A first-order section is exactly the pairing with one fixed label.
    The frame coefficients are recovered from the section in one direction
    and from the label in the other. This includes the blank section. -/
theorem particle_primitive_label (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    PowerSpace Q e o K e F' ↔ ∃ y, ∀ x z, F' x z ↔ ap_value Q e o x y z := by
  have agree : ∀ G' u v y, SectionSpan Q e o (fun _ => True) K G' →
      PlaneFit Q e o G' (BlockOne Q e o f) u v o o →
      (∀ x a b i j z, FramePoint Q e o f x a b →
        am_mul Q e o a u i → am_mul Q e o b v j → IntrinsicSum Q i j z → ap_value Q e o x y z) →
      ∀ x z, G' x z ↔ ap_value Q e o x y z := by
    intro G' u v y sec fit pair x z
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    obtain ⟨p,gp,read⟩ := fit x a b o o ⟨point,am_refl,am_refl⟩
    obtain ⟨i,au,_⟩ := am_total w point.1 u
    obtain ⟨j,bv,_⟩ := am_total w point.2.1 v
    obtain ⟨s,ij⟩ := (an_group w).reversible.toProbeSum.total i j
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have sum : Blend Q e o a b o o u v o o s :=
      ⟨i,j,o,o,i,j,au,bv,am_zero_left,am_zero_left,(zero i).2,(zero j).2,ij⟩
    have hit := ap_compat w (pair x a b i j s point au bv ij) am_refl am_refl
      (particle_blend_same w sum read)
    exact ⟨fun gz => ap_compat w hit am_refl am_refl (particle_section_single w kc two three sec gp gz),
      fun pz => particle_section_rows w kc sec gp (ap_unique w hit pz)⟩
  constructor
  · rintro ⟨sec,power⟩
    obtain ⟨u,v,ru,rv,fit⟩ := (particle_block_complete w kc two three sec).2.1 power
    obtain ⟨y,pair⟩ := particle_frame_dual w ru rv
    exact ⟨y,agree F' u v y sec fit pair⟩
  rintro ⟨y,label⟩
  obtain ⟨u,v,ru,rv,pair⟩ := particle_frame_pair w y
  obtain ⟨G',sec,power,fit⟩ := (particle_block_realize w kc two three).1 u v ru rv
  have same : Equivalent G' F' := fun x z =>
    (agree G' u v y sec fit pair x z).trans (label x z).symm
  refine ⟨fun S col mul add eq => eq G' F' (sec S col mul add eq) same,?_⟩
  intro s x p z sx fz
  obtain ⟨a,b,sa,az,gb⟩ := power s x p z sx ((same x z).mpr fz)
  exact ⟨a,b,sa,az,(same p b).mp gb⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePrimitiveRead
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_primitive_basis (w : rw_marked Q e o f M D₀ P) :
    PlaneFrame Q e o e e f := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨am_one_live w,ap_scalar w am_unit,(ap_coordinates w (zero f).1 am_one_left (am_null w)).2,
    (ap_coordinates w (zero e).2 am_zero_left am_unit).2⟩


/-- The label of a primitive section is unique as a row. -/
theorem particle_label_unique (w : rw_marked Q e o f M D₀ P)
    (left : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (right : ∀ x a, F' x a ↔ ap_value Q e o x v a) :
    SameRow Q u v := by
  have same (x : X) : ∃ b, ap_value Q e o u x b ∧ ap_value Q e o v x b := by
    obtain ⟨a,xu,_⟩ := ap_total w x u
    obtain ⟨b,_,ab,_⟩ := am_star_total w xu.1
    exact ⟨b,ap_swap w xu ab,ap_swap w ((right x a).mp ((left x a).mpr xu)) ab⟩
  obtain ⟨_,ue,ve⟩ := same e
  obtain ⟨_,uf,vf⟩ := same f
  exact frame_separates w (particle_primitive_basis w) ue ve uf vf

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePrimitivePerp
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f y z : X}

/-- Every nonzero perpendicular label spans the whole perpendicular line.
    Against a frame completed at y, the first reading vanishes and the
    second recovers a scalar multiple of its companion. The coefficient
    of the given nonzero label is live, so it can replace the companion. -/
theorem particle_primitive_perp (w : rw_marked Q e o f M D₀ P)
    (ny : ¬ SameRow Q y o) (nz : ¬ SameRow Q z o)
    (yz : ap_value Q e o y z o) (x : X) :
    ap_value Q e o y x o ↔ ∃ a, am_mul Q e o a z x := by
  constructor
  · intro yx
    obtain ⟨n,yy,_⟩ := ap_total w y y
    have live := fun no => ny ((ah_anisotropic w yy).mp no)
    obtain ⟨v,basis,_⟩ := frame_complete w yy live
    have along : ∀ p, ap_value Q e o y p o → ∃ b, am_mul Q e o b v p := by
      intro p yp
      obtain ⟨c,pv,_⟩ := ap_total w p v
      obtain ⟨b,bn⟩ := ap_divide w yy.1 pv.1 live
      obtain ⟨u,bv,_⟩ := am_total w (ad_axis w bn) v
      have vy := ap_swap w basis.2.2.2 am_star_zero
      have uy := ap_linear w vy bv (am_zero_right w (ad_axis w bn))
      have uv := ap_linear w basis.2.2.1 bv bn
      have up := frame_separates w basis uy (ap_swap w yp am_star_zero) uv pv
      exact ⟨b,am_move w bv am_refl am_refl up⟩
    obtain ⟨b,bz⟩ := along z yz
    obtain ⟨c,cx⟩ := along x yx
    have nb := fun bo => nz ((am_zero w bz).mpr (.inl bo))
    obtain ⟨a,ab⟩ := ap_divide w (ad_axis w bz) (ad_axis w cx) nb
    exact ⟨a,particle_reassociate w ab bz cx⟩
  rintro ⟨a,az⟩
  have xy := ap_linear w (ap_swap w yz am_star_zero) az (am_zero_right w (ad_axis w az))
  exact ap_swap w xy am_star_zero

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePrimitiveSwap
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Two successful outputs separate one another on their own labels.
    Each blank set is exactly the line of the other label. A single
    simultaneous action interchanges the two entire graphs. -/
theorem particle_primitive_swap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (basis : PlaneFrame Q e o e u v) (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a) :
    F' u e ∧ F' v o ∧ G' u o ∧ G' v e ∧
    (∀ x, F' x o ↔ ∃ a, am_mul Q e o a v x) ∧
    (∀ x, G' x o ↔ ∃ a, am_mul Q e o a u x) ∧
    (¬ ∃ a, ∀ x b c, F' x b → G' x c → am_mul Q e o a b c) ∧
    ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' u v ∧ R' v u ∧
      ∀ x y, R' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b) := by
  obtain ⟨ne,uu,vv,uv⟩ := basis
  have vu := ap_swap w uv am_star_zero
  have nu := fun h => ne ((ah_anisotropic w uu).mpr h)
  have nv := fun h => ne ((ah_anisotropic w vv).mpr h)
  have fv := (first v o).mpr vu
  have gv := (second v e).mpr vv
  refine ⟨(first u e).mpr uu,fv,(second u o).mpr uv,gv,?_,?_,?_,?_⟩
  · intro x
    exact (first x o).trans (Iff.trans ⟨fun h => ap_swap w h am_star_zero,
      fun h => ap_swap w h am_star_zero⟩ (particle_primitive_perp w nu nv uv x))
  · intro x
    exact (second x o).trans (Iff.trans ⟨fun h => ap_swap w h am_star_zero,
      fun h => ap_swap w h am_star_zero⟩ (particle_primitive_perp w nv nu vu x))
  · rintro ⟨_,mul⟩
    exact ne ((am_zero w (mul v o e fv gv)).mpr (.inr am_refl))
  obtain ⟨R,kr,lr,r,s⟩ := frame_action w kc lp (n:=e) ⟨ne,uu,vv,uv⟩ ⟨ne,vv,uu,vu⟩
  refine ⟨R,kr,lr,r,s,?_⟩
  intro x y xy b
  exact ⟨((first x b).trans (particle_primitive_move w kc lp kr r x y xy b)).trans (second y b).symm,
    ((second x b).trans (particle_primitive_move w kc lp kr s x y xy b)).trans (first y b).symm⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePrimitiveSum
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Observations exist everywhere and are insensitive to names of
    the output row. No linearity, uniqueness or span condition. -/
def OutputRows (Q F' : X → X → Prop) : Prop :=
  (∀ x, ∃ a, F' x a) ∧ ∀ x a b, F' x a → SameRow Q a b → F' x b


/-- Does adding two scalar comparisons recover the whole pairing?
    Test all outputs of both tables. No choice of frame is involved. -/
def PairResolution (Q : X → X → Prop) (e o : X) (F' G' : X → X → Prop) : Prop :=
  OutputRows Q F' ∧ OutputRows Q G' ∧
  ∀ x y a b c d, F' x a → G' x b → F' y c → G' y d →
    ∃ i j p q z, am_star Q e o c i ∧ am_star Q e o d j ∧
      am_mul Q e o a i p ∧ am_mul Q e o b j q ∧ IntrinsicSum Q p q z ∧ ap_value Q e o x y z


theorem particle_frame_coeff (w : rw_marked Q e o f M D₀ P) (basis : PlaneFrame Q e o e i j)
    (sum : FrameSum Q e o i j a b x) :
    ap_value Q e o x i a ∧ ap_value Q e o x j b := by
  obtain ⟨p,q,ai,bj,pq⟩ := sum
  exact frame_sum_read w basis ⟨p,q,ai,bj,pq⟩
    (am_one_right w (ad_axis w ai)) (am_one_right w (ad_axis w bj))


/-- Recover the two coefficients directly by evaluation. -/
theorem particle_frame_restore (w : rw_marked Q e o f M D₀ P) (basis : PlaneFrame Q e o e i j)
    (xi : ap_value Q e o x i a) (xj : ap_value Q e o x j b) :
    FrameSum Q e o i j a b x := by
  obtain ⟨c,d,exp⟩ := frame_expansion w basis x
  have obs := particle_frame_coeff w basis exp
  obtain ⟨p,q,ci,dj,pq⟩ := exp
  exact ⟨p,q,am_move w ci (ap_unique w obs.1 xi) am_refl am_refl,
    am_move w dj (ap_unique w obs.2 xj) am_refl am_refl,pq⟩


theorem particle_frame_comparison (w : rw_marked Q e o f M D₀ P) (basis : PlaneFrame Q e o e i j)
    (first : FrameSum Q e o i j a b x) (second : FrameSum Q e o i j c d y)
    (cu : am_star Q e o c u) (dv : am_star Q e o d v)
    (au : am_mul Q e o a u p) (bv : am_mul Q e o b v q)
    (pq : IntrinsicSum Q p q z) : ap_value Q e o x y z := by
  obtain ⟨xi,xj⟩ := particle_frame_coeff w basis first
  obtain ⟨_,_,ci,dj,sum⟩ := second
  exact ah_add_right w (ah_right w xi cu ci au) (ah_right w xj dv dj bv) sum pq


theorem particle_frame_resolves (w : rw_marked Q e o f M D₀ P)
    (source : ∃ u v, PlaneFrame Q e o e u v ∧
      (∀ x a, F' x a ↔ ap_value Q e o x u a) ∧ (∀ x a, G' x a ↔ ap_value Q e o x v a)) :
    PairResolution Q e o F' G' := by
  obtain ⟨u,v,basis,first,second⟩ := source
  have rows : ∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) → OutputRows Q F' := by
    intro F' u label
    constructor
    · intro x
      obtain ⟨a,xu,_⟩ := ap_total w x u
      exact ⟨a,(label x a).mpr xu⟩
    intro x a b fa ab
    exact (label x b).mpr (ap_compat w ((label x a).mp fa) am_refl am_refl ab)
  refine ⟨rows _ _ first,rows _ _ second,?_⟩
  intro x y a b c d fa gb fc gd
  have xu := (first x a).mp fa
  have xv := (second x b).mp gb
  have yu := (first y c).mp fc
  have yv := (second y d).mp gd
  obtain ⟨i,_,ci,_⟩ := am_star_total w yu.1
  obtain ⟨j,_,dj,_⟩ := am_star_total w yv.1
  obtain ⟨p,ai,_⟩ := am_total w xu.1 i
  obtain ⟨q,bj,_⟩ := am_total w xv.1 j
  obtain ⟨z,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨i,j,p,q,z,ci,dj,ai,bj,pq,particle_frame_comparison w basis
    (particle_frame_restore w basis xu xv) (particle_frame_restore w basis yu yv) ci dj ai bj pq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePrimitiveResolution
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The test over all readings already forces the two labels. Assemble
    arbitrary simultaneous readings in a temporary frame. Preservation
    of pairings makes the assembly onto, so both probes have preimages. -/
theorem particle_resolution_labels (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    PairResolution Q e o F' G' ↔
    ∃ u v, PlaneFrame Q e o e u v ∧
      (∀ x a, F' x a ↔ ap_value Q e o x u a) ∧ (∀ x a, G' x a ↔ ap_value Q e o x v a) := by
  refine ⟨?_,particle_frame_resolves w⟩
  rintro ⟨left,right,test⟩
  have basis := particle_primitive_basis w
  let R := fun x y => ∃ a b, F' x a ∧ G' x b ∧ FrameSum Q e o e f a b y
  have make : ∀ x a b, F' x a → G' x b →
      ∃ y, R x y ∧ ap_value Q e o y e a ∧ ap_value Q e o y f b := by
    intro x a b fa gb
    obtain ⟨_,_,_,_,_,_,_,ap,bq,_⟩ := test x x a b a b fa gb fa gb
    obtain ⟨y,sum⟩ := frame_sum_total w (ad_axis w ap) (ad_axis w bq) e f
    exact ⟨y,⟨a,b,fa,gb,sum⟩,particle_frame_coeff w basis sum⟩
  have act : TableAction K R := by
    apply hs_pair_to_action w kc lp
    · intro x
      obtain ⟨a,fa⟩ := left.1 x
      obtain ⟨b,gb⟩ := right.1 x
      obtain ⟨y,xy,_⟩ := make x a b fa gb
      exact ⟨y,xy⟩
    · rintro x y z ⟨a,b,fa,gb,p,q,ap,bq,pq⟩ yz
      exact ⟨a,b,fa,gb,p,q,ap,bq,(ag_rows w am_refl am_refl yz).mp pq⟩
    rintro x y u v k ⟨a,b,fa,gb,xu⟩ ⟨c,d,fc,gd,yv⟩ xy
    obtain ⟨_,_,_,_,_,ci,dj,ai,bj,pq,hit⟩ := test x y a b c d fa gb fc gd
    exact ap_compat w (particle_frame_comparison w basis xu yv ci dj ai bj pq)
      am_refl am_refl (ap_unique w hit xy)
  obtain ⟨u,ue⟩ := act.onto e
  obtain ⟨v,vf⟩ := act.onto f
  have first := particle_primitive_move w kc lp act ue
  have second := particle_primitive_move w kc lp act vf
  have resolve : ∀ x a b, F' x a → G' x b →
      ap_value Q e o x u a ∧ ap_value Q e o x v b := by
    intro x a b fa gb
    obtain ⟨y,xy,ye,yf⟩ := make x a b fa gb
    exact ⟨(first _ _ xy _).mpr ye,(second _ _ xy _).mpr yf⟩
  refine ⟨u,v,⟨basis.1,(first _ _ ue e).mpr basis.2.1,(second _ _ vf e).mpr basis.2.2.1,
    (second _ _ ue o).mpr basis.2.2.2⟩,?_,?_⟩
  · intro x a
    obtain ⟨b,gb⟩ := right.1 x
    refine ⟨fun fa => (resolve x a b fa gb).1,?_⟩
    intro xu
    obtain ⟨c,fc⟩ := left.1 x
    exact left.2 x c a fc (ap_unique w (resolve x c b fc gb).1 xu)
  intro x b
  obtain ⟨a,fa⟩ := left.1 x
  refine ⟨fun gb => (resolve x a b fa gb).2,?_⟩
  intro xv
  obtain ⟨d,gd⟩ := right.1 x
  exact right.2 x d b gd (ap_unique w (resolve x a d fa gd).2 xv)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePartnerSpan
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop} {R' F' : X → X → Prop}
variable {e o f : X}

/-- Compare the values of two sections at points related by reversal. -/
def PartnerRead (Q : X → X → Prop) (e o : X) (R' F' G' : X → X → Prop) : Prop :=
  ∀ x y a b, R' x y → F' x a → G' y b → am_star Q e o a b


/-- Reversing the arguments conjugates the pairing, hence also its
    shifted cube. The column with the reversed label therefore gives
    the partner of a column. Conjugating the scalar at each scaling
    extends the construction through the entire compact span. -/
theorem particle_partner_span (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L R') (sec : SectionSpan Q e o (fun _ => True) K F') :
    ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ PartnerRead Q e o R' F' G' := by
  refine sec (fun H' => ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧
    PartnerRead Q e o R' H' G') ?_ ?_ ?_ ?_
  · intro t _
    obtain ⟨u,tu⟩ := rev.1 t
    refine ⟨_,particle_column Q e o K u,?_⟩
    intro x y a b xy xa yb
    obtain ⟨p,xt,_,_,ep,pp,pa⟩ := (kc x t a).mp xa.2
    obtain ⟨_,yu,_,_,eq,qq,qb⟩ := (kc y u b).mp yb
    have uy := ((particle_reverse_pair w kc lp rev.1).mp rev xy tu p).mp xt
    have star := ap_star_add w am_star_one (aq_star w uy yu) ep eq
    exact ac_star_product w star (ac_star_product w star star pp qq) pa qb
  · rintro s H' rs ⟨G',sg,read⟩
    obtain ⟨t,rt,st,_⟩ := am_star_total w rs
    refine ⟨SectionScale Q e o t G',fun S col mul add eq =>
      mul t G' rt (sg S col mul add eq),?_⟩
    rintro x y a b xy ⟨i,hi,si⟩ ⟨j,gj,tj⟩
    exact ac_star_product w st (read x y i j xy hi gj) si tj
  · rintro H' J' ⟨G',sg,first⟩ ⟨U',su,second⟩
    refine ⟨SectionAdd Q G' U',fun S col mul add eq =>
      add G' U' (sg S col mul add eq) (su S col mul add eq),?_⟩
    rintro x y a b xy ⟨i,j,hi,hj,ij⟩ ⟨p,q,gp,uq,pq⟩
    exact ap_star_add w (first x y i p xy hi gp) (second x y j q xy hj uq) ij pq
  rintro H' J' ⟨G',sg,read⟩ same
  exact ⟨G',sg,fun x y a b xy ja gb => read x y a b xy ((same x a).mpr ja) gb⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePartnerSign
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop}
variable {e o f a b g j r t u v : X}

/-- The opposite of the unit squares to the unit. On the recovered
    spectrum the two possible responses distinguish even from odd. -/
theorem particle_partner_sign (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (order : SectionOrder Q e o K j) :
    (rpow_at Q e o g j e ↔ SameRow Q j o ∨ SameRow Q j r) ∧
    (rpow_at Q e o g j g ↔ SameRow Q j e ∨ SameRow Q j t) := by
  have rg := (an_axis w neg).1
  have one := rpow_one w rg
  have pair := rpow_succ one two ((an_left w neg).mpr (an_swap w neg))
  have cube := rpow_succ pair three (am_one_right w rg)
  have even : (SameRow Q j o ∨ SameRow Q j r) → rpow_at Q e o g j e := by
    rintro (jo | jr)
    · exact rpow_null rg jo am_refl
    exact rpow_move w pair am_refl (am_rev jr) am_refl
  have odd : (SameRow Q j e ∨ SameRow Q j t) → rpow_at Q e o g j g := by
    rintro (je | jt)
    · exact rpow_move w one am_refl (am_rev je) am_refl
    exact rpow_move w cube am_refl (am_rev jt) am_refl
  have cases : (SameRow Q j o ∨ SameRow Q j r) ∨ (SameRow Q j e ∨ SameRow Q j t) := by
    rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
    · exact .inl (.inl jo)
    · exact .inr (.inl je)
    · exact .inl (.inr jr)
    exact .inr (.inr jt)
  have apart := an_distinct w neg
  exact ⟨⟨fun pos => cases.resolve_right (fun h => apart (rpow_unique w pos (odd h))),even⟩,
    ⟨fun inv => cases.resolve_left (fun h => apart (rpow_unique w (even h) inv)),odd⟩⟩


theorem particle_partner_alternative (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (order : SectionOrder Q e o K j) :
    rpow_at Q e o g j e ∨ rpow_at Q e o g j g := by
  obtain ⟨even,odd⟩ := particle_partner_sign w kc two three neg order
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · exact .inl (even.mpr (.inl jo))
  · exact .inr (odd.mpr (.inl je))
  · exact .inl (even.mpr (.inr jr))
  exact .inr (odd.mpr (.inr jt))


/-- Taking the adjoint before or after any attained power gives
    the same reading, including the constant and blank inputs. -/
theorem particle_partner_power_star (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (order : SectionOrder Q e o K j) (ab : am_star Q e o a b)
    (au : rpow_at Q e o a j u) (bv : rpow_at Q e o b j v) :
    am_star Q e o u v := by
  have move : ∀ {i x y}, SameRow Q j i → rpow_at Q e o a i x →
      rpow_at Q e o b i y → am_star Q e o x y → am_star Q e o u v :=
    fun {_ _ _} ji ax by' xy => am_star_move w xy
      (rpow_congr w ax au am_refl (am_rev ji)) (rpow_congr w by' bv am_refl (am_rev ji))
  have left := rpow_one w au.1
  have right := rpow_one w bv.1
  obtain ⟨A,aa,_⟩ := am_total w au.1 a
  obtain ⟨B,bb,_⟩ := am_total w bv.1 b
  have pair := ac_star_product w ab ab aa bb
  have first := rpow_succ left two aa
  have second := rpow_succ right two bb
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · exact move jo (rpow_zero au.1) (rpow_zero bv.1) am_star_one
  · exact move je left right ab
  · exact move jr first second pair
  obtain ⟨_,aA,_⟩ := am_total w au.1 A
  obtain ⟨_,bB,_⟩ := am_total w bv.1 B
  exact move jt (rpow_succ first three aA) (rpow_succ second three bB)
    (ac_star_product w ab pair aA bB)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePartnerTransport
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_partner_input (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sf : SectionSpan Q e o (fun _ => True) K F') (hit : F' x z) (xy : SameRow Q x y) :
    F' y z := by
  obtain ⟨_,_,move⟩ := particle_pull w kc sf am_unit
  exact (move x y z (am_move w am_one_left am_refl am_refl xy)).mp
    ((move x x z am_one_left).mpr hit)


/-- The second reversal reaches the opposite input. Apply that
    fact at the opposite of the desired input. -/
theorem particle_partner_onto (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e) (y : X) :
    ∃ x p, R' x p ∧ SameRow Q p y := by
  obtain ⟨s,ys,_⟩ := (an_group w).inverse y
  obtain ⟨x,sx⟩ := rev.1 s
  obtain ⟨p,xp⟩ := rev.1 x
  exact ⟨x,p,xp,an_unique w ((particle_reverse_square w kc lp rev).mp cells s x p sx xp) (an_swap w ys)⟩


theorem particle_partner_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (fg : PartnerRead Q e o R' F' G') (fh : PartnerRead Q e o R' F' H') :
    ∀ y b, G' y b ↔ H' y b := by
  intro y b
  obtain ⟨x,p,xp,py⟩ := particle_partner_onto w kc lp rev cells y
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf x).1
  obtain ⟨c,gc⟩ := (particle_span w kc two three sg y).1
  obtain ⟨d,hd⟩ := (particle_span w kc two three sh y).1
  have cd := am_star_congr w (fg x p a c xp fa (particle_partner_input w kc sg gc (am_rev py)))
    (fh x p a d xp fa (particle_partner_input w kc sh hd (am_rev py))) am_refl
  exact ⟨fun gb => particle_section_rows w kc sh hd
    (am_trans (am_rev cd) (particle_section_single w kc two three sg gc gb)),
    fun hb => particle_section_rows w kc sg gc
      (am_trans cd (particle_section_single w kc two three sh hd hb))⟩


/-- The adjoint on the output compensates for the adjoint on
    the input. The order of the section is preserved. -/
theorem particle_partner_preserve (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G') : PowerSpace Q e o K j G' := by
  refine ⟨sg,?_⟩
  intro s y t z sy gz
  obtain ⟨x,u,xu,uy⟩ := particle_partner_onto w kc lp rev cells y
  obtain ⟨h,rh,_,hs,_⟩ := am_star_total w (ad_axis w sy)
  obtain ⟨p,hx,_⟩ := am_total w rh x
  obtain ⟨q,pq⟩ := rev.1 p
  have su := (particle_reverse_linear w kc lp rev).2 xu pq hs hx
  have qt := am_congr w su sy am_refl uy
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf.1 x).1
  have az := fg x u a z xu fa (particle_partner_input w kc sg gz (am_rev uy))
  obtain ⟨d,b,hd,da,fb⟩ := sf.2 h x p a hx fa
  obtain ⟨l,rl,sl,_⟩ := rpow_total w (ad_axis w sy) (rpow_count hd)
  have dl := particle_partner_power_star w kc two three order hs hd sl
  obtain ⟨c,lz,_⟩ := am_total w rl z
  obtain ⟨v,gv⟩ := (particle_span w kc two three sg q).1
  have vc := am_star_congr w (fg p q b v pq fb gv) (ac_star_product w dl az da lz) am_refl
  exact ⟨l,c,sl,lz,particle_partner_input w kc sg (particle_section_rows w kc sg gv vc) qt⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
