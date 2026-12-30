import RHResidualSharp
import RHFirst

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

/-- d=s−t with s+t=1. Its trace vanishes precisely on the critical line.
    Only equality of whole rows is needed for the cancellation of two. -/
theorem residual_line (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e) (td : IntrinsicSum Q t d s)
    (dc : am_star Q e o d c) (dx : IntrinsicSum Q d c x) :
    SameRow Q x o ↔ Critical Q e o s := by
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  obtain ⟨b,_,tb,_⟩ := am_star_total w (az_diff_axis w rs am_unit st)
  obtain ⟨a,bc⟩ := plus b c
  have sa := ap_star_add w tb dc td bc
  have ab := conjugate_split w st sa tb
  obtain ⟨u,ua⟩ := plus s a
  obtain ⟨v,vb⟩ := plus t b
  obtain ⟨l,ee⟩ := plus e e
  have uv := raq_medial w st ab ua vb ee
  have vx := raq_medial w td bc vb dx ua
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  constructor
  · intro xo
    have vu := (rc_add_zero w xo).mp vx
    have ue := ri_half_unique w ((ag_rows w am_refl vu am_refl).mp uv) ee am_refl
    exact ⟨a,sa,(ag_rows w am_refl am_refl ue).mp ua⟩
  intro line
  have ue := g.single ua ((line_at w sa).mp line)
  have ve := g.cancel ((ag_rows w ue am_refl am_refl).mp uv) ee am_refl
  exact g.cancel vx (zero v).2 (am_trans ue (am_rev ve))

/-- Work and mass can vary with the tolerance, while the parameter and
    shift remain fixed. The right side is a scalar minimization only. -/
theorem residual_criterion (w : rw_marked Q e o f M D P)
    (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z) :
    Critical Q e o s ↔ ∀ y, ro_positive Q e o y →
      ∃ a m p b h i l, ro_positive Q e o a ∧ ro_positive Q e o m ∧
        am_mul Q e o z m p ∧ IntrinsicSum Q a p b ∧ NormAt Q e o b h ∧
        am_mul Q e o a m i ∧ am_mul Q e o i y l ∧ ro_less Q e o h l := by
  obtain ⟨t,_,_,_,st,prod,neg,twice,four⟩ := cs
  have g := an_group w
  obtain ⟨d,td⟩ := g.reversible.onto t s
  have dd := shift_square w st prod neg twice four shift td
  obtain ⟨j,_,dj,_⟩ := am_star_total w (ad_axis w dd)
  obtain ⟨n,dn,_⟩ := am_total w (ad_axis w dd) j
  obtain ⟨x,dx⟩ := g.reversible.toProbeSum.total d j
  have sx := ap_star_add w dj (am_star_rev w dj) dx (an_swap w dx)
  obtain ⟨r,xx,_⟩ := am_total w (am_star_axis w sx) x
  have line := residual_line w (ad_axis w prod) st td dj dx
  constructor
  · intro on y py
    have ro := (am_zero w xx).mpr (.inl (line.mpr on))
    exact residual_upper w dj dn dd dx xx
      ⟨y,py,(rc_add_zero w ro).mpr am_refl |> an_swap w⟩
  intro small
  apply line.mp
  rcases ro_cases w x with xo|live
  · exact xo
  have pr : ro_positive Q e o r := ⟨⟨x,sx,xx⟩,fun h => ((am_zero w xx).mp h).elim live live⟩
  obtain ⟨a,m,p,b,h,i,l,pa,pm,zm,ap,nb,am,ir,lt⟩ := small r pr
  obtain ⟨u,pu,ru⟩ := residual_lower w pa pm.1 dj dn dd dx xx zm ap nb am ir
    (am_star_axis w (ro_self w pr.1)) lt
  exact (pu.2 (g.cancel ru (g.reversible.toProbeSum.zero (ra_origin w) r).2 am_refl)).elim

/-- At an actual zero the mass cannot vanish. Both square terms vanish,
    so the parameter is critical and the work is exactly m N(d). -/
theorem residual_zero (w : rw_marked Q e o f M D P)
    (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z)
    (bal : Energy Q e o z r h) (closed : SameRow Q r o) :
    Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s := by
  obtain ⟨t,_,_,_,st,prod,neg,twice,four⟩ := cs
  have g := an_group w
  obtain ⟨d,td⟩ := g.reversible.onto t s
  have dd := shift_square w st prod neg twice four shift td
  have ns := (energy_close w (am_closed w dd (ad_axis w dd)) bal closed).2
  refine ⟨ad_axis w prod,fun ss => ns ⟨d,ro_difference w (ro_difference w ss am_star_one st) ss td,dd⟩,?_⟩
  obtain ⟨j,_,dj,_⟩ := am_star_total w (ad_axis w dd)
  obtain ⟨n,dn,_⟩ := am_total w (ad_axis w dd) j
  obtain ⟨x,dx⟩ := g.reversible.toProbeSum.total d j
  have sx := ap_star_add w dj (am_star_rev w dj) dx (an_swap w dx)
  obtain ⟨l,xx,_⟩ := am_total w (am_star_axis w sx) x
  obtain ⟨m,a,p,b,pm,pa,zm,ap,hb⟩ := bal
  have ho := ap_compat w hb am_refl closed am_refl
  have bo := (aq_star_zero w (aq_star w ho (ap_zero w h))).mp am_refl
  have nb : NormAt Q e o b o := ⟨o,am_star_move w am_star_zero (am_rev bo) am_refl,
    am_move w am_zero_left (am_rev bo) am_refl am_refl⟩
  obtain ⟨i,am,_⟩ := am_total w (am_star_axis w (ro_self w pa.1)) m
  obtain ⟨u,il,_⟩ := am_total w (am_closed w am (am_star_axis w (ro_self w pm))) l
  obtain ⟨k,q,v,nm,kq,qq,pv,pu,vu⟩ := residual_identity w pa pm dj dn dd dx xx zm ap nb am il
  obtain ⟨vo,uo⟩ := ro_proper w pv pu vu
  have qo := ((am_zero w qq).mp vo).elim id id
  have ka := (rc_add_zero w qo).mp kq
  have live : ¬ SameRow Q m o := fun mo => pa.2 (am_trans (am_rev ka) ((am_zero w nm).mpr (.inr mo)))
  have ni : ¬ SameRow Q i o := fun io => ((am_zero w am).mp io).elim pa.2 live
  have lo := ((am_zero w il).mp uo).resolve_left ni
  exact (residual_line w (ad_axis w prod) st td dj dx).mp (((am_zero w xx).mp lo).elim id id)

theorem residual_boundary (w : rw_marked Q e o f M D P)
    (root : Boundary Q e o n s) :
    Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s := by
  obtain ⟨c,z,r,h,cs,shift,path,closed⟩ := root
  obtain ⟨t,_,_,_,st,prod,neg,twice,four⟩ := id cs
  obtain ⟨d,td⟩ := (an_group w).reversible.onto t s
  have dd := shift_square w st prod neg twice four shift td
  exact residual_zero w cs shift (prefix_energy w (am_closed w dd (ad_axis w dd)) path).2 closed

#print axioms residual_line
#print axioms residual_criterion
#print axioms residual_zero
#print axioms residual_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
