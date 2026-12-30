import OPContactDistances

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

variable {B : X → Prop}

/-- Each removed row contributes at least m. The empty product
    agrees with the zero power even when m vanishes. -/
theorem op_contact_lower (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m)
    (prod : OPRowProduct Q e o B h y) (lower : ∀ c, B c → Within Q e o m c)
    (lo : rpow_at Q e o m h x) : Within Q e o x y := by
  refine op_row_induct prod (fun U i v => (∀ c, U c → Within Q e o m c) →
    ∀ u, rpow_at Q e o m i u → Within Q e o u v) ?_ ?_ lower x lo
  · intro U i v _ io ve _ u mi
    have ue := (rpow_zero_iff w (cd_axis w hm) io).mp mi
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ue (am_rev ve))⟩
  intro U V a i j v z hit ha drop rest ih ij av sub u mj
  obtain ⟨b,_,mi,_⟩ := rpow_total w (cd_axis w hm) (op_row_counts w rest).1
  have bv := ih (fun c vc => sub c ((drop c).mp vc).1) b mi
  exact op_mul_limits w ha (op_period_power_count w hm mi) (sub a hit) bv
    ((rpow_step w mi ij).mp mj) av

/-- A product of h distinct rows in the interval from m to l
    lies between the corresponding powers of the endpoints. -/
theorem op_contact_bounds (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hl : rc_count Q e o l)
    (prod : OPRowProduct Q e o B h y)
    (band : ∀ c, B c → Within Q e o m c ∧ Within Q e o c l)
    (lo : rpow_at Q e o m h x) (hi : rpow_at Q e o l h z) :
    Within Q e o x y ∧ Within Q e o y z :=
  ⟨op_contact_lower w hm prod (fun c hit => (band c hit).1) lo,
    op_delete_bound w hl prod (fun c hit => (band c hit).2) hi⟩

/-- With more than one row, at least one differs from m.
    Strip that row and scale the strict gap by a positive power. -/
theorem op_contact_strict (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (prod : OPRowProduct Q e o B h y) (lower : ∀ c, B c → Within Q e o m c)
    (many : Smaller Q e o e h) (lo : rpow_at Q e o m h x) : Smaller Q e o x y := by
  have some : ∃ c, B c ∧ ¬ SameRow Q m c := by
    refine op_row_induct prod (fun U i _ => Smaller Q e o e i →
      ∃ c, U c ∧ ¬ SameRow Q m c) ?_ ?_ many
    · intro U i v _ io _ ei
      exact (read_no_back w ei ⟨e,count_one w,an_swap w ((rc_add_zero w io).mpr am_refl)⟩).elim
    intro U V a i j v z hit _ drop rest _ ij _ ej
    rcases hs_row_cases w m a with ma|ne
    · have ni : ¬ SameRow Q i o := fun io =>
        read_no_back w ej ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
          (am_rev ((rc_add_zero w io).mp (an_swap w ij)))⟩
      obtain ⟨c,vc⟩ := op_crowd_row rest ni
      obtain ⟨uc,ca⟩ := (drop c).mp vc
      exact ⟨c,uc,fun mc => ca (am_trans (am_rev mc) ma)⟩
    exact ⟨a,hit,ne⟩
  obtain ⟨c,hit,ne⟩ := some
  obtain ⟨g,hg,mg⟩ := lower c hit
  have hc := count_add w hm hg mg
  have mc : Smaller Q e o m c := ⟨g,hg,fun go' => ne ((rc_add_zero w go').mp mg),mg⟩
  obtain ⟨V,i,v,drop,rest,ih,cv⟩ := op_row_strip w prod hit hc
  obtain ⟨b,_,mi,_⟩ := rpow_total w (cd_axis w hm) (op_row_counts w rest).1
  have bv := op_contact_lower w hm rest (fun a va => lower a ((drop a).mp va).1) mi
  have hb := op_period_power_count w hm mi
  obtain ⟨q,_,cb⟩ := cd_mul w hc hb
  have xq := op_growth_three_scale w hb (op_pow_live w nm mi) mc
    (aq_comm w ((rpow_step w mi ih).mp lo) (cd_axis w hb)) (aq_comm w cb (cd_axis w hb))
  exact (op_bound w (op_row_counts w prod).2 (op_period_power_count w hm lo)).resolve_left fun yx =>
    read_no_back w xq (within_trans w (op_within_mul w hc bv cb cv) yx)

#print axioms op_contact_lower
#print axioms op_contact_bounds
#print axioms op_contact_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
