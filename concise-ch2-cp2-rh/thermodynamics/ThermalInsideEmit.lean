import ThermalInsideProduct
import ThermalTraceOutput

set_option autoImplicit false
set_option genInjectivity false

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

/-- A recovered count that magnifies the trace excess to at least
    the unit gives enough room on an actual matched sphere. -/
theorem thermal_inside_emit (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (loop : PairPass Q e o K L U' U')
    (two : IntrinsicSum Q e e r)
    (hit : InsideRadii Q e o U' n) (aa : ap_value Q e o a a n)
    (star : am_star Q e o a b) (tr : IntrinsicSum Q a b t)
    (gap : IntrinsicSum Q e g t) (pg : ro_positive Q e o g)
    (cb : rc_count Q e o B) (bg : am_mul Q e o B g v) (ev : RadialLe Q e o e v)
    (cube : hs_cube Q e o a z) :
    ∃ u v, MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v z := by
  have pn := (thermal_trace_shift w lp aa star tr gap pg cube).1
  have nonempty := hit
  obtain ⟨x,_,ux,_⟩ := nonempty
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨i,rn,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) n
  have pi := ro_times w pr pn rn
  have inside := fun {d} => thermal_inside_count (n:=d) w kc loop ux
  have hi := thermal_inside_product w kc loop (inside (rc_succ (count_one w) two)) hit pr.1 rn
  obtain ⟨j,ib,_⟩ := am_total w (am_star_axis w (ro_self w pi.1)) B
  obtain ⟨y,s,uy,yy,js⟩ := thermal_inside_product w kc loop hi (inside cb) pi.1 ib
  have ag := am_star_axis w (ro_self w pg.1)
  obtain ⟨_,iv,_⟩ := am_total w (ad_axis w ib) v
  have jg := am_compose w ib bg iv
  have low := thermal_le_scale w pi.1 ev (am_one_right w (ad_axis w ib)) iv
  obtain ⟨_,gs,_⟩ := am_total w ag s
  have lt := (ro_dilate w pg (aq_comm w jg ag) gs).mp js
  exact thermal_trace_output w ee kc lp uy yy aa star tr gap pg
    (aq_comm w gs yy.1) ((ri_double w two).mp rn) (thermal_le_lt w low lt) cube

#print axioms thermal_inside_emit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
