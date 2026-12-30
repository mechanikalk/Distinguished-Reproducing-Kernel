import AbcSliceLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c r h k l d m x y : X}

/-- The successive indices satisfy kd+1 = l². Taking the kth power
    of c^l ≤ a^d therefore compares (c^k)^l with h times (r^l)^l.
    The same multiplier works after descending to index k. -/
theorem abc_span_index (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hH : rc_count Q e o h) (nH : ¬ SameRow Q h o)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l) (ld : IntrinsicSum Q l e d)
    (kd : am_mul Q e o k d m) (cl : rpow_at Q e o c l x) (ad : rpow_at Q e o a d y)
    (xy : Within Q e o x y) (est : AbcEstimate Q e o a r m h) :
    AbcEstimate Q e o c r k h := by
  rintro A B C ⟨ck,⟨l',kl',rl'⟩,hB⟩
  have hl := rc_succ hk kl
  have nl := roc_live w hk kl
  obtain ⟨i,_,ki⟩ := cd_mul w hk hl
  obtain ⟨L,_,ll⟩ := cd_mul w hl hl
  have ik := ag_distrib w ld ki (am_one_right w (cd_axis w hk)) kd
  have il := ag_distrib w kl (aq_comm w ki (cd_axis w hl)) (am_one_right w (cd_axis w hl)) ll
  have mL := (rc_add_step w kl ik).mp il
  have rl := rpow_move w rl' am_refl ((an_group w).single kl' kl) am_refl
  have hA := abc_power_count w hc ck
  have nA := abc_power_live w hc nc ck
  have hb := abc_power_count w hr rl
  have nb := abc_power_live w hr nr rl
  obtain ⟨P',Al,_⟩ := abc_power w hA nA hl
  obtain ⟨X',_,xk,_⟩ := rpow_total w (rpow_axis w cl) hk
  have xP := rpow_move w xk am_refl am_refl (abc_swap_indices w hl hk cl ck xk Al)
  obtain ⟨Y,yk,_⟩ := abc_power w (abc_power_count w ha ad) (abc_power_live w ha na ad) hk
  have am := abc_power_iterate w ad yk (aq_comm w kd (cd_axis w (rc_succ hl ld)))
  have PY := abc_power_mono w (abc_power_count w hc cl) (abc_power_count w ha ad) xy xP yk
  obtain ⟨Z,Bl,hZ,_⟩ := abc_power w hb nb hl
  obtain ⟨U,_,hZ'⟩ := cd_mul w hH hZ
  have YU := est Y Z U ⟨am,⟨L,mL,abc_power_iterate w rl Bl ll⟩,hZ'⟩
  obtain ⟨H,hl',hH',_⟩ := abc_power w hH nH hl
  obtain ⟨V,_,HZ⟩ := cd_mul w hH' hZ
  have UV := abc_mul_mono w hH hZ (abc_radix_bound w nl hH nH hl')
    (abc_within_self w Z) hZ' HZ
  have CV := (rpow_product w hB hl' Bl).mpr HZ
  refine (abc_order w hA (count_mul w hH hb hB)).resolve_right ?_
  intro CA
  have VP := abc_power_strict w (count_mul w hH hb hB) (aq_live w hB nH nb)
    hA nA CA nl CV Al
  exact read_no_back w VP (within_trans w PY (within_trans w YU UV))

#print axioms abc_span_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
