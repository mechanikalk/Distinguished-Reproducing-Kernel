import BRvCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r n a b c : X} {G H R : X → X → Prop}

/-- The complementary double total is blank through r and agrees
    with the full total at every strictly later count. -/
def BRvTail (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (r : X)
    (R : X → X → Prop) : Prop :=
  ∀ d x y, rc_count Q e o d → BOTotal Q e o G d x → BOTotal Q e o R d y →
    (Within Q e o d r → SameRow Q y o) ∧ (Smaller Q e o r d → SameRow Q y x)

/-- Subtract the actual cut row. Summing twice proves the two
    required identities, including the value at the cut itself. -/
theorem brv_complement (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H) (cut : BRvCut Q e o G r H) :
    ∃ R, BOData Q e o R ∧ BRvTail Q e o G r R ∧
      ∀ d x y z, rc_count Q e o d → ¬ SameRow Q d o →
        H d x → R d y → G d z → IntrinsicSum Q x y z := by
  let R := fun d y => ∃ x z, H d x ∧ G d z ∧ IntrinsicSum Q x y z
  have grp := an_group w
  have rest : BOData Q e o R := by
    refine ⟨?_,?_,?_⟩
    · intro d hd nd
      obtain ⟨x,dx⟩ := out.1 d hd nd
      obtain ⟨z,dz⟩ := data.1 d hd nd
      obtain ⟨y,xy⟩ := grp.reversible.onto x z
      exact ⟨y,x,z,dx,dz,xy⟩
    · rintro d y hd nd ⟨x,z,dx,dz,xy⟩
      obtain ⟨u,xu⟩ := grp.reversible.onto x o
      exact whole_add w (whole_neg w (out.2.1 d x hd nd dx) xu) (data.2.1 d z hd nd dz)
        (az_rotate w (an_swap w xu) xy (grp.reversible.toProbeSum.zero (ra_origin w) y).1)
    rintro d i y v hd nd di ⟨x,z,dx,dz,xy⟩ ⟨u,t,iu,it,uv⟩
    exact grp.cancel ((ag_rows w (out.2.2 d i x u hd nd di dx iu) am_refl
      (data.2.2 d i z t hd nd di dz it)).mp xy) uv am_refl
  have add : ∀ d x y z, rc_count Q e o d → ¬ SameRow Q d o →
      H d x → R d y → G d z → IntrinsicSum Q x y z := by
    rintro d x y z hd nd dx ⟨u,v,du,dv,uy⟩ dz
    exact (ag_rows w (out.2.2 d d u x hd nd am_refl du dx) am_refl
      (data.2.2 d d v z hd nd am_refl dv dz)).mp uy
  refine ⟨R,rest,?_,add⟩
  intro d x y hd dx dy
  obtain ⟨u,du⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hd
  have uy := bk_sum (F := BOScan Q e o H o) w (bo_sum_data w rest) (bo_sum_data w data)
    (fun _ _ _ _ _ _ => bk_sum (F := H) w rest data add) du dy dx
  have both := cut d x u hd dx du
  exact ⟨fun dr => grp.cancel uy (grp.reversible.toProbeSum.zero (ra_origin w) u).2
    (am_rev (both.1 dr)),fun rd => (rc_add_zero w (both.2 rd)).mp (an_swap w uy)⟩

theorem brv_tail (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) :
    ∃ R, BOData Q e o R ∧ BRvTail Q e o G r R := by
  obtain ⟨H,out,cut⟩ := brv_cut w data hr
  obtain ⟨R,rest,tail,_⟩ := brv_complement w data out cut
  exact ⟨R,rest,tail⟩

/-- Every row with the complementary totals agrees with the
    difference row. Thus the split also holds after a divisor pass. -/
theorem brv_pair (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H) (rest : BOData Q e o R)
    (hr : rc_count Q e o r) (cut : BRvCut Q e o G r H) (tail : BRvTail Q e o G r R)
    (left : BOTotal Q e o (BODiv Q e o H) n a)
    (mid : BOTotal Q e o (BODiv Q e o R) n b)
    (right : BOTotal Q e o (BODiv Q e o G) n c) : IntrinsicSum Q a b c := by
  obtain ⟨T,aux,other,add⟩ := brv_complement w data out cut
  have same : BOAgree Q e o T R := by
    apply (bo_total_iff w aux rest).mp
    intro d x y hd _ dx dy
    obtain ⟨v,dv⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hd
    have first := other d v x hd dv dx
    have second := tail d v y hd dv dy
    rcases bds_bound w (.inl hd) hr with rd|dr
    · exact am_trans (first.2 rd) (am_rev (second.2 rd))
    exact am_trans (first.1 dr) (am_rev (second.1 dr))
  refine bmo_loss_totals w out rest data ?_ left mid right
  intro d x y z hd nd dx dy dz
  obtain ⟨v,dv⟩ := aux.1 d hd nd
  exact (ag_rows w am_refl (same d v y hd nd dv dy) am_refl).mp (add d x v z hd nd dx dv dz)

#print axioms BRvTail
#print axioms brv_complement
#print axioms brv_tail
#print axioms brv_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
