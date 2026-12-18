import RHPowersSign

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

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- The two displacement factors multiply to the old displacement.
    This is (u−v)(u+v)=u²−v² on rows. -/
theorem powers_difference (w : rw_marked Q e o f M D P)
    (uu : am_mul Q e o u u U) (vv : am_mul Q e o v v V)
    (vd : IntrinsicSum Q v d u) (ug : IntrinsicSum Q u v g)
    (vx : IntrinsicSum Q V x U) : am_mul Q e o d g x := by
  have group := an_group w
  obtain ⟨b,uv,_⟩ := am_total w (ad_axis w uu) v
  obtain ⟨p,ud,_⟩ := am_total w (ad_axis w uu) d
  obtain ⟨q,vq,_⟩ := am_total w (ad_axis w vv) d
  have rd := az_diff_axis w (ad_axis w vv) (ad_axis w uu) vd
  obtain ⟨_,dg,_⟩ := am_total w rd g
  have qp := an_swap w (ag_distrib w ug (aq_comm w ud rd) (aq_comm w vq rd) dg)
  have vb := ag_distrib w vd vv vq (aq_comm w uv (ad_axis w vv))
  have eq := group.cancel (az_rotate w vb qp (ag_distrib w vd uv ud uu)) vx am_refl
  exact am_move w dg am_refl am_refl eq

/-- If k A B ≤ 2 and B=2+r with r≥0 then (k+k)A≤2. -/
theorem powers_budget (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e t) (kk : IntrinsicSum Q k k l)
    (ck : rc_count Q e o k) (pa : ro_real_square Q e o A)
    (pr : ro_real_square Q e o r) (tr : IntrinsicSum Q t r B)
    (ab : am_mul Q e o A B n) (kn : am_mul Q e o k n m)
    (ph : ro_real_square Q e o h) (mh : IntrinsicSum Q m h t) :
    ∃ y b, am_mul Q e o l A y ∧ ro_real_square Q e o b ∧ IntrinsicSum Q y b t := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have ra := ad_axis w ab
  have rk := ad_axis w kn
  obtain ⟨s,aa⟩ := total A A
  have ta := (ri_double w ee).mpr aa
  obtain ⟨q,ar,_⟩ := am_total w ra r
  have sq := ag_distrib w tr (aq_comm w ta ra) ar ab
  obtain ⟨a,ka,_⟩ := am_total w rk A
  obtain ⟨y,ks,_⟩ := am_total w rk s
  obtain ⟨v,kq,_⟩ := am_total w rk q
  obtain ⟨_,la,_⟩ := am_total w (an_sum_axis w rk rk kk) A
  have lay := am_move w la am_refl am_refl (group.single (ad_right w group kk ka ka la)
    (ag_distrib w aa ka ka ks))
  obtain ⟨b,vh⟩ := total v h
  exact ⟨y,b,lay,ro_add w (ro_product w (roc_nonnegative w ck) (ro_product w pa pr ar) kq) ph vh,
    az_rotate w (ag_distrib w sq ks kq kn) vh mh⟩

theorem powers_unit_root (w : rw_marked Q e o f M D P) (nv : NormAt Q e o V e) :
    ∃ v, NormAt Q e o v e ∧ am_mul Q e o v v V := by
  obtain ⟨_,st,_⟩ := id nv
  obtain ⟨v,rv,vv⟩ := rr_root w (am_star_axis w st)
  obtain ⟨n,nn⟩ := scalar_norm w rv
  have ne := (rr_square_split w (norm_mul w nn nn vv nv) am_one_left).resolve_right
    (fun h => am_one_live w (ro_proper w (ro_diag w (norm_pair_axis w nn)) (ro_unit w).1 h).2)
  obtain ⟨y,sy,vy⟩ := nn
  exact ⟨v,⟨y,sy,am_move w vy am_refl am_refl ne⟩,vv⟩

#print axioms powers_difference
#print axioms powers_budget
#print axioms powers_unit_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
