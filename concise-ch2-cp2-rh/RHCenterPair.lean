import RHCenterTrace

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


theorem center_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ee : IntrinsicSum Q e e a) (ae : IntrinsicSum Q a e b) :
    ∃ j, am_mul Q e o j b e ∧ am_star Q e o j j ∧ ∀ k, am_mul Q e o k b e → k = j := by
  have pb := three_positive w ee ae
  have rb := am_star_axis w (ro_self w pb.1)
  obtain ⟨j,jb⟩ := ap_divide w rb am_unit pb.2
  refine ⟨j,jb,ro_self w (ro_quot w pb.1 (ro_unit w).1 pb.2 jb),?_⟩
  intro k kb
  exact pin (rw_exact pin (ad_axis w jb))
    ((am_cancel w pb.2 (aq_comm w kb rb) (aq_comm w jb rb)).mpr am_refl)

theorem projector_scalar_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (aa : hs_form Q e o sign A A a) (na : ¬ SameRow Q a o)
    (tr : CarrierTrace Q e o f (Chain (CarrierScalar Q e o j) (Projector Q e o sign A)) t) :
    t = j := by
  have scale : ∀ U V, Chain (CarrierScalar Q e o j) (Projector Q e o sign A) U V →
      ∃ C, Projector Q e o sign A U C ∧ hs_smul Q e o j C V := by
    rintro U V ⟨B,⟨ru,s⟩,p⟩
    obtain ⟨C,h⟩ := projector_axes w aa na U ru
    obtain ⟨D,sc⟩ := carrier_scale w (ad_axis w s.1) C
    obtain ⟨eq,eq'⟩ := projector_single w (projector_smul w h s sc) p
    exact ⟨C,h,am_move w sc.1 am_refl am_refl eq,am_move w sc.2 am_refl am_refl eq'⟩
  obtain ⟨r,h,jr⟩ := carrier_scaled_trace w scale (fun _ _ => projector_out w) tr
  have eq := (projector_trace w pin aa na).mp h
  subst r
  exact pin (rw_exact pin (ad_axis w jr))
    (am_congr w jr (am_one_right w (ad_axis w jr)) am_refl am_refl)

/-- The two subtractions contribute one scalar in total: the
    intermediate centered map already has zero trace. -/
theorem centered_pair_value (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ee : IntrinsicSum Q e e a) (ae : IntrinsicSum Q a e b) (jb : am_mul Q e o j b e)
    (pair : GramCross Q e o sign A B B A r)
    (tr : CarrierTrace Q e o f (Chain (CenteredProjection Q e o sign j A)
      (CenteredProjection Q e o sign j B)) t) : IntrinsicSum Q j t r := by
  have save := pair
  obtain ⟨_,_,_,_,_,_,aa,bb,_,_,_,dc,nl,_⟩ := save
  have na := fun z => nl ((am_zero w dc).mpr (.inl z))
  have nb := fun z => nl ((am_zero w dc).mpr (.inr z))
  obtain ⟨p,q,first,second,qt⟩ := carrier_diff_after w
    (fun _ _ => centered_split w) (fun _ _ => scalar_output w) tr
  obtain ⟨c,h,jc⟩ := carrier_scaled_trace (S:=CenteredProjection Q e o sign j A) (i:=j) w
    (by
      rintro U V ⟨C,h,_,s⟩
      exact ⟨C,h,s⟩)
    (fun _ _ h => (centered_axes w h).2) second
  have eq := (centered_trace w pin aa na ee ae jb).mp h
  subst c
  have qo := (am_zero w jc).mpr (.inr am_refl)
  have g := an_group w
  have pt := g.single ((ag_rows w qo am_refl am_refl).mp qt)
    (g.reversible.toProbeSum.zero g.origin t).1
  obtain ⟨x,y,u,v,yp⟩ := carrier_diff_before w (fun _ _ => centered_split w)
    (fun _ _ => scalar_output w) (projector_axes w bb nb) (fun _ _ => projector_out w)
    (fun s t => projector_add w s t) first
  have xr := (projector_pair_trace w pin pair).mp u
  have yj := projector_scalar_trace w pin bb nb v
  subst x
  subst y
  exact (ag_rows w am_refl pt am_refl).mp yp

theorem centered_pair_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ee : IntrinsicSum Q e e a) (ae : IntrinsicSum Q a e b) (jb : am_mul Q e o j b e)
    (pair : GramCross Q e o sign A B B A r) :
    CarrierTrace Q e o f (Chain (CenteredProjection Q e o sign j A)
      (CenteredProjection Q e o sign j B)) t ↔ IntrinsicSum Q j t r := by
  refine ⟨centered_pair_value w pin ee ae jb pair,?_⟩
  intro jt
  have save := pair
  obtain ⟨_,_,_,_,_,_,aa,bb,_,_,_,dc,nl,rl⟩ := save
  have rj := ad_axis w jb
  have first := centered_total w aa (fun z => nl ((am_zero w dc).mpr (.inl z))) rj
  have second := centered_total w bb (fun z => nl ((am_zero w dc).mpr (.inr z))) rj
  obtain ⟨s,tr⟩ := carrier_trace_total (R:=Chain (CenteredProjection Q e o sign j A)
      (CenteredProjection Q e o sign j B)) w (by
    intro U ru
    obtain ⟨V,h⟩ := first U ru
    obtain ⟨W,g⟩ := second V (centered_axes w h).2
    exact ⟨W,V,h,g⟩) (by
    rintro U V ⟨_,_,p⟩
    exact (centered_axes w p).2)
  have eq := (an_group w).cancel (centered_pair_value w pin ee ae jb pair tr) jt am_refl
  have st : s = t := pin (rw_exact pin (az_diff_axis w rj (ad_axis w rl) jt)) eq
  exact st ▸ tr

#print axioms center_unique
#print axioms projector_scalar_trace
#print axioms centered_pair_value
#print axioms centered_pair_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
