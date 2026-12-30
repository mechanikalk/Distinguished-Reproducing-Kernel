import RHChartArea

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
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem divide_vector (w : rw_marked Q e o f M D P)
    (rd : Aligned Q e d) (nd : ¬ SameRow Q d o) (u : X) :
    ∃ z, am_mul Q e o d z u := by
  obtain ⟨a,ra,_,_,da,_⟩ := am_inverse w rd nd
  obtain ⟨z,au,_⟩ := am_total w ra u
  obtain ⟨_,dz,_⟩ := am_total w rd z
  exact ⟨z,am_move w dz am_refl am_refl (am_rev (am_assoc w da au am_one_left dz))⟩

/-- The signed evaluation of a tilted vector is multiplied by D. -/
theorem tilt_read (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : Tilt Q e o sign x y u v)
    (pu : SignedProbe Q e o sign y u a) (da : am_mul Q e o d a b) :
    SignedProbe Q e o sign y v b := by
  obtain ⟨_,z,pu',ax,uz⟩ := h
  have ax' := am_move w ax (signed_unique w pu' pu) am_refl am_refl
  obtain ⟨c,pc⟩ := signed_total w sign y x
  obtain ⟨l,ac,_⟩ := am_total w (signed_axis w pu) c
  have sum := ad_right w (an_group w) (signed_base w base pc)
    am_one_left (aq_comm w ac (signed_axis w pc)) da
  exact signed_sum w pu (signed_scale w pc ax' ac) uz sum

/-- Solve u + φ(u)x = v by first solving D a = φ(v). -/
theorem tilt_solve (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (v : X) :
    ∃ u, Tilt Q e o sign x y u v := by
  obtain ⟨b,pb⟩ := signed_total w sign y v
  obtain ⟨a,ad⟩ := ap_divide w (hs_axis w base) (signed_axis w pb) nd
  obtain ⟨z,ax,_⟩ := am_total w (ad_axis w ad) x
  obtain ⟨u,zu⟩ := (an_group w).reversible.onto z v
  obtain ⟨i,pi⟩ := signed_total w sign y u
  obtain ⟨c,pc⟩ := signed_total w sign y x
  obtain ⟨k,ac,_⟩ := am_total w (ad_axis w ad) c
  have ka := an_swap w (ag_distrib w (signed_base w base pc)
    (am_one_right w (ad_axis w ad)) ac ad)
  obtain ⟨l,ki⟩ := (an_group w).reversible.toProbeSum.total k i
  have ia := (an_group w).cancel ki ka
    (signed_unique w (signed_sum w (signed_scale w pc ax ac) pi zu ki) pb)
  exact ⟨u,i,z,pi,am_move w ax (am_rev ia) am_refl am_refl,an_swap w zu⟩

/-- The inverse graph is admitted exactly off the pole. -/
def ChartMetric (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v : X) :=
  ¬ hs_pair Q e o sign e x e y o ∧ ChartBack Q e o sign x y v u

theorem metric_solve (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u : X) :
    ∃ v, ChartMetric Q e o sign x y u v := by
  obtain ⟨z,dz⟩ := divide_vector w (hs_axis w base) nd u
  obtain ⟨v,vz⟩ := tilt_solve w base nd z
  exact ⟨v,fun h => nd (hs_unique w base h),d,z,base,vz,dz⟩

/-- Let p = x / D. Then D times the response to u plus φ(u)p is u. -/
theorem metric_chart (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (dp : am_mul Q e o d p x)
    (h : ChartMetric Q e o sign x y u v) (pu : SignedProbe Q e o sign y u a)
    (dv : am_mul Q e o d v b) (at' : am_mul Q e o a p t) :
    IntrinsicSum Q b t u := by
  obtain ⟨_,_,z,base',tilt,dz'⟩ := h
  have dz := am_move w dz' (hs_unique w base' base) am_refl am_refl
  obtain ⟨i,k,pi,ix,vk⟩ := tilt
  have rd := hs_axis w base
  obtain ⟨j,di,_⟩ := am_total w rd i
  obtain ⟨l,dj,_⟩ := am_total w rd j
  have la := signed_unique w (signed_scale w (tilt_read w base ⟨i,k,pi,ix,vk⟩ pi di) dz dj) pu
  obtain ⟨s,dk,_⟩ := am_total w rd k
  have jx := am_compose w di ix dk
  have jp := am_move w at' (am_rev la) am_refl am_refl
  have st := am_assoc w (aq_comm w dj (am_closed w di (ad_axis w ix))) dp jp jx
  exact ag_distrib w vk dv (am_move w dk am_refl am_refl (am_rev st)) dz

theorem metric_unique (w : rw_marked Q e o f M D P)
    (h : ChartMetric Q e o sign x y u v) (k : ChartMetric Q e o sign x y u z) :
    SameRow Q v z := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  have nd := fun z => h.1 ((hs_zero w base).mp z)
  have rd := hs_axis w base
  obtain ⟨p,dp⟩ := divide_vector w rd nd x
  obtain ⟨a,pu⟩ := signed_total w sign y u
  obtain ⟨_,dv,_⟩ := am_total w rd v
  obtain ⟨_,dz,_⟩ := am_total w rd z
  obtain ⟨_,at',_⟩ := am_total w (signed_axis w pu) p
  exact (am_cancel w nd dv dz).mpr ((an_group w).cancel
    (an_swap w (metric_chart w base dp h pu dv at'))
    (an_swap w (metric_chart w base dp k pu dz at')) am_refl)

#print axioms divide_vector
#print axioms tilt_read
#print axioms tilt_solve
#print axioms ChartMetric
#print axioms metric_solve
#print axioms metric_chart
#print axioms metric_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
