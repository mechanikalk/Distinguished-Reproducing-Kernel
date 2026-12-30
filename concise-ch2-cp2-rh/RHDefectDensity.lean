import RHChartReturn
import RHDefectOrbit
import RHDefectBound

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

/-- A determinant match is an existential test. At a mixed pole there is
    no response determinant, so equality cannot hold by a zero convention. -/
def DensityMatch (Q : X → X → Prop) (e o f : X) (sign : Bool) (x y z : X) :=
  ∃ m, PlaneDet Q e o f (FirstResponse Q e o sign x x) m ∧
       PlaneDet Q e o f (FirstResponse Q e o sign y z) m

theorem compact_match (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    DensityMatch Q e o f true x y z ↔ ∃ a, K x x a ∧ K y z a := by
  have det := (determinant_faces (L:=ac_partner Q e o) w k' (fun _ _ _ => Iff.rfl))
  obtain ⟨axis,_,diagonal⟩ := compact_entries w k'
  constructor
  · rintro ⟨m,first,second⟩
    obtain ⟨a,ka,_⟩ := diagonal x
    obtain ⟨b,kb,_⟩ := (ac_total w y z).1
    have ab := (k' _ _ _).mpr kb
    have ma := am_reverse w ((metric_inverse_area w ((det x x a).1.mp ka)).mp
      ((response_det w).mp first))
    have mb := am_reverse w ((metric_inverse_area w ((det y z b).1.mp ab)).mp
      ((response_det w).mp second))
    have nm := fun zero => am_one_live w ((am_zero w ma).mpr (.inl zero))
    have eq := pin (rw_exact pin (axis _ _ _ ab)) ((am_cancel w nm ma mb).mpr am_refl)
    cases eq
    exact ⟨_,ka,ab⟩
  rintro ⟨a,ka,kb⟩
  obtain ⟨⟨_,m,c,kc,_,_,first,cm⟩,_⟩ :=
    radial_density (L:=ac_partner Q e o) w pin k' (fun _ _ _ => Iff.rfl) x
  have ca := (compact_entries w k').2.1 _ _ _ _ kc ka
  exact ⟨m,first,(response_det w).mpr ((metric_inverse_area w ((det y z a).1.mp kb)).mpr
    (am_move w cm ca am_refl am_refl))⟩

/-- For any two markers, equality of just one face's forward determinant
    already forces the other face, the common orbit and the energy. -/
theorem marker_density (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (first : EnergyMarker Q e o h x t H) (second : EnergyMarker Q e o h y s J) (sign : Bool) :
    (DensityMatch Q e o f sign x y y ↔ H = J) ∧
    (DensityMatch Q e o f sign x y y ↔ t = s) ∧
    (DensityMatch Q e o f sign x y y ↔ ∃ R, TableAction K R ∧ TableAction L R ∧ R x y) := by
  obtain ⟨energy,action,_⟩ := marker_orbit w pin k' l' first second
  obtain ⟨bx,_,_,xx,_⟩ := first
  have by' := second.1
  obtain ⟨diag,move,all⟩ := shell_orbit (y:=y) w k' l' xx
  have test : DensityMatch Q e o f sign x y y ↔ t = s := by
    cases sign
    · constructor
      · rintro ⟨m,hm,gm⟩
        exact action.mp (move.mp (diag.mp (.inr ⟨m,(partner_density w l' bx).mpr hm,
          (partner_density w l' by').mpr gm⟩)))
      intro eq
      obtain ⟨m,hm,_⟩ := (partner_entries w l').2.2 x bx
      exact ⟨m,(partner_density w l' bx).mp hm,
        (partner_density w l' by').mp (((all (action.mpr eq)).2 m).mp hm)⟩
    refine (compact_match w pin k').trans ⟨fun h => action.mp (move.mp (diag.mp (.inl h))),?_⟩
    intro eq
    obtain ⟨m,hm,_⟩ := (compact_entries w k').2.2 x
    exact ⟨m,hm,((all (action.mpr eq)).1 m).mp hm⟩
  exact ⟨test.trans energy.symm,test,test.trans action.symm⟩

/-- The only readings are the coefficient ratios, their conjugates and
    two first-order response determinants at the resulting points. -/
def DensityLabel (Q : X → X → Prop) (e o f a b c : X) :=
  ∃ u v j k x y, am_mul Q e o u a b ∧ am_mul Q e o v a c ∧
    am_star Q e o u j ∧ am_star Q e o v k ∧
    hp_coords Q e o f (e,u,v) x ∧ hp_coords Q e o f (e,j,k) y ∧
    DensityMatch Q e o f true x x y

theorem density_label_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    DensityLabel Q e o f a b c ↔ CompactLabel Q e o f K a b c := by
  constructor
  · rintro ⟨u,v,j,k,x,y,p,q,r,s,h,g,m⟩
    obtain ⟨t,xx,xy⟩ := (compact_match w pin k').mp m
    exact ⟨u,v,j,k,x,y,t,p,q,r,s,h,g,xx,xy⟩
  rintro ⟨u,v,j,k,x,y,t,p,q,r,s,h,g,xx,xy⟩
  exact ⟨u,v,j,k,x,y,p,q,r,s,h,g,(compact_match w pin k').mpr ⟨t,xx,xy⟩⟩

def DensityLaws (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) :=
  ChartLaws Q e o f K L ∧ MarkerLaws Q e o i K L ∧
  (∀ h x y t s H J, EnergyMarker Q e o h x t H → EnergyMarker Q e o h y s J → ∀ sign,
    (DensityMatch Q e o f sign x y y ↔ H = J) ∧
    (DensityMatch Q e o f sign x y y ↔ t = s) ∧
    (DensityMatch Q e o f sign x y y ↔ ∃ R, TableAction K R ∧ TableAction L R ∧ R x y)) ∧
  (∃ n d m, IntrinsicSum Q e e n ∧ IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧
    ∀ a b c, Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → Aligned Q e c →
      ∃ z t, CoefficientShift Q e o n a b z ∧ CoefficientShift Q e o m a c t ∧
        (∀ u, CoefficientShift Q e o n a b u → u = z) ∧
        (∀ v, CoefficientShift Q e o m a c v → v = t) ∧
        (DensityLabel Q e o f a b c ↔ MirrorInsertion Q e o f a b c) ∧
        (DensityLabel Q e o f a b c ↔ am_star Q e o z z ∧ am_star Q e o t t)) ∧
  DensityLabel Q e o f e e e ∧ ∃ j, Turn Q e o j ∧ ¬ DensityLabel Q e o f e e j

theorem density_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : DensityLaws Q e o f i K L := by
  obtain ⟨ok,j,turn,bad⟩ := bound_examples w pin k' l'
  obtain ⟨_,n,d,m,two,four,five,all⟩ := label_laws w pin k' l' hi
  refine ⟨chart_laws w pin k' l',marker_laws w pin k' l' hi,
    fun _ _ _ _ _ _ _ => marker_density w pin k' l',⟨n,d,m,two,four,five,?_⟩,
    (density_label_iff w pin k').mpr ((weak_label_iff w pin k').mp ok),
    j,turn,fun test => bad ((weak_label_iff w pin k').mpr ((density_label_iff w pin k').mp test))⟩
  intro a b c ra na rb rc
  obtain ⟨z,t,hz,ht,uz,ut,ins,adj⟩ := all a b c ra na rb rc
  exact ⟨z,t,hz,ht,uz,ut,(density_label_iff w pin k').trans ins,(density_label_iff w pin k').trans adj⟩

theorem density_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ DensityLaws Q e o f i K L ∧
      hs_member K L (DensityLaws Q e o f i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := density_laws w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem density_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ DensityLaws Q e o f i K L ∧
      hs_member K L (DensityLaws Q e o f i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,density_from_datum h⟩

#print axioms DensityMatch
#print axioms compact_match
#print axioms marker_density
#print axioms DensityLabel
#print axioms density_label_iff
#print axioms DensityLaws
#print axioms density_laws
#print axioms density_from_datum
#print axioms density_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
