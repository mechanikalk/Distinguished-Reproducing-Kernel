import RHCycleDiamond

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
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

/-- Compare a compact cell to the diagonal at the same first input.
    Equal cubes give equal norms, enough to recover the pair reading. -/
theorem label_unit (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (mir : hs_mirror Q e o f (e,x) (e,y)) (read : hs_read Q e o true e x e y q t) :
    (∃ r, K x x r ∧ K x y r) ↔ q = o := by
  constructor
  · rintro ⟨r,h,g⟩
    obtain ⟨d,xx,dc⟩ := (hs_compact w).mp ((k' _ _ _).mp h)
    obtain ⟨u,xy,uc⟩ := (hs_compact w).mp ((k' _ _ _).mp g)
    have yy := (hs_mirror_law w true mir mir d).mp xx
    have pos := compact_positive w xx
    obtain ⟨v,_,uv,_⟩ := am_star_total w (hs_axis w xy)
    obtain ⟨n,dd,_⟩ := am_total w (hs_axis w xx) d
    have nn := aq_live w dd pos.2 pos.2
    have norm := hs_cube_modulus w (ro_self w pos.1) uv dc uc dd
    exact (gram_unit (A₁:=(e,x)) (A₂:=(e,y)) w pin read).mp
      ⟨u,v,d,d,xy,hs_swap w xy uv,xx,yy,n,n,norm,dd,nn,am_one_left⟩
  intro zero
  obtain ⟨l,_,le,lx⟩ := (polar_row_iff w am_unit am_unit).mp ((exact_column_iff w pin read).mp zero)
  have el := am_congr w le (am_one_right w (ad_axis w le)) am_refl am_refl
  have ey := am_move w lx (am_rev el) am_refl am_refl
  obtain ⟨r,h,_⟩ := (compact_entries w k').2.2 x
  obtain ⟨d,xx,dc⟩ := (hs_compact w).mp ((k' _ _ _).mp h)
  exact ⟨r,h,(k' _ _ _).mpr ((hs_compact w).mpr
    ⟨d,hs_second w xx am_star_one am_one_left ey am_one_left,dc⟩)⟩

/-- Normalize the leading coefficient to the recovered unit, reflect the
    two other coordinates and compare two raw outputs of the compact table. -/
def CompactLabel (Q : X → X → Prop) (e o f : X) (K : X → X → X → Prop) (a b c : X) :=
  ∃ u v j k x y r, am_mul Q e o u a b ∧ am_mul Q e o v a c ∧
    am_star Q e o u j ∧ am_star Q e o v k ∧
    hp_coords Q e o f (e,u,v) x ∧ hp_coords Q e o f (e,j,k) y ∧ K x x r ∧ K x y r

theorem label_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (na : ¬ SameRow Q a o) (h : MirrorReading Q e o f a b c q) :
    CompactLabel Q e o f K a b c ↔ q = o := by
  have ra : Aligned Q e a := by
    obtain ⟨_,_,_,_,_,_,_,ax,_⟩ := h
    exact ax.1.1
  have at_chart : ∀ u v j k x y, am_mul Q e o u a b → am_mul Q e o v a c →
      am_star Q e o u j → am_star Q e o v k →
      hp_coords Q e o f (e,u,v) x → hp_coords Q e o f (e,j,k) y →
      ((∃ r, K x x r ∧ K x y r) ↔ q = o) := by
    intro u v j k x y ub vc uj vk ax by'
    obtain ⟨z,t,read⟩ := (hs_domain w (sign:=true) (x:=x) (y:=y) am_unit am_unit).mpr
      ⟨fun eq => am_one_live w ((hs_anisotropic w).mp eq).1,
       fun eq => am_one_live w ((hs_anisotropic w).mp eq).1⟩
    have mul : hp_smul Q e o a (e,u,v) (a,b,c) :=
      ⟨am_one_right w ra,aq_comm w ub ra,aq_comm w vc ra⟩
    have other : MirrorReading Q e o f e u v z :=
      ⟨e,j,k,x,y,t,⟨am_star_one,uj,vk⟩,ax,by',read⟩
    have eq := mirror_value w pin na mul other h
    cases eq
    exact label_unit w pin k' ⟨u,v,j,k,ax,by',am_star_one,uj,vk⟩ read
  constructor
  · rintro ⟨u,v,j,k,x,y,r,ub,vc,uj,vk,ax,by',xx,xy⟩
    exact (at_chart u v j k x y ub vc uj vk ax by').mp ⟨r,xx,xy⟩
  intro zero
  obtain ⟨_,_,_,_,_,_,_,ac,_⟩ := h
  obtain ⟨u,ub⟩ := ap_divide w ra ac.1.2.1 na
  obtain ⟨v,vc⟩ := ap_divide w ra ac.1.2.2 na
  obtain ⟨j,rj,uj,_⟩ := am_star_total w (ad_axis w ub)
  obtain ⟨k,rk,vk,_⟩ := am_star_total w (ad_axis w vc)
  obtain ⟨x,ax⟩ := hp_coords_total w (A:=(e,u,v)) ⟨am_unit,ad_axis w ub,ad_axis w vc⟩
  obtain ⟨y,by'⟩ := hp_coords_total w (A:=(e,j,k)) ⟨am_unit,rj,rk⟩
  obtain ⟨r,xx,xy⟩ := (at_chart u v j k x y ub vc uj vk ax by').mpr zero
  exact ⟨u,v,j,k,x,y,r,ub,vc,uj,vk,ax,by',xx,xy⟩

/-- The two labelled defects pass a single raw compact comparison. -/
def LabelLaws (Q : X → X → Prop) (e o f : X) (K : X → X → X → Prop) :=
  ∃ n d m, IntrinsicSum Q e e n ∧ IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧
    ∀ a b c, Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → Aligned Q e c →
      ∃ z t, CoefficientShift Q e o n a b z ∧ CoefficientShift Q e o m a c t ∧
        (∀ u, CoefficientShift Q e o n a b u → u = z) ∧
        (∀ v, CoefficientShift Q e o m a c v → v = t) ∧
        (CompactLabel Q e o f K a b c ↔ MirrorInsertion Q e o f a b c) ∧
        (CompactLabel Q e o f K a b c ↔ am_star Q e o z z ∧ am_star Q e o t t)

theorem label_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : CycleDiamond Q e o f i K L ∧ LabelLaws Q e o f K := by
  have cycle := cycle_diamond w pin k' l' hi
  refine ⟨cycle,?_⟩
  obtain ⟨_,_,n,m,d,_,_,two,_,four,five,_,_,_,_,_,_,all⟩ := cycle
  refine ⟨n,d,m,two,four,five,?_⟩
  intro a b c ra na rb rc
  obtain ⟨z,t,_,_,_,_,_,_,_,_,_,hz,ht,uz,ut,read,_,insert,eq,_⟩ := all a b c ra na rb rc
  have iff := (label_iff w pin k' na read).trans insert.symm
  exact ⟨z,t,hz,ht,uz,ut,iff,iff.trans eq⟩

theorem label_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧
      CycleDiamond Q e o f i K L ∧ LabelLaws Q e o f K ∧
      hs_member K L (CycleDiamond Q e o f i K L ∧ LabelLaws Q e o f K) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have both := label_laws w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,both.1,both.2,(hs_member_rule sol _).mp both⟩

theorem label_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧
      CycleDiamond Q e o f i K L ∧ LabelLaws Q e o f K ∧
      hs_member K L (CycleDiamond Q e o f i K L ∧ LabelLaws Q e o f K) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,label_from_datum h⟩

#print axioms label_unit
#print axioms CompactLabel
#print axioms label_iff
#print axioms LabelLaws
#print axioms label_laws
#print axioms label_from_datum
#print axioms label_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
