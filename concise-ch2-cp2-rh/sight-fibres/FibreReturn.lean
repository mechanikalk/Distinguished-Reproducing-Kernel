import FibreJoint
import FibrePole
import FibreWitness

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
variable {K L : X → X → X → Prop}


/-- A single exceptional pair witnesses all three comparisons. The final
    universal clause classifies the singular measurements using this pair. -/
def FibreExample (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∃ d y a n k l x v b i j c u t,
    ap_value Q e o d y a ∧ ap_value Q e o y d n ∧ ¬ SameRow Q a n ∧
    IntrinsicSum Q a n o ∧ K d y k ∧ L d y l ∧ SameCell K L d y y d ∧ am_mul Q e o k l e ∧
    IntrinsicSum Q e e i ∧ IntrinsicSum Q i e j ∧ am_mul Q e o a n j ∧
    hs_cube Q e o i c ∧ IntrinsicSum Q c k o ∧
    FibreCoordinates Q e o a n k k x v b ∧ IntrinsicSum Q e j x ∧ SameRow Q v k ∧
    FibrePoint Q e o b x v ∧ ¬ FibreCritical Q e o x v ∧ FibreSingular Q e o b ∧ SameRow Q b o ∧
    (∃ z T D', JointCoordinates Q e o a k k v z T D' ∧ am_mul Q e o D' D' b ∧
      (∃ s, am_mul Q e o T T s ∧ am_mul Q e o z s b) ∧ JointCritical Q e o z T D' ∧
      SameRow Q T o ∧ SameRow Q D' o ∧
      ∀ r, am_mul Q e o r r z ↔ SameRow Q r a ∨ SameRow Q r n) ∧
    IntrinsicSum Q e a u ∧ IntrinsicSum Q e n t ∧ ¬ SameRow Q u t ∧
    FibrePoint Q e o c u o ∧ FibrePoint Q e o c t o ∧ ¬ FibreSingular Q e o c ∧
    (∃ p r m q s h X' Y' B', IntrinsicSum Q d d p ∧ ap_value Q e o p y r ∧
      K p y m ∧ L p y q ∧ IntrinsicSum Q r s o ∧ am_mul Q e o h q e ∧
      FibreCoordinates Q e o r s m h X' Y' B' ∧ ¬ SameRow Q m h ∧
      FibrePoint Q e o B' X' Y' ∧ ¬ FibreSingular Q e o B' ∧ ¬ SameRow Q B' o ∧
      ¬ ∃ C, FibrePoint Q e o C x v ∧ FibrePoint Q e o C X' Y') ∧
    (∀ r s m h X' Y' B', IntrinsicSum Q r s o → FibreCoordinates Q e o r s m h X' Y' B' →
      (FibreSingular Q e o B' ↔ SameRow Q r o ∨ SameRow Q r a ∨ SameRow Q r n))

theorem fibre_example (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    FibreExample Q e o K L := by
  obtain ⟨d,y,a,n,k,l,_,xy,yx,ne,xk,xl,yk,yl,_,_,ab,_,kl,i,j,c,two,three,prod,cube,neg⟩ :=
    sight_collision w kc lc
  obtain ⟨_,xy',as'⟩ := (kc _ _ _).mp xk
  obtain ⟨_,yx',ns'⟩ := (kc _ _ _).mp yk
  have ak := hs_shift_move w as' (ap_unique w xy' xy) am_refl
  have nk := hs_shift_move w ns' (ap_unique w yx' yx) am_refl
  have now : SameCell K L d y y d :=
    (sight_cell w kc lc).mp ⟨⟨k,xk,yk⟩,l,xl,yl⟩
  obtain ⟨u,t,x,v,z,_,b,_,eu,et,uk,tk,ut,plus,kz,vz,_,_,zz,_,_,_,same⟩ :=
    sight_balance w ab ak nk
  have coords : FibreCoordinates Q e o a n k k x v b :=
    ⟨u,t,z,eu,et,uk,tk,ut,kz,vz,zz⟩
  obtain ⟨point,reg,law⟩ := fibre_measured w ab coords
  have singular := law.mpr am_refl
  have bo := (fibre_singular w).mp singular
  obtain ⟨Z,T,D',joint,_,_,dd,eqn,test,hit,slopes,_⟩ := fibre_joint_result w ab coords
  have crossing := hit.mpr ⟨am_refl,ne⟩
  have smooth : ¬ FibreSingular Q e o c := fun bad =>
    ri_two_live w two ((hs_cube_zero w cube).mp ((fibre_singular w).mp bad))
  refine ⟨d,y,a,n,k,l,x,v,b,i,j,c,u,t,xy,yx,ne,ab,xk,xl,now,kl,two,three,prod,cube,neg,
    coords,plus j prod,same bo,point,reg,singular,bo,
    ⟨Z,T,D',joint,dd,eqn,crossing,test.mp crossing,slopes crossing⟩,
    eu,et,fun eq => ne ((an_group w).cancel eu et eq),
    ⟨k,o,uk,am_zero_left,an_swap w neg⟩,⟨k,o,tk,am_zero_left,an_swap w neg⟩,smooth,?_,?_⟩
  · obtain ⟨p,dp⟩ := (sight_scale w).1 d
    obtain ⟨r,m,q,s,h,py,pk,pl,rn,_,bal,neq,recip⟩ :=
      fibre_change w kc lc xy yx ne ab now dp
    obtain ⟨X',Y',B',read⟩ := fibre_extract bal
    obtain ⟨pt,_,iff'⟩ := fibre_measured w rn read
    have good : ¬ FibreSingular Q e o B' := fun bad => neq (iff'.mp bad)
    have live : ¬ SameRow Q B' o := fun eq => good ((fibre_singular w).mpr eq)
    refine ⟨p,r,m,q,s,h,X',Y',B',dp,py,pk,pl,rn,recip,read,neq,pt,good,live,?_⟩
    rintro ⟨C,old,new⟩
    exact live (am_trans (fibre_unique w pt new am_refl am_refl)
      (am_trans (fibre_unique w old point am_refl am_refl) bo))
  intro r s m h X' Y' B' rs read
  have test := (fibre_measured w rs read).2.2
  obtain ⟨g,h',_,eg,eh,⟨_,gg,gm⟩,⟨_,hh,hm⟩,_⟩ := read
  exact test.trans (sight_equal_cubes w two three ab prod ak nk rs
    ⟨g,_,eg,gg,gm⟩ ⟨h',_,eh,hh,hm⟩)

/-- A criterion on all cubics in the family, existence of coordinates for
    every cell, and witnesses from the selected tables at the same unit. -/
def FibreLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  (∀ b c x y u v, FibrePoint Q e o b x y → FibrePoint Q e o c u v →
    SameRow Q x u → SameRow Q y v → SameRow Q b c) ∧
  (∀ b, FibreSingular Q e o b ↔ SameRow Q b o) ∧
  (∀ b x y, FibrePoint Q e o b x y → FibreCritical Q e o x y →
    SameRow Q b o ∧ SameRow Q x o ∧ SameRow Q y o) ∧
  (∀ x y j, hs_cube Q e o x o → ¬ (SameRow Q x o ∧ SameRow Q y o) →
    am_mul Q e o y y j → ¬ SameRow Q j o) ∧
  (∀ x y, ∃ a k l n h t v b, ap_value Q e o x y a ∧ K x y k ∧ L x y l ∧
    IntrinsicSum Q a n o ∧ ac_recip Q e o h l ∧ FibreCoordinates Q e o a n k h t v b) ∧
  (∀ a n k h x y b, IntrinsicSum Q a n o → FibreCoordinates Q e o a n k h x y b →
    FibrePoint Q e o b x y ∧ ¬ FibreCritical Q e o x y ∧
    (FibreSingular Q e o b ↔ SameRow Q k h) ∧ JointResult Q e o a n k h y b) ∧
  (∀ a n k h x y b, IntrinsicSum Q a n o → FibreCoordinates Q e o a n k h x y b →
    SameRow Q h o → ¬ FibreSingular Q e o b) ∧
  FibrePole Q e o K L ∧ FibreExample Q e o K L

theorem fibre_solution (sol : rax_solution Q e K L) :
    ∃ o, Origin Q o ∧ FibreLaws Q e o K L := by
  obtain ⟨o,f,M,D,P,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,ra_origin w,fun _ _ _ _ _ _ => fibre_unique w,
    fun _ => fibre_singular w,fun _ _ _ => fibre_point_zero w,
    fun _ _ _ => fibre_infinity w,?_,?_,fun _ _ _ _ _ _ _ => fibre_blank w,
    fibre_pole w kc lc,fibre_example w kc lc⟩
  · intro x y
    obtain ⟨a,xy,_⟩ := ap_total w x y
    obtain ⟨⟨k,xk,_⟩,l,xl,_⟩ := ac_total w x y
    have ck := (kc _ _ _).mpr xk
    have cl := (lc _ _ _).mpr xl
    obtain ⟨n,h,neg,inv,bal⟩ := sight_cubic w kc lc xy ck cl
    obtain ⟨t,v,b,coords⟩ := fibre_extract bal
    exact ⟨a,k,l,n,h,t,v,b,xy,ck,cl,neg,inv,coords⟩
  intro a n k h x y b neg coords
  obtain ⟨point,regular,law⟩ := fibre_measured w neg coords
  exact ⟨point,regular,law,fibre_joint_result w neg coords⟩

/-- Only the locked datum is assumed. Establish the geometry before recording it. -/
theorem fibre_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      FibreLaws Q e o K L ∧ hs_member K L (FibreLaws Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,origin,result⟩ := fibre_solution sol
  exact ⟨o,_,_,origin,sol,result,(hs_member_rule sol _).mp result⟩

#print axioms FibreExample
#print axioms fibre_example
#print axioms FibreLaws
#print axioms fibre_solution
#print axioms fibre_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
