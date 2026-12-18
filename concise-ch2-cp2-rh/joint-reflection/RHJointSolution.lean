import RHJointSum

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

/-- A collection of conclusions. No comparison at a proposed zero
    occurs in the hypotheses of the return theorem. -/
def JointReadings (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  ∃ o t n k, Origin Q o ∧ IntrinsicSum Q e e t ∧ IntrinsicSum Q t e n ∧
    IntrinsicSum Q t t k ∧ ∀ s, Aligned Q e s →
    ∃ a d b H J m z R W u v y p q, IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
      am_star Q e o d b ∧ IntrinsicSum Q d b H ∧ IntrinsicSum Q b J d ∧
      NormAt Q e o d m ∧ am_mul Q e o d d z ∧
      (∀ c r, Casimir Q e o s c → IntrinsicSum Q c e r → SameRow Q r z) ∧
      am_star Q e o H H ∧ (∃ j, am_star Q e o J j ∧ IntrinsicSum Q J j o) ∧
      (∀ x y u v a, am_mul Q e o H x y → am_mul Q e o H u v →
        (ap_value Q e o y u a ↔ ap_value Q e o x v a)) ∧
      (∀ x y u v t a, am_mul Q e o J x y → am_mul Q e o J u v → IntrinsicSum Q v t o →
        (ap_value Q e o y u a ↔ ap_value Q e o x t a)) ∧
      NormAt Q e o H R ∧ NormAt Q e o J W ∧ IntrinsicSum Q m m u ∧ IntrinsicSum Q u u v ∧
      IntrinsicSum Q R W v ∧ am_star Q e o z y ∧ IntrinsicSum Q y p z ∧
      am_mul Q e o J H p ∧ NormAt Q e o p q ∧ am_mul Q e o W R q ∧
      (SameRow Q H o ↔ Critical Q e o s) ∧
      (hs_match K L d b b d → am_star Q e o z z ∨ (IntrinsicSum Q z y o ∧ am_mul Q e o m m n)) ∧
      (∃ r l g C h A x, K d b r ∧ L d b l ∧ ac_recip Q e o l g ∧ IntrinsicSum Q r g C ∧
        IntrinsicSum Q n n h ∧ am_mul Q e o z z A ∧ am_mul Q e o h A x ∧ IntrinsicSum Q t x C ∧
        (WindowLe Q e o t m → ro_less Q e o R k → (am_star Q e o C C ↔ Critical Q e o s))) ∧
      (WindowLe Q e o t m → ro_less Q e o R k →
        (¬ SameRow Q J o) ∧ (hs_match K L d b b d ↔ am_star Q e o z z) ∧
        (am_star Q e o z z ↔ Critical Q e o s))

/-- Every scalar has both adjoint parts. The centered square is the
    same shift for every realization of the earlier Casimir. -/
theorem joint_solution (sol : rax_solution Q e K L) : JointReadings Q e K L := by
  obtain ⟨o,_,_,_,_,w,kval,lval⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨t,two⟩ := total e e
  obtain ⟨n,three⟩ := total t e
  obtain ⟨k,four⟩ := total t t
  refine ⟨o,t,n,k,ra_origin w,two,three,four,?_⟩
  intro s rs
  obtain ⟨a,d,b,H,R,sa,ad,db,dh,hh,_,line,shift⟩ := gap_parameter w rs
  have rd := am_star_axis w db
  obtain ⟨J,bj⟩ := group.reversible.onto b d
  obtain ⟨W,jw⟩ := scalar_norm w (az_diff_axis w (am_star_axis w (am_star_rev w db)) rd bj)
  obtain ⟨m,dm,_⟩ := am_total w rd b
  obtain ⟨z,dz,_⟩ := am_total w rd d
  obtain ⟨u,mm⟩ := total m m
  obtain ⟨v,uu⟩ := total u u
  have hr : NormAt Q e o H R := ⟨H,ap_star_add w db (am_star_rev w db) dh (an_swap w dh),hh⟩
  obtain ⟨sh,sj,rw,y,p,q,zy,yp,jh,np,wr⟩ := joint_parts w db dm dz dh bj hr jw mm uu
  obtain ⟨opH,opJ⟩ := joint_operators w sh sj
  have both := joint_line w kval lval two three four rs sa ad db dm dz dh bj hr jw mm uu
  obtain ⟨r,l,g,C,h,A,x,read,other,inv,rg,six,zz,ha,tx,real⟩ :=
    joint_sum w kval lval two three four db dm dz dh hh zy
  exact ⟨a,d,b,H,J,m,z,R,W,u,v,y,p,q,sa,ad,db,dh,bj,⟨b,db,dm⟩,dz,
    fun _ _ cs cr => am_congr w (shift _ _ cs cr) dz am_refl am_refl,
    sh,sj,opH,opJ,hr,jw,mm,uu,rw,zy,yp,jh,np,wr,line,
    joint_reversal w kval lval two three db dm dz zy,
    ⟨r,l,g,C,h,A,x,read,other,inv,rg,six,zz,ha,tx,
      fun low strip => (real low strip).trans (both low strip).2.2⟩,both⟩

#print axioms JointReadings
#print axioms joint_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
