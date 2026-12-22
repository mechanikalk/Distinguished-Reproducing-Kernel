import OPChorusTogether

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At distinct marks a common hit gives two different even inputs
    above the bound. Their prime norms have exactly the marked rows. -/
theorem op_chorus_norms {L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (pq : OPNestRead Q e o d b p q) (ri : OPNestRead Q e o d b r i)
    (cop : CountCoprime Q e o q i)
    (hq : OPResidueBand Q e o L q) (hi : OPResidueBand Q e o L i)
    (hz : rc_count Q e o z) (hk : rc_count Q e o k)
    (pp : am_mul Q e o p p a) (rr : am_mul Q e o r r c)
    (first : ∀ t s F W, rc_count Q e o t → Within Q e o t L → am_mul Q e o z t s →
      IntrinsicSum Q s d F → OPBatch Q e o F o k W → (CountDvd Q e o a W ↔ SameRow Q t q))
    (second : ∀ t s F W, rc_count Q e o t → Within Q e o t L → am_mul Q e o z t s →
      IntrinsicSum Q s d F → OPBatch Q e o F o k W → (CountDvd Q e o c W ↔ SameRow Q t i))
    (diff : ¬ SameRow Q p r)
    (hit : ∃ t s F W, rc_count Q e o t ∧ Within Q e o t L ∧ am_mul Q e o z t s ∧
      IntrinsicSum Q s d F ∧ OPBatch Q e o F o k W ∧ CountDvd Q e o a W ∧ CountDvd Q e o c W) :
    ∃ x y u v, rc_count Q e o x ∧ rc_count Q e o y ∧ (¬ SameRow Q x y) ∧
      Smaller Q e o b x ∧ Smaller Q e o b y ∧ CountDvd Q e o d x ∧ CountDvd Q e o d y ∧
      Smaller Q e o x p ∧ Smaller Q e o y r ∧
      am_mul Q e o x x u ∧ IntrinsicSum Q u e p ∧ CountPrime Q e o p ∧
      am_mul Q e o y y v ∧ IntrinsicSum Q v e r ∧ CountPrime Q e o r := by
  obtain ⟨left,right⟩ := (op_chorus_together w two pq ri cop hq hi hz hk pp rr first second).mp hit
  obtain ⟨hp,_,x,u,n,hx,bx,dx,xp,xx,ue,pe⟩ := left
  obtain ⟨hr,_,y,v,m,hy,by',dy,yr,yy,ve,re⟩ := right
  have np := am_congr w pe (am_one_right w (cd_axis w hp.1)) am_refl am_refl
  have mr := am_congr w re (am_one_right w (cd_axis w hr.1)) am_refl am_refl
  have up := (ag_rows w am_refl am_refl np).mp ue
  have vr := (ag_rows w am_refl am_refl mr).mp ve
  refine ⟨x,y,u,v,hx,hy,?_,bx,by',dx,dy,xp,yr,xx,up,hp,yy,vr,hr⟩
  intro xy
  have uv := am_congr w xx yy xy xy
  exact diff ((an_group w).single ((ag_rows w uv am_refl am_refl).mp up) vr)

#print axioms op_chorus_norms
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
