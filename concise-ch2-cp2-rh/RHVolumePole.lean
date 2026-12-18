import RHLineBasis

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
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}


-- Adapted from SignedRiesz.lean 18–110.
/-- For C the alternating product, the contraction is the volume of the
    three rows. l is a freely chosen volume scale, including zero. -/
def hp_represents (Q : X → X → Prop) (e o f : X) (sign : Bool)
    (l : X) (C T : X × X × X) (p : X) :=
  hp_coords Q e o f T p ∧ ∀ (A : X × X × X) x i j,
    hp_coords Q e o f A x → hp_dot Q e o A C i → am_mul Q e o l i j →
      hs_pair Q e o sign A.1 x T.1 p j

theorem hp_rep_unique (w : rw_marked Q e o f M D P) (rl : Aligned Q e l)
    (h : hp_represents Q e o f sign l C T p) (g : hp_represents Q e o f sign l C Z s) :
    hp_same Q T Z ∧ SameRow Q p s := by
  apply hp_separate w (sign := sign) h.1 g.1
  intro A x i j xa ai aj
  obtain ⟨r,dot⟩ := hp_dot_total w xa.1 C
  obtain ⟨t,lr,_⟩ := am_total w rl r
  exact am_trans (hs_unique w ai (h.2 A x r t xa dot lr))
    (hs_unique w (g.2 A x r t xa dot lr) aj)

theorem hp_riesz (w : rw_marked Q e o f M D P)
    (ct : hp_correct Q e o sign C T) (tp : hp_coords Q e o f T p) :
    hp_represents Q e o f sign e C T p := by
  refine ⟨tp,?_⟩
  intro A x i j xa dot ij
  have eq := am_congr w am_one_left ij am_refl am_refl
  obtain ⟨a,b,c,t,ai,bj,ck,jk,sum⟩ := dot
  have out : hp_dot Q e o A C j := ⟨a,b,c,t,ai,bj,ck,jk,(ag_rows w am_refl am_refl eq).mp sum⟩
  exact hp_evaluate w xa tp ct out

theorem hp_riesz_conjugate (w : rw_marked Q e o f M D P)
    (ct : hp_correct Q e o sign C T) (tp : hp_coords Q e o f T p)
    (xa : hp_coords Q e o f A x) (dot : hp_dot Q e o A C i) (ij : am_star Q e o i j) :
    hs_pair Q e o sign T.1 p A.1 x j :=
  hs_swap w (hp_evaluate w xa tp ct dot) ij

theorem hp_riesz_unique (w : rw_marked Q e o f M D P) (sign : Bool)
    (hb : hp_axes Q e B) (h : hp_wedge Q e o A B C) :
    ∃ T p, hp_correct Q e o sign C T ∧ hp_represents Q e o f sign e C T p ∧
      ∀ Z s, hp_represents Q e o f sign e C Z s → hp_same Q T Z ∧ SameRow Q p s := by
  obtain ⟨T,ct,ht⟩ := hp_correct_total w sign (hp_wedge_axes w hb h)
  obtain ⟨p,tp⟩ := hp_coords_total w ht
  have rep := hp_riesz w ct tp
  exact ⟨T,p,ct,rep,fun _ _ => hp_rep_unique w am_unit rep⟩

theorem hp_scaled_riesz (w : rw_marked Q e o f M D P)
    (ct : hp_correct Q e o sign C T) (tp : hp_coords Q e o f T p)
    (lm : am_star Q e o l m) (mt : hp_smul Q e o m T Z) (mp : am_mul Q e o m p s) :
    hp_represents Q e o f sign l C Z s := by
  refine ⟨hp_coords_scale w tp mt mp,?_⟩
  intro A x i j xa dot lij
  exact hs_second w (hp_evaluate w xa tp ct dot) (am_star_rev w lm) mt.1 mp lij

theorem hp_scaled_unique (w : rw_marked Q e o f M D P)
    (ct : hp_correct Q e o sign C T) (tp : hp_coords Q e o f T p) (rl : Aligned Q e l) :
    ∃ m Z s, am_star Q e o l m ∧ hp_smul Q e o m T Z ∧ am_mul Q e o m p s ∧
      hp_represents Q e o f sign l C Z s ∧
      ∀ U u, hp_represents Q e o f sign l C U u → hp_same Q Z U ∧ SameRow Q s u := by
  obtain ⟨m,rm,lm,_⟩ := am_star_total w rl
  obtain ⟨Z,mt⟩ := hp_smul_total w rm T
  obtain ⟨s,mp,_⟩ := am_total w rm p
  have rep := hp_scaled_riesz w ct tp lm mt mp
  exact ⟨m,Z,s,lm,mt,mp,rep,fun _ _ => hp_rep_unique w rl rep⟩

theorem hp_scaled_zero (w : rw_marked Q e o f M D P)
    (nl : ¬ SameRow Q l o) (lm : am_star Q e o l m) (mt : hp_smul Q e o m T Z) :
    hp_same Q Z (o,o,o) ↔ hp_same Q T (o,o,o) := by
  have nm : ¬ SameRow Q m o := fun z' => nl ((aq_star_zero w lm).mp z')
  have test {a b : X} (h : am_mul Q e o m a b) : SameRow Q b o ↔ SameRow Q a o :=
    ⟨fun z' => ((am_zero w h).mp z').resolve_left nm,
      fun z' => (am_zero w h).mpr (.inr z')⟩
  exact ⟨fun z' => ⟨(test mt.1).mp z'.1,(test mt.2.1).mp z'.2.1,(test mt.2.2).mp z'.2.2⟩,
    fun z' => ⟨(test mt.1).mpr z'.1,(test mt.2.1).mpr z'.2.1,(test mt.2.2).mpr z'.2.2⟩⟩

theorem hp_scaled_mixed (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s)
    (h : hp_exterior Q e o sign A.1 x B.1 y F.1 u G.1 v r)
    (rk : am_star Q e o r k) (lm : am_star Q e o l m) (ml : am_mul Q e o m l n)
    (mt : am_mul Q e o m T.1 a) (mp : am_mul Q e o m p b)
    (mz : am_mul Q e o m Z.1 c) (ms : am_mul Q e o m s d)
    (nk : am_mul Q e o n k t) : hs_pair Q e o sign a b c d t := by
  have tz := hs_swap w ((hp_lagrange w left right).mp h) rk
  obtain ⟨i,lk,_⟩ := am_total w (am_star_axis w lm) k
  obtain ⟨j,mi,_⟩ := am_total w (ad_axis w ml) i
  have jt := am_congr w (am_compose w ml lk mi) nk am_refl am_refl
  exact hs_first w (hs_second w tz (am_star_rev w lm) mz ms lk) mt mp
    (am_move w mi am_refl am_refl jt)

theorem hp_scaled_norm (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p)
    (h : hp_exterior Q e o sign A.1 x B.1 y A.1 x B.1 y r)
    (lm : am_star Q e o l m) (ml : am_mul Q e o m l n)
    (mt : am_mul Q e o m T.1 a) (mp : am_mul Q e o m p b)
    (nr : am_mul Q e o n r t) : hs_pair Q e o sign a b a b t :=
  hs_norm w ((hp_norm w left).mp h) (am_star_rev w lm) mt mp ml nr

#print axioms hp_rep_unique
#print axioms hp_riesz
#print axioms hp_riesz_conjugate
#print axioms hp_riesz_unique
#print axioms hp_scaled_riesz
#print axioms hp_scaled_unique
#print axioms hp_scaled_zero
#print axioms hp_scaled_mixed
#print axioms hp_scaled_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
