import OPClassEdge

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Every nonunit positive s yields a norm on the upper boundary.
    Any proper part of a divisor chain has distinct residue classes.
    The prime question is exactly the existence of a prime in class one. -/
theorem op_class_family (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (se : ¬ SameRow Q s e)
    (ss : am_mul Q e o s s k) (kk : am_mul Q e o k k h)
    (sum : IntrinsicSum Q h k d) (ks : am_mul Q e o k s t)
    (dt : am_mul Q e o d t x) (tt : am_mul Q e o t t u)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) :
    Smaller Q e o d u ∧
    (∀ p q, rc_count Q e o p → CountDvd Q e o p q → CountDvd Q e o q b →
      CongruentCount Q e o d p q → SameRow Q p q ∨ (SameRow Q p e ∧ SameRow Q q b)) ∧
    (CountPrime Q e o b ↔
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b ∧ CongruentCount Q e o d p e) := by
  have hk := count_mul w hs hs ss
  have nk := aq_live w ss ns ns
  have hh := count_mul w hk hk kk
  have hd := count_add w hh hk sum
  have nd : ¬ SameRow Q d o := fun h' => nk (ro_proper w (roc_nonnegative w hh)
    (roc_nonnegative w hk) ((ag_rows w am_refl am_refl h').mp sum)).2
  have ht := count_mul w hk hs ks
  have hx := count_mul w hd ht dt
  have ha := count_mul w hx hx xx
  obtain ⟨g,hg,ge⟩ := (rc_cases hk).resolve_left nk
  obtain ⟨r,de⟩ := (an_group w).reversible.toProbeSum.total d e
  obtain ⟨y,_,gr⟩ := cd_mul w hg (rc_succ hd de)
  obtain ⟨l,_,kd⟩ := cd_mul w hk hd
  obtain ⟨du,ye,uh⟩ := op_class_edge w hs ns se ss kk sum ks tt de ge gr kd
  have yu : Within Q e o y u := ⟨e,count_one w,ye⟩
  have ll : Within Q e o l l := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨i,hi,di⟩ := cd_trans w (show CountDvd Q e o d x from ⟨t,ht,dt⟩) ⟨x,hx,xx⟩
  have be := residue_symm (residue_add_multiple w (count_one w) hd nd hi di (an_swap w ae))
  refine ⟨du,?_,op_class_test w hx xx ae hd nd ht dt tt de hg ge gr yu kk kd uh ll⟩
  intro p q
  exact op_class_chain w hd nd (roc_live w ha ae) be
    (fun _ => op_class_whole w hx xx ae hd nd ht dt tt de hg ge gr yu kk kd uh ll)

#print axioms op_class_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
