import OPOrbitCarry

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

/-- Translating all three indices by a period preserves the carry. -/
theorem op_carry_period (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hz : CountPrime Q e o z)
    (ra : rpow_at Q e o r a p) (pe : CongruentCount Q e o z p e)
    (ht : rc_count Q e o t) (il : IntrinsicSum Q i a l)
    (carry : OPOrbitCarry Q e o r z g t i d) : OPOrbitCarry Q e o r z g t l d := by
  obtain ⟨j,k,v,s,q,x,y,ie,ig,iv,js,kq,vv,sq,xy⟩ := carry
  obtain ⟨j',le⟩ := (an_group w).reversible.toProbeSum.total l e
  obtain ⟨k',lg⟩ := (an_group w).reversible.toProbeSum.total l g
  have ja := bezout_translate w il (an_swap w ie) (an_swap w le)
  have ka := bezout_translate w il (an_swap w ig) (an_swap w lg)
  exact ⟨j',k',v,s,q,x,y,le,lg,op_orbit_period w hr hz ra pe ht il iv,
    op_orbit_period w hr hz ra pe ht ja js,op_orbit_period w hr hz ra pe ht ka kq,vv,sq,xy⟩

/-- More starting rows than carry words give two different starts
    whose carries agree at every index, using the return at a. -/
theorem op_carry_match (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e m) (three : IntrinsicSum Q m e n)
    (hr : rc_count Q e o r) (hz : CountPrime Q e o z)
    (rg : rpow_at Q e o r g b) (rb : IntrinsicSum Q r b c) (cm : CongruentCount Q e o z c m)
    (na : ¬ SameRow Q a o) (ra : rpow_at Q e o r a p)
    (pe : CongruentCount Q e o z p e) (la : rpow_at Q e o n a h)
    (bz : Smaller Q e o h z) :
    ∃ t u, rc_count Q e o t ∧ Smaller Q e o t z ∧ rc_count Q e o u ∧
      Smaller Q e o u z ∧ (¬ SameRow Q t u) ∧
      ∀ i, rc_count Q e o i → ∃ d h, OPOrbitCarry Q e o r z g t i d ∧
        OPOrbitCarry Q e o r z g u i h ∧ SameRow Q d h := by
  have hm := rc_succ (count_one w) two
  let F := OPOrbitCarry Q e o r z g
  have all : ∀ t i, rc_count Q e o t → Smaller Q e o t z → rc_count Q e o i →
      ∃ d, rc_count Q e o d ∧ Smaller Q e o d n ∧ F t i d :=
    fun _ _ ht _ hi => op_orbit_carry w two three hr hz rg rb cm ht hi
  have move : ∀ t i j d, SameRow Q i j → F t i d → F t j d := by
    rintro t i j d ij ⟨s,k,v,l,q,x,y,ie,ig,iv,sl,kq,vv,lq,xy⟩
    exact ⟨s,k,v,l,q,x,y,(ag_rows w ij am_refl am_refl).mp ie,
      (ag_rows w ij am_refl am_refl).mp ig,op_orbit_move w iv ij,sl,kq,vv,lq,xy⟩
  obtain ⟨t,u,ht,tz,hu,uz,diff,first⟩ :=
    op_word_match w (rc_succ hm three) (roc_live w hm three) la hz.1 bz F all move
  refine ⟨t,u,ht,tz,hu,uz,diff,?_⟩
  intro i hi
  refine op_orbit_extend w (rpow_count ra) na
    (fun k => ∃ d s, F t k d ∧ F u k s ∧ SameRow Q d s) first ?_ hi
  rintro k j _ kj ⟨d,s,left,right,ds⟩
  exact ⟨d,s,op_carry_period w hr hz ra pe ht kj left,
    op_carry_period w hr hz ra pe hu kj right,ds⟩

#print axioms op_carry_period
#print axioms op_carry_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
