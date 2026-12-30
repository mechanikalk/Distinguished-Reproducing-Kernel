import BIvReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- After a single cutoff each count lies between consecutive starts
    of the same residue class. The first start is beyond b and at
    least one full period from the origin. -/
theorem bop_cover (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (hb : rc_count Q e o b) :
    ∃ c, rc_count Q e o c ∧ ∀ n, rc_count Q e o n → Within Q e o c n →
      ∃ z j i, rc_count Q e o z ∧ ¬ SameRow Q z o ∧ Within Q e o b z ∧
        CongruentCount Q e o u z a ∧ rc_count Q e o j ∧ Within Q e o j u ∧
        IntrinsicSum Q z j n ∧ IntrinsicSum Q z u i ∧ CongruentCount Q e o u i a ∧
        Within Q e o u z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,bu⟩ := plus b u
  have hs := count_add w hb hu bu
  obtain ⟨p,hp,us⟩ := cd_mul w hu hs
  have sp := be_mono w hs (be_pos w hu nu) (am_one_right w (cd_axis w hs))
    (aq_comm w us (cd_axis w hs))
  obtain ⟨c,ap⟩ := plus a p
  have hc := count_add w ha hp ap
  have ac := residue_add_multiple w ha hu nu hs us ap
  have sc := within_trans w sp ⟨a,ha,an_swap w ap⟩
  refine ⟨c,hc,?_⟩
  rintro n _ ⟨d,hd,cd⟩
  obtain ⟨q,j,hq,hj,⟨r,hr,_,jr⟩,v,uq,vj⟩ := residue_exists w hd hu nu
  have hv := count_mul w hu hq uq
  obtain ⟨z,cv⟩ := plus c v
  have hz := count_add w hc hv cv
  have sz := within_trans w sc ⟨v,hv,cv⟩
  have uz := within_trans w ⟨b,hb,an_swap w bu⟩ sz
  have nz : ¬ SameRow Q z o := by
    intro zo
    obtain ⟨l,hl,ul⟩ := uz
    exact nu (ro_proper w (roc_nonnegative w hu) (roc_nonnegative w hl)
      ((ag_rows w am_refl am_refl zo).mp ul)).1
  have za := residue_symm (residue_trans w hu ac (residue_add_multiple w hc hu nu hq uq cv))
  obtain ⟨i,zu⟩ := plus z u
  have zi := residue_add_multiple w hz hu nu (count_one w) (am_one_right w (cd_axis w hu)) zu
  exact ⟨z,j,i,hz,nz,within_trans w ⟨u,hu,bu⟩ sz,za,hj,⟨r,hr,jr⟩,defect_assoc w cv vj cd,
    zu,residue_trans w hu (residue_symm zi) za,uz⟩

#print axioms bop_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
