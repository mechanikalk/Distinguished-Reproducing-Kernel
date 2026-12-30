import BCuOutput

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ u₁ v₁ t₁ p₁ q₁ s₁ : X}

/-- On the short equation with A = -1, B = 0 the zero point is not
    free. The two genuine strict choices still give all four corners
    and pass exactly the same comparison of readings at every depth. -/
def BCuControl (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ A h q k n G, IntrinsicSum Q e A o ∧ Whole Q e o A ∧ BUMask Q e o A o h ∧
    ¬ SameRow Q h o ∧ BUPoint Q e o A o o o ∧ BUPoint Q e o A o e o ∧
    ¬ BUFree Q e o A o (fun _ => False) o ∧
    ¬ BUSpan Q e o A o (fun _ => False) o e ∧
    IntrinsicSum Q e e q ∧ IntrinsicSum Q q e k ∧ IntrinsicSum Q k e n ∧
    rpow_at Q e o q q n ∧
    BCuDouble Q e o A o o o o (fun _ _ => False) (BVInsert Q (fun _ _ => False) o o) ∧
    BCuDouble Q e o A o e o o (BVInsert Q (fun _ _ => False) o o) G ∧
    BCuList Q e o A o k G ∧ BCuOutput Q e o A o h n G

theorem bcu_control (w : rw_marked Q e o f M D P) : BCuControl Q e o := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨A,eA⟩ := grp.reversible.onto e o
  have na : ¬ SameRow Q A o := fun ao => am_one_live w ((rc_add_zero w ao).mp eA)
  have hA : Whole Q e o A := .inr ⟨e,count_one w,eA⟩
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  obtain ⟨⟨h,mask,nh⟩,pt,only,no⟩ := bu_example w hA na
  have other : BUPoint Q e o A o e o :=
    ⟨zr_whole w (.inl (count_one w)),zr_whole w ho,e,A,o,o,o,
      ⟨e,am_one_left,am_one_left⟩,am_one_right w (am_star_axis w (whole_real w hA)),
      eA,(zero o).1,am_zero_left,(zero o).1⟩
  have empty := (bu_closed w (A := A) (B := o) (bu_begin am_refl)).2
  have closed := bu_span w empty (show BULive Q e o A o o from ⟨o,pt⟩)
  have miss := fun hit => am_one_live w ((only e).mp hit)
  have start := bcu_insert (bcu_empty am_refl) (zero e).1 pt (fun _ _ bad => bad.elim)
  obtain ⟨q,two⟩ := plus e e
  obtain ⟨k,three⟩ := plus q e
  obtain ⟨n,four⟩ := plus k e
  obtain ⟨G,path,rule⟩ := bcu_double w hA ho mask nh closed other miss (zero o).1 start
    (by
      rintro a _ (bad|⟨ao,_⟩)
      · exact bad.elim
      exact (only a).mpr ao) two three
  have qq := (rc_add_step w two three).mpr four
  have pow := rpow_succ (rpow_one w (cd_axis w (rc_succ (count_one w) two))) two
    ((ri_double w two).mpr qq)
  refine ⟨A,h,q,k,n,G,eA,hA,mask,nh,pt,other,no,miss,two,three,four,pow,?_,rule,path,
    bcu_output w hA ho mask nh path four⟩
  intro a b
  refine ⟨Or.inl,?_⟩
  rintro (yes|⟨_,_,_,_,_,_,bad,_⟩)
  · exact yes
  exact bad.elim

#print axioms BCuControl
#print axioms bcu_control
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
