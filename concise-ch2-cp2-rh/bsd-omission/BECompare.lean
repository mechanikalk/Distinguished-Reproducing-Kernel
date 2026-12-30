import BEFit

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Some finite omission makes every retained prime fit one fixed
    independent list. Its length is left unspecified. -/
def BEWitness (Q : X → X → Prop) (e o A B h j : X) : Prop :=
  ∃ t g G s C H, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ am_mul Q e o t h g ∧
    BORepeat Q e o (BUCoeff Q e o A B g) j G ∧
    BVPick Q e o A B s C H ∧ BEFit Q e o A B g H G

theorem be_witness (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hj : rc_count Q e o j) :
    BUIndependent Q e o A B j ↔ BEWitness Q e o A B h j := by
  constructor
  · rintro ⟨C,chain⟩
    obtain ⟨H,pick⟩ := bv_pick chain
    obtain ⟨t,g,ht,nt,th,all⟩ := be_clean w hA hB mask (bv_forget w pick).2.1
    obtain ⟨G,path⟩ := bo_supply (F:=BUCoeff Q e o A B g) hj
    refine ⟨t,g,G,j,C,H,ht,nt,th,path,pick,?_⟩
    intro p hp keep
    obtain ⟨R,read,rule⟩ := (all j G path).2 p hp keep
    exact ⟨R,read,fun v T got ep => (rule v T got ep).mpr am_refl⟩
  rintro ⟨t,g,G,s,C,H,ht,nt,th,path,pick,fit⟩
  obtain ⟨chain,marks,_⟩ := bv_forget w pick
  have hg := count_mul w ht ((bu_mask w hA hB).2 h mask).1 th
  exact ⟨C,bu_index w chain (be_length w hA hB hg (aq_live w th nt nh) marks path fit)⟩

/-- Two open implications. A fit must force smallness for the very
    reading that fits. Any small reading must allow a fit after some
    finite omission from the original curve. -/
def BEQuestion (Q : X → X → Prop) (e o A B h : X) : Prop :=
  ∀ t g j G, rc_count Q e o t → ¬ SameRow Q t o → am_mul Q e o t h g →
    BORepeat Q e o (BUCoeff Q e o A B g) j G →
      (∀ s C H, BVPick Q e o A B s C H → BEFit Q e o A B g H G → BOThin Q e o G) ∧
      (BOThin Q e o G → BEWitness Q e o A B h j)

theorem be_question (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) : BUClaim Q e o A B h ↔ BEQuestion Q e o A B h := by
  constructor
  · intro claim t g j G ht nt th path
    have hg := count_mul w ht ((bu_mask w hA hB).2 h mask).1 th
    have hj := (bo_layer w (bu_data w (bu_law w hA hB hg)) path).1
    have rule := (be_witness w hA hB mask nh hj).symm.trans
      ((claim j hj).trans (be_omit w hA hB mask ht nt th path))
    exact ⟨fun s C H pick fit => rule.mp ⟨t,g,G,s,C,H,ht,nt,th,path,pick,fit⟩,rule.mpr⟩
  intro ask j hj
  refine (be_witness w hA hB mask nh hj).trans ⟨?_,?_⟩
  · rintro ⟨t,g,G,s,C,H,ht,nt,th,path,pick,fit⟩
    exact (be_omit w hA hB mask ht nt th path).mpr
      ((ask t g j G ht nt th path).1 s C H pick fit)
  rintro ⟨G,path,small⟩
  exact (ask e h j G (count_one w) (am_one_live w) am_one_left path).2 small

theorem be_universal (w : rw_marked Q e o f M D P) :
    BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BEQuestion Q e o A B h := by
  constructor
  · exact fun eq A B hA hB h mask nh =>
      (be_question w hA hB mask nh).mp (eq A B hA hB h mask nh)
  exact fun eq A B hA hB h mask nh =>
    (be_question w hA hB mask nh).mpr (eq A B hA hB h mask nh)

#print axioms BEWitness
#print axioms be_witness
#print axioms BEQuestion
#print axioms be_question
#print axioms be_universal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
