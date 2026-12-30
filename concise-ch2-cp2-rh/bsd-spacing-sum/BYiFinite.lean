import BYiForce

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A finite implication for one endpoint. The bound on the filtered
    pass and the failure on the original row are both read at n.
    The required prime exclusion depends only on r and d. -/
def BYiFinite (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (r l : X) : Prop :=
  ∀ h, rc_count Q e o h → ¬ SameRow Q h o → BACovers Q e o l h →
  ∀ m n u s k j x g a z y, rc_count Q e o m → rc_count Q e o n → ¬ SameRow Q n o →
    BOTotal Q e o F n u → am_mul Q e o n n s →
    (SameRow Q k m ∨ IntrinsicSum Q k m o) → IntrinsicSum Q k j o →
    am_mul Q e o k u x → Smaller Q e o s x → am_mul Q e o r s g →
    IntrinsicSum Q m m a →
    BOTotal Q e o (BDsPass Q e o (BSpRough Q e o h (BAOnes Q e)) F) n z →
    am_mul Q e o a z y → Box Q e o y s →
    ∃ p A, BYiRun Q e o F n h j p A ∧ Smaller Q e o g A

theorem byi_force (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (hd : rc_count Q e o d) :
    ∃ l, rc_count Q e o l ∧ Within Q e o d l ∧ BYiFinite Q e o F r l := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨α,rr⟩ := plus r r
  obtain ⟨β,aa⟩ := plus α α
  obtain ⟨c,bb⟩ := plus β β
  have ha := count_add w hr hr rr
  have hb := count_add w ha ha aa
  obtain ⟨t,ht,nt,_,sparse⟩ := bds_sparse w (count_add w hb hb bb) hd
  obtain ⟨l,td⟩ := plus t d
  refine ⟨l,count_add w ht hd td,⟨t,ht,an_swap w td⟩,?_⟩
  intro h hh nh cover m n u s k j x g a z y hm hn nz total nn km kj ku large rs twice read az box
  have cut : BACovers Q e o t h :=
    fun i hi ni it => cover i hi ni (within_trans w it ⟨d,hd,td⟩)
  obtain ⟨δ,two⟩ := plus e e
  obtain ⟨v,X,Y,rest,jv,XX,big⟩ :=
    byi_rest w data hm two ((ri_double w two).mpr twice) hh nh hn nz total nn km kj ku large read az box
  have hj : Whole Q e o j := by
    rcases km with eq|neg
    · exact .inr ⟨m,hm,(ag_rows w eq am_refl am_refl).mp kj⟩
    exact .inl (count_move w hm (grp.cancel neg kj am_refl))
  exact byi_large w data hj hn ht nt hh nh cut sparse hr nr rr aa bb
    (count_mul w hn hn nn) rs rest jv XX big

#print axioms BYiFinite
#print axioms byi_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
