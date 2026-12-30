import BYiPair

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

/-- A nonunit sum above half the square forces one sequence with
    weighted sum greater than K times the square. -/
theorem byi_large (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hn : rc_count Q e o n)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (cut : BACovers Q e o t h)
    (sparse : ∀ i v y, rc_count Q e o i → Within Q e o t i →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o i v →
      am_mul Q e o c v y → Within Q e o y i)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (rr : IntrinsicSum Q r r a) (aa : IntrinsicSum Q a a b) (bb : IntrinsicSum Q b b c)
    (hs : rc_count Q e o s) (rs : am_mul Q e o r s g)
    (rest : BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o n u)
    (ku : am_mul Q e o k u x) (xx : IntrinsicSum Q x x z) (big : Smaller Q e o s z) :
    ∃ p A, BYiRun Q e o F n h k p A ∧ Smaller Q e o g A := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ha := count_add w hr hr rr
  have hb := count_add w ha ha aa
  have na := (ro_rise w (roc_nonnegative w hr) ⟨roc_nonnegative w hr,nr⟩ rr).2
  have nb := (ro_rise w (roc_nonnegative w ha) ⟨roc_nonnegative w ha,na⟩ aa).2
  have hc := count_add w hb hb bb
  obtain ⟨y,cx,_⟩ := am_total w (cd_axis w hc) x
  obtain ⟨p,q,A,B,_,_,_,_,_,_,_,_,hA,hB,left,right,AB,mm,le⟩ :=
    byi_pair w data hk hn hc ht nt hh nh cut sparse hn (bo_inside w) rest ku cx
  have hg := count_mul w hr hs rs
  rcases bds_bound w (.inl hA) hg with high|smallA
  · exact ⟨p,A,left,high⟩
  rcases bds_bound w (.inl hB) hg with high|smallB
  · exact ⟨q,B,right,high⟩
  obtain ⟨j,_,as'⟩ := cd_mul w ha hs
  obtain ⟨l,_,bs⟩ := cd_mul w hb hs
  have mj := bds_harmonic_add w smallA smallB AB (ad_right w grp rr rs rs as')
  have yl := within_trans w le (bds_harmonic_add w mj mj mm (ad_right w grp aa as' as' bs))
  obtain ⟨v,bx,_⟩ := am_total w (cd_axis w hb) x
  obtain ⟨Y,bz,_⟩ := am_total w (cd_axis w hb) z
  have eq := grp.single (ag_distrib w xx bx bx bz) (ad_right w grp bb bx bx cx)
  obtain ⟨d,hd,_,sd⟩ := id big
  exact (read_no_back w big (be_order w hb nb (count_add w hs hd sd) hs
    (am_move w bz am_refl am_refl eq) bs yl)).elim

#print axioms byi_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
