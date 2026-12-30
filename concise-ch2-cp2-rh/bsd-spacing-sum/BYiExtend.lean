import BYiRun
import BKBalance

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

/-- Append one actual maximum from the last half, if positive.
    A zero maximum leaves the earlier spacings untouched. -/
theorem byi_extend (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hn : rc_count Q e o n)
    (di : Within Q e o d i) (near : SameRow Q d a ∨ IntrinsicSum Q d e a)
    (ad : IntrinsicSum Q a d i) (ine : Within Q e o i n)
    (hp : rc_count Q e o p) (hb : rc_count Q e o b)
    (run : BYiRun Q e o F n h k p b) (pp : IntrinsicSum Q p p q) (qd : Within Q e o q d)
    (hv : rc_count Q e o v)
    (hit : SameRow Q v o ∨ ∃ s u, rc_count Q e o s ∧ ¬ SameRow Q s o ∧ Smaller Q e o d s ∧
      Within Q e o s i ∧ BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n s u ∧ am_mul Q e o k u v)
    (ci : Within Q e o j i) (vj : am_mul Q e o v j y) :
    ∃ l r g z, rc_count Q e o l ∧ Within Q e o l i ∧ rc_count Q e o r ∧
      BYiRun Q e o F n h k l r ∧ IntrinsicSum Q b g r ∧ IntrinsicSum Q g g z ∧ Within Q e o y z := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  rcases hs_row_cases w v o with vo|nv
  · exact ⟨p,b,o,o,hp,within_trans w ⟨p,hp,pp⟩ (within_trans w qd di),hb,run,
      (zero b).2,(zero o).2,o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr ((am_zero w vj).mpr (.inl vo))⟩
  obtain ⟨s,u,hs,ns,ds,si,rest,ku⟩ := hit.resolve_left nv
  obtain ⟨f,hf,nf,df⟩ := ds
  have ds' : Within Q e o d s := ⟨f,hf,df⟩
  have as' : Within Q e o a s := by
    rcases near with da|da
    · exact ⟨f,hf,(ag_rows w da am_refl am_refl).mp df⟩
    obtain ⟨l,hl,el⟩ := be_pos w hf nf
    exact ⟨l,hl,defect_assoc w da el df⟩
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨ss,dbl⟩ := plus s s
  obtain ⟨g,hg,sv⟩ := cd_mul w hs hv
  obtain ⟨z,gg⟩ := plus g g
  obtain ⟨r,br⟩ := plus b g
  have pick := byi_pick w data hk hn hs ns (within_trans w si ine) rest ku hv nv sv
  have vs := aq_comm w sv (cd_axis w hv)
  obtain ⟨Y,vs₂,_⟩ := am_total w (cd_axis w hv) ss
  have eq := (an_group w).single (ag_distrib w dbl vs vs vs₂) gg
  exact ⟨s,r,g,z,hs,si,count_add w hb hg br,byi_more run pp (within_trans w qd ds') pick br,
    br,gg,be_mono w hv (within_trans w ci (bds_harmonic_add w as' ds' ad dbl))
      vj (am_move w vs₂ am_refl am_refl eq)⟩

#print axioms byi_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
