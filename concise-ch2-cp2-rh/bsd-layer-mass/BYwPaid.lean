import BYwExtend
import BYwTranspose1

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

/-- For j sources with total charge z, the actual scan a and the
    charged part together pay for the target x per source. -/
def BYwPaid (Q : X → X → Prop) (e o E x y j a z : X) : Prop :=
  ∃ b c d g, am_mul Q e o x j b ∧ am_mul Q e o E a c ∧ am_mul Q e o y z d ∧
    IntrinsicSum Q c d g ∧ Within Q e o b g

theorem byw_combine (w : rw_marked Q e o f M D P)
    (hE : rc_count Q e o E) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (add : IntrinsicSum Q i j k) (sum : IntrinsicSum Q a b c) (fee : IntrinsicSum Q s t u)
    (left : BYwPaid Q e o E x y i a s) (right : BYwPaid Q e o E x y j b t) :
    BYwPaid Q e o E x y k c u := by
  obtain ⟨α,β,γ,δ,xi,Ea,ys,bd,le⟩ := left
  obtain ⟨η,θ,ι,κ,xj,Eb,yt,tk,le'⟩ := right
  obtain ⟨p,xk,_⟩ := am_total w (cd_axis w hx) k
  obtain ⟨q,Ec,_⟩ := am_total w (cd_axis w hE) c
  obtain ⟨r,yu,_⟩ := am_total w (cd_axis w hy) u
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,qr⟩ := plus q r
  obtain ⟨l,qg⟩ := plus q γ
  have dl := bp_swap w (ag_distrib w sum Ea Eb Ec) qg bd
  have lv := defect_assoc w qg (ag_distrib w fee ys yt yu) qr
  exact ⟨p,q,r,v,xk,Ec,yu,qr,bds_harmonic_add w le le' (ag_distrib w add xi xj xk)
    (az_rotate w dl tk lv)⟩

theorem byw_empty (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (G : X → X → Prop) (C : X → Prop) :
    ∃ H a, BYqPart Q e o G C H ∧ BOScan Q e o H o n a := by
  have zero : BOData Q e o (fun _ b => SameRow Q b o) :=
    ⟨fun _ _ _ => ⟨o,am_refl⟩,fun _ _ _ _ bo => .inl (rc_null bo),
      fun _ _ _ _ _ _ _ bo co => am_trans bo (am_rev co)⟩
  obtain ⟨a,scan⟩ := bo_exists w zero (rc_null am_refl) hn
  exact ⟨_,a,⟨zero,fun _ _ _ _ ao => .inl ao⟩,scan⟩

theorem byw_single (w : rw_marked Q e o f M D P)
    (hE : rc_count Q e o E) (hr : rc_count Q e o r) (hn : rc_count Q e o n)
    (two : IntrinsicSum Q e e b) (Er : am_mul Q e o E r x) (br : am_mul Q e o b r y)
    (hz : rc_count Q e o z)
    (block : ∀ v, IntrinsicSum Q z z v → Within Q e o v E →
      ∃ H a, BYqPart Q e o G C H ∧ BOScan Q e o H o n a ∧ Within Q e o r a) :
    ∃ H a, BYqPart Q e o G C H ∧ BOScan Q e o H o n a ∧ BYwPaid Q e o E x y e a z := by
  have hb := rc_succ (count_one w) two
  have hy := count_mul w hb hr br
  have xe := am_one_right w (cd_axis w (count_mul w hE hr Er))
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,hv,bz⟩ := cd_mul w hb hz
  obtain ⟨d,hd,yz⟩ := cd_mul w hy hz
  rcases bds_bound w (.inl hv) hE with large|small
  · obtain ⟨H,a,part,scan⟩ := byw_empty w hn G C
    obtain ⟨c,hc,Ea⟩ := cd_mul w hE (byq_count w part scan)
    obtain ⟨g,cd⟩ := plus c d
    obtain ⟨i,hi,_,Ei⟩ := large
    have rd := bhc_assoc w (aq_comm w br (cd_axis w hr)) bz yz
    exact ⟨H,a,part,scan,x,c,d,g,xe,Ea,yz,cd,within_trans w
      (be_mono w hr ⟨i,hi,Ei⟩ (aq_comm w Er (cd_axis w hr)) rd) ⟨c,hc,an_swap w cd⟩⟩
  obtain ⟨H,a,part,scan,ra⟩ := block v ((ri_double w two).mp bz) small
  obtain ⟨c,_,Ea⟩ := cd_mul w hE (byq_count w part scan)
  obtain ⟨g,cd⟩ := plus c d
  exact ⟨H,a,part,scan,x,c,d,g,xe,Ea,yz,cd,within_trans w
    (be_mono w hE ra Er Ea) ⟨d,hd,cd⟩⟩

#print axioms BYwPaid
#print axioms byw_combine
#print axioms byw_empty
#print axioms byw_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
