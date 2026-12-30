import BYwPaid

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

/-- At most a quarter of Er was charged. Doubling the paid inequality
    and cancelling Er² leaves r² ≤ 2a. -/
theorem byw_half (w : rw_marked Q e o f M D P)
    (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o)
    (hr : rc_count Q e o r) (ha : rc_count Q e o a)
    (two : IntrinsicSum Q e e b) (four : am_mul Q e o b b c)
    (Er : am_mul Q e o E r x) (br : am_mul Q e o b r y)
    (rr : am_mul Q e o r r v) (cz : am_mul Q e o c z t) (tx : Within Q e o t x)
    (paid : BYwPaid Q e o E x y r a z)
    (aa : IntrinsicSum Q a a u) : Within Q e o v u := by
  obtain ⟨i,j,k,l,xr,Ea,yz,jk,il⟩ := paid
  have hb := rc_succ (count_one w) two
  have hi := count_mul w (count_mul w hE hr Er) hr xr
  obtain ⟨p,_,bi⟩ := cd_mul w hb hi
  obtain ⟨q,bj,_⟩ := am_total w (cd_axis w hb) j
  obtain ⟨d,bk,_⟩ := am_total w (cd_axis w hb) k
  obtain ⟨g,bl,_⟩ := am_total w (cd_axis w hb) l
  have ri := aq_comm w xr (cd_axis w hr)
  obtain ⟨f₁,_,by'⟩ := cd_mul w hb (count_mul w hb hr br)
  have cr := am_compose w four br by'
  have rd := bhc_assoc w (aq_comm w cr (cd_axis w hr)) cz (am_compose w by' yz bk)
  obtain ⟨m,qi⟩ := (an_group w).reversible.toProbeSum.total q i
  have pm := within_trans w (be_mono w hb il bi bl)
    (bds_harmonic_add w (bo_inside w) (be_mono w hr tx rd ri) (ag_distrib w jk bj bk bl) qi)
  exact be_order w hE nE (count_mul w hr hr rr) (count_add w ha ha aa)
    (bhc_assoc w Er rr xr) (packet_commute w ((ri_double w two).mpr aa) Ea bj)
    (bmo_loss_cancel w ((ri_double w two).mp bi) qi pm)

#print axioms byw_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
