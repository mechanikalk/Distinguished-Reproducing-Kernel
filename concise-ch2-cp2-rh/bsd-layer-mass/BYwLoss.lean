import BYvModel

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Record the specified price once on a divisible source, zero otherwise. -/
def BYwPart (Q : X → X → Prop) (e o d m c x : X) : Prop :=
  (CountDvd Q e o d m ∧ SameRow Q x c) ∨
    (¬ CountDvd Q e o d m ∧ SameRow Q x o)

/-- Use the actual square root, with both prices on the same source.
    The multiplier at p is cleared by the root whenever the root is
    above J and divides L. All positive indices p enter this scan. -/
def BYwFee (Q : X → X → Prop) (e o J k L m p z : X) : Prop :=
  ∃ j d, BWnRoot Q e o p j ∧ am_mul Q e o p p d ∧
    (((Within Q e o j J ∨ ¬ CountDvd Q e o j L) ∧ SameRow Q z o) ∨
      (Smaller Q e o J j ∧ CountDvd Q e o j L ∧
        ∃ t c x y, am_mul Q e o k L t ∧ am_mul Q e o j c t ∧ rc_count Q e o c ∧
          BYwPart Q e o p m c x ∧ BYwPart Q e o d m L y ∧ IntrinsicSum Q x y z))

def BYwDebt (Q : X → X → Prop) (e o J k L u m z : X) : Prop :=
  BOScan Q e o (BYwFee Q e o J k L m) o u z

theorem byw_part_count (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (part : BYwPart Q e o d m c x) : rc_count Q e o x := by
  rcases part with ⟨_,xc⟩|⟨_,xo⟩
  · exact count_move w hc (am_rev xc)
  exact rc_null xo

theorem byw_part_le (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (ab : SameRow Q a b) (cs : SameRow Q c s)
    (more : ∀ d, CountDvd Q e o d m → CountDvd Q e o d n)
    (left : BYwPart Q e o a m c x) (right : BYwPart Q e o b n s y) :
    Within Q e o x y := by
  rcases left with ⟨hit,xc⟩|⟨_,xo⟩
  · have ys := (right.resolve_right (fun no => no.1 (cd_move w (more a hit) ab am_refl))).2
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans xc (am_trans cs (am_rev ys)))⟩
  exact ⟨y,byw_part_count w (count_move w hc cs) right,
    an_swap w ((rc_add_zero w xo).mpr am_refl)⟩

theorem byw_fee_count (w : rw_marked Q e o f M D P)
    (_hJ : rc_count Q e o J) (_hk : rc_count Q e o k) (hL : rc_count Q e o L)
    (_hm : rc_count Q e o m) (_hp : rc_count Q e o p) (_np : ¬ SameRow Q p o)
    (fee : BYwFee Q e o J k L m p z) : rc_count Q e o z := by
  obtain ⟨_,_,_,_,⟨_,zo⟩|⟨_,_,_,_,_,_,_,_,hc,x,y,xy⟩⟩ := fee
  · exact rc_null zo
  exact count_add w (byw_part_count w hc x) (byw_part_count w hL y) xy

/-- Replacing the source by a multiple can only increase the same fee. -/
theorem byw_fee_le (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hL : rc_count Q e o L) (pq : SameRow Q p q)
    (more : ∀ d, CountDvd Q e o d m → CountDvd Q e o d n)
    (left : BYwFee Q e o J k L m p x) (right : BYwFee Q e o J k L n q y) :
    Within Q e o x y := by
  obtain ⟨j,d,root,pp,test⟩ := left
  obtain ⟨r,a,other,qq,trial⟩ := right
  have jr := bwn_root_mono w root other ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr pq⟩
  have rj := bwn_root_mono w other root ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev pq)⟩
  have eq := count_bound_antisymm w jr rj
  rcases test with ⟨_,xo⟩|⟨gt,jl,t,c,u,v,kL,jc,hc,first,second,uv⟩
  · rcases trial with ⟨_,yo⟩|⟨_,_,_,_,_,_,_,_,hc,x₁,y₁,sum⟩
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans xo (am_rev yo))⟩
    exact ⟨y,count_add w (byw_part_count w hc x₁) (byw_part_count w hL y₁) sum,
      an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  obtain ⟨_,_,T',s,U',V',kL',rs,_,one,two,last⟩ := trial.resolve_left (fun bad =>
    bad.1.elim (fun rJ => read_no_back w gt (within_trans w jr rJ))
      (fun miss => miss (cd_move w jl eq am_refl)))
  have nj : ¬ SameRow Q j o := fun jo => read_no_back w gt
    ⟨J,hJ,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩
  have cs := (am_cancel w nj jc (am_move w rs (am_rev eq) am_refl am_refl)).mpr
    (am_congr w kL kL' am_refl am_refl)
  exact bds_harmonic_add w (byw_part_le w hc pq cs more first one)
    (byw_part_le w hL (am_congr w pp qq pq pq) am_refl more second two) uv last

theorem byw_fee_same (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hL : rc_count Q e o L)
    (pq : SameRow Q p q) (mn : SameRow Q m n)
    (left : BYwFee Q e o J k L m p x) (right : BYwFee Q e o J k L n q y) :
    SameRow Q x y :=
  count_bound_antisymm w
    (byw_fee_le w hJ hL pq (fun _ h => cd_move w h am_refl mn) left right)
    (byw_fee_le w hJ hL (am_rev pq) (fun _ h => cd_move w h am_refl (am_rev mn)) right left)

theorem byw_fee_data (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hL : rc_count Q e o L)
    (hm : rc_count Q e o m) : BOData Q e o (BYwFee Q e o J k L m) := by
  refine ⟨?_,fun _ _ hp np fee => .inl (byw_fee_count w hJ hk hL hm hp np fee),
    fun _ _ _ _ _ _ pq => byw_fee_same w hJ hL pq am_refl⟩
  intro p hp _
  obtain ⟨j,root⟩ := bwn_root w hp
  obtain ⟨d,hd,pp⟩ := cd_mul w hp hp
  rcases bds_bound w (.inl root.1) hJ with gt|low
  · rcases cd_decide w root.1 hL with jl|miss
    · obtain ⟨t,_,kL⟩ := cd_mul w hk hL
      obtain ⟨c,hc,jc⟩ := cd_trans w jl ⟨k,hk,aq_comm w kL (cd_axis w hL)⟩
      have part : ∀ a b : X, rc_count Q e o a → ∃ x, BYwPart Q e o a m b x := by
        intro a b ha
        rcases cd_decide w ha hm with hit|no
        · exact ⟨b,.inl ⟨hit,am_refl⟩⟩
        exact ⟨o,.inr ⟨no,am_refl⟩⟩
      obtain ⟨x,px⟩ := part p c hp
      obtain ⟨y,dy⟩ := part d L hd
      obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
      exact ⟨z,j,d,root,pp,.inr ⟨gt,jl,t,c,x,y,kL,jc,hc,px,dy,xy⟩⟩
    exact ⟨o,j,d,root,pp,.inl ⟨.inr miss,am_refl⟩⟩
  exact ⟨o,j,d,root,pp,.inl ⟨.inl low,am_refl⟩⟩

theorem byw_debt_count (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hL : rc_count Q e o L)
    (hm : rc_count Q e o m) (debt : BYwDebt Q e o J k L u m z) :
    rc_count Q e o z :=
  bsz_div_scan w (fun _ _ => byw_fee_count w hJ hk hL hm) debt

#print axioms BYwPart
#print axioms BYwFee
#print axioms BYwDebt
#print axioms byw_part_count
#print axioms byw_part_le
#print axioms byw_fee_count
#print axioms byw_fee_le
#print axioms byw_fee_same
#print axioms byw_fee_data
#print axioms byw_debt_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
