import BGdReturn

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

/-- Reverse the sign at the same input. -/
def BNpFlip (Q : X → X → Prop) (o : X) (F : X → X → Prop) (d y : X) : Prop :=
  ∃ x, F d x ∧ IntrinsicSum Q x y o

theorem bnp_flip (w : rw_marked Q e o f M D P) (data : BOData Q e o F) :
    BOData Q e o (BNpFlip Q o F) := by
  refine ⟨?_,?_,?_⟩
  · intro d hd nd
    obtain ⟨x,dx⟩ := data.1 d hd nd
    obtain ⟨y,xy⟩ := (an_group w).reversible.onto x o
    exact ⟨y,x,dx,xy⟩
  · rintro d y hd nd ⟨x,dx,xy⟩
    exact whole_neg w (data.2.1 d x hd nd dx) xy
  rintro d m u v hd nd dm ⟨x,dx,xu⟩ ⟨y,my,yv⟩
  exact an_unique w ((ag_rows w (data.2.2 d m x y hd nd dm dx my) am_refl am_refl).mp xu) yv

/-- Keep the positive part of the existing cleared slice. Pad by
    zero off the divisors of the clearing to allow the full divisor scan. -/
def BNpPart (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (l d u : X) : Prop :=
  (¬ CountDvd Q e o d l ∧ SameRow Q u o) ∨
  ∃ q x, rc_count Q e o q ∧ am_mul Q e o d q l ∧ F d x ∧
    ((rc_count Q e o x ∧ am_mul Q e o q x u) ∨ (Smaller Q e o x o ∧ SameRow Q u o))

theorem bnp_count (w : rw_marked Q e o f M D P)
    (read : BNpPart Q e o F l d u) : rc_count Q e o u := by
  rcases read with ⟨_,uo⟩|⟨_,_,hq,_,_,⟨hx,qx⟩|⟨_,uo⟩⟩
  · exact rc_null uo
  · exact count_mul w hq hx qx
  exact rc_null uo

theorem bnp_part (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hl : rc_count Q e o l) : BOData Q e o (BNpPart Q e o F l) := by
  have ho : rc_count Q e o o := rc_null am_refl
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine ⟨?_,fun _ _ _ _ read => .inl (bnp_count w read),?_⟩
  · intro d hd nd
    rcases cd_decide w hd hl with ⟨q,hq,dq⟩|miss
    · obtain ⟨x,dx⟩ := data.1 d hd nd
      rcases bsp_compare w ho (data.2.1 _ _ hd nd dx) with ⟨a,ha,oa⟩|neg
      · obtain ⟨u,_,qx⟩ := cd_mul w hq (count_add w ho ha oa)
        exact ⟨u,.inr ⟨q,x,hq,dq,dx,.inl ⟨count_add w ho ha oa,qx⟩⟩⟩
      exact ⟨o,.inr ⟨q,x,hq,dq,dx,.inr ⟨neg,am_refl⟩⟩⟩
    exact ⟨o,.inl ⟨miss,am_refl⟩⟩
  intro d m u v hd nd dm left right
  rcases left with ⟨miss,uo⟩|⟨q,x,hq,dq,dx,cut⟩
  · rcases right with ⟨_,vo⟩|⟨r,_,hr,mr,_⟩
    · exact am_trans uo (am_rev vo)
    exact (miss ⟨r,hr,am_move w mr (am_rev dm) am_refl am_refl⟩).elim
  obtain ⟨r,y,_,mr,my,cut'⟩ := right.resolve_left
    (fun miss => miss.1 ⟨q,hq,am_move w dq dm am_refl am_refl⟩)
  have xy := data.2.2 _ _ _ _ hd nd dm dx my
  have qr := (am_cancel w nd dq (am_move w mr (am_rev dm) am_refl am_refl)).mpr am_refl
  rcases cut with ⟨hx,qx⟩|⟨nx,uo⟩ <;> rcases cut' with ⟨hy,ry⟩|⟨ny,vo⟩
  · exact am_congr w qx ry qr xy
  · exact (read_no_back w ny ⟨y,count_move w hx xy,(zero y).1⟩).elim
  · exact (read_no_back w nx ⟨x,count_move w hy (am_rev xy),(zero x).1⟩).elim
  exact am_trans uo (am_rev vo)

#print axioms BNpFlip
#print axioms bnp_flip
#print axioms BNpPart
#print axioms bnp_count
#print axioms bnp_part
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
