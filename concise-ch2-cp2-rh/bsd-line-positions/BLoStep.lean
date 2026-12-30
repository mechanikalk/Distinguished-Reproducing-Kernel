import BLoScale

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
variable {E₀ : X → Prop}

variable {σ : X}

/-- The line and its bounds are fixed before asking for a prime,
    a layer, or a signed endpoint. -/
theorem blo_step (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (pt : BULive Q e o A B x)
    (free : BUFree Q e o A B C x) :
    ∃ y z r s a b, (C y ∨ SameRow Q x y) ∧ ¬ SameRow Q x z ∧
    rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
    rc_count Q e o s ∧ BLoRoom Q e o r s ∧ BCeIn Q e o r a b ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b x ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b y ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b z ∧
    ∃ u t, IntrinsicSum Q x y u ∧ IntrinsicSum Q u z t ∧ am_mul Q e o a a t := by
  obtain ⟨y,z,cy,ne,a,b,u,v,ha,hb,ax,ay,az,xy,uz,aa⟩ := blo_free w closed pt free
  obtain ⟨r,hr,ar,br,_⟩ := bce_cover w hA hB (bcu_empty (s:=o) am_refl)
  obtain ⟨d,hd,ab⟩ := bce_clear w ha hb
  obtain ⟨i,hi,lx⟩ := bzk_on w ax
  obtain ⟨j,hj,ly⟩ := bzk_on w ay
  obtain ⟨k,hk,lz⟩ := bzk_on w az
  obtain ⟨c,hc,dc,ic⟩ := bzk_gather w hd hi
  obtain ⟨l,hl,jl,kl⟩ := bzk_gather w hj hk
  obtain ⟨n,hn,cn,ln⟩ := bzk_gather w hc hl
  obtain ⟨t,ht,rt,nt⟩ := bzk_gather w hr hn
  obtain ⟨s,hs,room⟩ := blo_room w ht
  have ct := within_trans w cn nt
  have lt := within_trans w ln nt
  exact ⟨y,z,t,s,a,b,cy,ne,ht,be_extent w rt ar,be_extent w rt br,hs,room,
    bce_extend w (within_trans w dc ct) ab,lx t (within_trans w ic ct),
    ly t (within_trans w jl lt),lz t (within_trans w kl lt),u,v,xy,uz,aa⟩

/-- First the actual deletions, then the exact effect of imposing the
    signed tests at any layer and endpoint on these same positions. -/
def BLoAt (Q : X → X → Prop) (e o A B h r p a b x y z : X) : Prop :=
  BCeWide Q e o r p ∧ (∃ c σ, BARead Q e o A B p (fun _ _ => False) c σ) ∧
  BLoBalance Q e o A B r p a b x y z ∧
  ∀ i G j m g q v n N u, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    IntrinsicSum Q i e j → BGbEight Q e m → rc_count Q e o g → IntrinsicSum Q g e p →
    rpow_at Q e o g i q → rpow_at Q e o p j v → rc_count Q e o n → ¬ SameRow Q n o →
    BUCount Q e o A B p N → am_mul Q e o N q u →
    (BLoLine Q e o A B r m q v p n G a b x y z ↔
    BSqCheck Q e o m v u n
      (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G)))

theorem blo_at (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (mask : BUMask Q e o A B h)
    (hs : rc_count Q e o s) (room : BLoRoom Q e o r s) (ws : BCeWide Q e o s p)
    (ab : BCeIn Q e o r a b) (triple : BZkOn Q e o r (BUPoint Q e o A B) a b x ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b y ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b z ∧
    ∃ u t, IntrinsicSum Q x y u ∧ IntrinsicSum Q u z t ∧ am_mul Q e o a a t) :
    BLoAt Q e o A B h r p a b x y z := by
  have nil : BCeList Q e o r o (fun _ _ => False) := fun _ start _ => start o am_refl
  refine ⟨wide,bsq_base w hr ar br hp wide nil,blo_balance w hr ar br hp wide triple,?_⟩
  intro i G j m g q v n N u path ij eight hf fe fy pv hn nn grid Nq
  exact blo_scale w hr ar br mask path ij eight hp wide hf fe fy pv hn nn hs room ws ab triple grid Nq

#print axioms blo_step
#print axioms BLoAt
#print axioms blo_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
