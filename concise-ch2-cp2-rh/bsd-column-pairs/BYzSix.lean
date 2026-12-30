import BYzSixBlock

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

/-- Each scaled constant Bx⁶ appears at most six times. Compare
    all hits with the first cube value and its additive inverse. -/
theorem byz_six (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hB : Whole Q e o B) (non : ¬ BVNull Q e o p B)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (six : IntrinsicSum Q v v s) (_hc : rc_count Q e o c) (_cp : Smaller Q e o c p)
    (col : BCvRow Q e o p C (fun x => BYzPower Q e o B p x c))
    (read : CountRead Q e o C p a b) : Within Q e o a s := by
  rcases bt_pick w read with ao|⟨i,hi,ni,ip,ci⟩
  · have hv := rc_succ (rc_succ (count_one w) two) three
    exact ⟨s,count_add w hv hv six,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩
  obtain ⟨x,hx,xi⟩ := (rc_cases hi).resolve_left ni
  have xp := bh_up w ⟨e,count_one w,am_one_live w,xi⟩ ip
  obtain ⟨r,_,_,cube,rr,ba,dc⟩ := (col i x hx xp xi).mp ci
  have hr := bp_whole_cube w (.inl hx) cube
  obtain ⟨t,rt⟩ := (an_group w).reversible.onto r o
  have ht := whole_neg w hr rt
  obtain ⟨j,_,k,_,left,right,jk⟩ := bqp_partition (U:=BYzSixBlock Q e o p r)
    w (fun _ seen => byz_six_decide w hp hr seen.1) read
  have first := byz_six_block w hp two three hr left (fun _ seen => seen.2.2.2.2)
  refine (bqp_join w jk six first (byz_six_block w hp two three ht right ?_)).1
  rintro l ⟨hl,nl,lp,cl,miss⟩
  obtain ⟨y,hy,yl⟩ := (rc_cases hl).resolve_left nl
  have yp := bh_up w ⟨e,count_one w,am_one_live w,yl⟩ lp
  obtain ⟨q,_,_,cube',qq,bb,fc⟩ := (col l y hy yp yl).mp cl
  have hq := bp_whole_cube w (.inl hy) cube'
  have qt := (byz_six_sign w hp hB non hr hq rr qq ba bb dc fc rt).resolve_left
    (fun qr => miss ⟨y,q,hy,yl,cube',qr⟩)
  exact ⟨y,q,hy,yl,cube',qt⟩

#print axioms byz_six

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
