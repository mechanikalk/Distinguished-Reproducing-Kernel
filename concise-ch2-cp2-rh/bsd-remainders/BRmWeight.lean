import BSmReturn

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

/-- For n = dq + r the last partial block has weight r + 1 ≤ d.
    After multiplication by d its first-sum contribution therefore
    costs at most the square of dq, uniformly in d. -/
theorem brm_weight (w : rw_marked Q e o f M D P)
    (_data : BOData Q e o G) (small : BCrSmall Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ n d q r t a y x s,
      rc_count Q e o n → rc_count Q e o d → CountDivision Q e o d n q r →
      IntrinsicSum Q r e t → rc_count Q e o q → ¬ SameRow Q q o → Within Q e o b q →
      BOScan Q e o G o q a → am_mul Q e o t a y → am_mul Q e o d y x →
      am_mul Q e o n n s → ∀ z, am_mul Q e o k x z → Box Q e o z s := by
  obtain ⟨b,hb,late⟩ := small k hk nk
  refine ⟨b,hb,?_⟩
  rintro n d q r t a y x s hn hd ⟨_,hr,⟨u,hu,nu,ru⟩,p,dq,pr⟩ re hq nq bq read ta dy nn z kx
  obtain ⟨j,hj,ju⟩ := (rc_cases hu).resolve_left nu
  have td : Within Q e o t d := ⟨j,hj,defect_assoc w re (an_swap w ju) ru⟩
  obtain ⟨v,hv,dt⟩ := cd_mul w hd (rc_succ hr re)
  obtain ⟨D',_,dd⟩ := cd_mul w hd hd
  obtain ⟨Q',_,qq⟩ := cd_mul w hq hq
  have hp := count_mul w hd hq dq
  obtain ⟨P',_,pp⟩ := cd_mul w hp hp
  obtain ⟨l,ka,_⟩ := am_total w (cd_axis w hk) a
  have weight := be_extent w (be_mono w hd td dt dd) (be_self w hv)
  have first := late q a l Q' hq nq bq read ka qq
  exact be_extent w (be_both w hp hn ⟨r,hr,pr⟩ pp nn)
    (bq_box_mul w weight first (packet_commute w ka (am_compose w dt ta dy) kx)
      (aq_quad w dq dq dd qq pp))

#print axioms brm_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
