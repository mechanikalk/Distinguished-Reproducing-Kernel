import BYpQuery
import BSqPosition
import BZkRead
import BSgLists
import BYdCell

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

theorem byp_sub (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hi : rc_count Q e o i) (marks : BCuList Q e o A B j F)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (list : BCeList Q e o r j F) (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (hn : rc_count Q e o N) (nn : ¬ SameRow Q N o)
    (orig : BMvRead Q e o A B p i F G N u) (hk : rc_count Q e o k) :
    ∀ x y, BCeIn Q e o r x y →
      (F x y ∨ BYpHit Q e o A B p i F G N u k x y) → BUPoint Q e o A B x y := by
  obtain ⟨a,s,base⟩ := bsq_base w hr ar br hp wide list
  intro x y pair
  rintro (old|⟨t,v,δ,cell,alt,vd,large⟩)
  · exact bcu_points w marks x y old
  have ht : rc_count Q e o t := by
    obtain ⟨_,_,⟨_,le,hq,hd,_,_,pq,pd⟩,_⟩ := cell
    exact rc_succ (count_add w (count_mul w hp.1 hq pq) hd pd) le
  rcases bu_decide w (be_integer w ar) (be_integer w br) hp ht with yes|no
  · exact (bce_hit w hr ar br hp wide pair cell).mp yes
  have also := (byd_skip w hp base cell (fun h => no h.1)).mpr alt
  have uv := (byd_supply w data hp hi base hn nn).2 _ _ orig also
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have dz := (an_group w).cancel vd (zero v).2 uv
  exact (large ⟨o,rc_null am_refl,⟨k,hk,(zero k).1⟩,.inl dz⟩).elim

/-- Keep each recorded pair. A fresh point changes the reading by the
    fixed stride, while a pair missing the equation leaves it unchanged. -/
theorem byp_hit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hi : rc_count Q e o i) (marks : BCuList Q e o A B j F)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (list : BCeList Q e o r j F) (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (hn : rc_count Q e o N) (nn : ¬ SameRow Q N o)
    (orig : BMvRead Q e o A B p i F G N u) (hk : rc_count Q e o k)
    (atp : BKAt Q e o G N p z) (big : ¬ Box Q e o z k) :
    ∀ x y, BCeIn Q e o r x y →
      ((F x y ∨ BYpHit Q e o A B p i F G N u k x y) ↔ BUPoint Q e o A B x y) := by
  obtain ⟨a,s,base⟩ := bsq_base w hr ar br hp wide list
  intro x y pair
  constructor
  · exact byp_sub w data hi marks hr ar br list hp wide hn nn orig hk x y pair
  intro pt
  rcases bsg_cases (x := x) (y := y) w marks with old|fresh
  · exact .inl old
  obtain ⟨b,c,t,last,cell,ba,_⟩ := bsq_delete w hr ar br hp wide list pair pt fresh base
  obtain ⟨v,alt⟩ := (byd_supply w data hp hi last hn nn).1
  exact .inr ⟨t,v,z,cell,alt,byd_loss w data hp hn nn base last ba atp orig alt,big⟩

#print axioms byp_sub
#print axioms byp_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
