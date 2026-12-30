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

/-- Read only the change from the common unmarked output u.
    The grid query needs no separate rational point or span premise. -/
def BYdHit (Q : X → X → Prop) (e o A B p i : X) (G : X → X → Prop)
    (n u k x y : X) : Prop :=
  ∃ v z, BMvRead Q e o A B p i (BVInsert Q (fun _ _ => False) x y) G n v ∧
    IntrinsicSum Q v z u ∧ ¬ Box Q e o z k

theorem byd_hit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (data : BOData Q e o G) (hi : rc_count Q e o i) (hp : CountPrime Q e o p)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (wide : BCeWide Q e o r p) (pair : BCeIn Q e o r x y)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hk : rc_count Q e o k)
    (atp : BKAt Q e o G n p z) (big : ¬ Box Q e o z k)
    (orig : BMvRead Q e o A B p i (fun _ _ => False) G n u) :
    BYdHit Q e o A B p i G n u k x y ↔ BUPoint Q e o A B x y := by
  obtain ⟨_,grid,_,_⟩ := bu_count w hA hB hp
  obtain ⟨m,c,s,pp,scan,_⟩ := bv_first grid
  have read : BARead Q e o A B p (fun _ _ => False) c s := ⟨m,pp,scan⟩
  obtain ⟨t,ht,nt,tm,cell⟩ := bce_seen w hp wide pp pair
  have eq := bce_hit w hr ar br hp wide pair cell
  rcases bu_decide w hA hB hp ht with yes|no
  · have seen : BQSeen Q e o (BVLeft Q e o A B p (fun _ _ => False)) m t :=
      ⟨ht,nt,tm,yes,fun h => by obtain ⟨_,_,bad,_⟩ := h; exact bad⟩
    obtain ⟨⟨v,alt⟩,diff⟩ := byd_take w data hi hp hn nn atp pp scan cell seen orig
    exact ⟨fun _ => eq.mp yes,fun _ => ⟨v,z,alt,diff v alt,big⟩⟩
  refine ⟨?_,fun pt => (no (eq.mpr pt)).elim⟩
  rintro ⟨v,d,alt,vd,large⟩
  have also := (byd_skip w hp read cell (fun h => no h.1)).mpr alt
  have uv := (byd_supply w data hp hi read hn nn).2 _ _ orig also
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have dz := (an_group w).cancel vd (zero v).2 uv
  exact (large ⟨o,rc_null am_refl,⟨k,hk,(zero k).1⟩,.inl dz⟩).elim

#print axioms BYdHit
#print axioms byd_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
