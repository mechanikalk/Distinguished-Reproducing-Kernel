import BSmPacket
import BYlCut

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

/-- One copy of the contribution at every prime beyond the cutoff.
    The cofactor row is the original row at this depth. -/
def BYlPart (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n r u : X) : Prop :=
  BOScan Q e o (BLAt Q e o G
    (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n) o n u

def BYlValue (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n r v : X) : Prop :=
  ∀ u x, BYlPart Q e o G n r u → BOTotal Q e o G n x → IntrinsicSum Q v u x

theorem byl_packet (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (hn : rc_count Q e o n) (nz : Within Q e o n z) :
    ∃ u v, BYlPart Q e o G n r u ∧
      BOScan Q e o (BSmSize Q e o (BLAt Q e o G
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n v ∧ Box Q e o u v := by
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  have coeff := bfs_keep w (ba_ones w) (bqr_test w ht nt)
  have terms := bl_at_data w data coeff hn
  obtain ⟨u,read⟩ := bo_exists w terms (rc_null am_refl) hn
  obtain ⟨v,mag,box⟩ := bsm_size w terms read
  refine ⟨u,v,(bqr_weight w hr rr cover only nz).mp read,?_,box⟩
  refine bqr_scan w ?_ mag
  rintro i y hi ni sn ⟨hy,x,⟨a,b,ia,ib,ab⟩,sign⟩
  have eq := bqr_outside w hr rr cover only hi ni (within_trans w sn nz)
  exact ⟨hy,x,⟨a,b,bqr_keep eq ia,ib,ab⟩,sign⟩


theorem byl_same (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (one : BYlPart Q e o G n r a) (two : BYlPart Q e o G n r b) : SameRow Q a b := by
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  exact bk_same w (bl_at_data w data (bfs_keep w (ba_ones w) (bqr_test w ht nt)) hn)
    ((bqr_weight w hr rr cover only nz).mpr one) ((bqr_weight w hr rr cover only nz).mpr two)

#print axioms BYlPart
#print axioms BYlValue
#print axioms byl_packet
#print axioms byl_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
