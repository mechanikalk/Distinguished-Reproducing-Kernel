import BZfPeak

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- A prime required by this first crossing has a nonzero total among
    the first i+2 powers. The maximum is chosen before the list. -/
def BZfColumn (Q : X → X → Prop) (e o A B i n p u y : X) (G : X → X → Prop) : Prop :=
  ∃ v t z, rc_count Q e o v ∧ ¬ CountDvd Q e o p v ∧ am_mul Q e o p v u ∧
    BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n t ∧
    BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p)
      (BFsKeep Q o (BFsInside Q e o u) G)) n z ∧
    IntrinsicSum Q t z y ∧ ¬ SameRow Q z o ∧ BZfPeak Q e o A B i n p u z G

theorem bzf_cross (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (cross : BZdCross Q e o n m c x j d t u y l G)
    (hp : CountPrime Q e o p) (pt : CountDvd Q e o p t) :
    BZfColumn Q e o A B i n p u y G := by
  obtain ⟨a,ha,pa⟩ := pt
  obtain ⟨v,hv,nv⟩ := cd_mul w hn ha
  obtain ⟨_,_,_,_,first,_,loss⟩ := cross
  obtain ⟨_,fresh,pv,b,_,g,z,_,base,_,_,_,pos,lost,bz,jz,le,_⟩ :=
    loss p a v hp ha pa nv
  have nz : ¬ SameRow Q z o := by
    intro zo
    have zero := (am_zero w jz).mpr (.inr zo)
    obtain ⟨r,hr,gr⟩ := le
    exact read_no_back w pos ⟨r,hr,(ag_rows w am_refl am_refl zero).mp gr⟩
  exact ⟨v,b,z,hv,fresh,pv,base,lost,bz,nz,
    bzf_detect w hA hB mask path hp hv pv fresh hn nn first.2.2.2.1 base bz nz⟩

theorem bzf_live (column : BZfColumn Q e o A B i n p u y G) :
    BZfLive Q e o n p i (BFsKeep Q o (BFsInside Q e o u) G) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,l,d,H,z,_,il,run,dl,obs,nz,_⟩ := column
  exact ⟨d,H,z,l,il,run,dl,obs,nz⟩

#print axioms BZfColumn
#print axioms bzf_cross
#print axioms bzf_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
