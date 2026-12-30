import BZfHit
import BZfStride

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

/-- At the same endpoint some depth through i + 1 gives a nonzero
    signed total at spacing p. -/
def BZfLive (Q : X → X → Prop) (e o n p i : X) (U : X → X → Prop) : Prop :=
  ∃ d H y l, IntrinsicSum Q i e l ∧ BZfStride Q e o p U d H ∧
    Within Q e o d l ∧ BKAt Q e o H n p y ∧ ¬ SameRow Q y o

/-- Read the marked and unmarked grids on a nonzero column of the
    row retained by the actual multiplier u. -/
def BZfRead (Q : X → X → Prop) (e o A B p i n u : X) (F G : X → X → Prop) : Prop :=
  ∃ d H y l, IntrinsicSum Q i e l ∧
    BZfStride Q e o p (BFsKeep Q o (BFsInside Q e o u) G) d H ∧
    Within Q e o d l ∧ BKAt Q e o H n p y ∧ ¬ SameRow Q y o ∧
    BZfHit Q e o A B p i F H n

/-- Each comparison supplies its own two grid readings. The only
    requirement for carrying the prime test to n is a live column. -/
theorem bzf_read_iff (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e) (hi : rc_count Q e o i)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hu : rc_count Q e o u)
    (hp : CountPrime Q e o p) :
    BZfRead Q e o A B p i n u F G ↔
      BZfLive Q e o n p i (BFsKeep Q o (BFsInside Q e o u) G) ∧
      BYyHit Q e o A B p i F G := by
  have src := bfs_keep w data (bfs_inside w hu)
  constructor
  · rintro ⟨d,H,y,l,il,path,dl,atp,ny,hit⟩
    refine ⟨⟨d,H,y,l,il,path,dl,atp,ny⟩,?_⟩
    have out := (bzf_layer w src hp path).2
    have live : ∀ z, BKAt Q e o H n p z → ¬ SameRow Q z o :=
      fun z also zo => ny (am_trans
        ((bk_at_data w out hn).2.2 p p y z hp.1 hp.2.1 am_refl atp also) zo)
    have pass := hit
    obtain ⟨_,_,_,_,⟨_,_,_,_,_,_,_,base,_⟩,⟨_,_,_,_,_,_,_,obs,_⟩,_⟩ := hit
    exact (byy_local w data unit hp hi base obs).mpr
      ((bzf_hit w out hn nn hp hi base obs live).mp pass)
  rintro ⟨⟨d,H,y,l,il,path,dl,atp,ny⟩,hit⟩
  have out := (bzf_layer w src hp path).2
  have pass := hit
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,base,_⟩,⟨_,_,_,_,_,_,_,obs,_⟩,_⟩ := hit
  exact ⟨d,H,y,l,il,path,dl,atp,ny,bzf_of_count w out hn nn hp hi base obs
    ((byy_local w data unit hp hi base obs).mp pass)⟩

theorem bzf_read (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hu : rc_count Q e o u)
    (hp : CountPrime Q e o p)
    (live : BZfLive Q e o n p i (BFsKeep Q o (BFsInside Q e o u) G)) :
    BZfRead Q e o A B p i n u F G ↔ BYyHit Q e o A B p i F G := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have test := bzf_read_iff (A:=A) (B:=B) (F:=F) w data unit hi hn nn hu hp
  exact ⟨fun read => (test.mp read).2,fun hit => test.mpr ⟨live,hit⟩⟩

#print axioms BZfLive
#print axioms BZfRead
#print axioms bzf_read_iff
#print axioms bzf_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
