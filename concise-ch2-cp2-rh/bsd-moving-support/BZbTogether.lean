import BZbCore
import BZbCells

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

/-- Fix the two lists before the base support. The grid at every
    fresh prime determines exactly the factor of every short loss. -/
def BZbMarks (Q : X → X → Prop) (e o A B h r : X) (F G : X → X → Prop) : Prop :=
  ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r →
    ¬ CountDvd Q e o p h ∧
    ∃ c d a, BARead Q e o A B p F c d ∧ G p a ∧ IntrinsicSum Q c a p ∧
      ∀ u n b z, rc_count Q e o u → CountDvd Q e o p u → rc_count Q e o n →
        am_mul Q e o p p b → Smaller Q e o n b →
        BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p)
          (BFsKeep Q o (BFsInside Q e o u) G)) n z →
        ∃ y, BKAt Q e o (BFsKeep Q o (BFsInside Q e o u) G) n p y ∧ am_mul Q e o a y z

/-- One and the same exceptional support covers all marked comparisons
    and is the base of every least-failure search for those lists. -/
theorem bzb_together (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (hi : rc_count Q e o i) (hj : rc_count Q e o j) (sum : IntrinsicSum Q i j k) :
    (BUIndependent Q e o A B k ↔
      ∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧
        ∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J →
          ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
            BZbMarks Q e o A B h r (fun x y => I x y ∨ J x y) G ∧ BZbLate Q e o r G) := by
  have rank := byy_rank w hA hB mask nh path hi hj sum
  have hk := (bo_layer w (bu_reading w hA hB mask).1 path).1
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨_,stride,all⟩ := bzb_core w A B h hA hB mask nh k G path
  constructor
  · intro ind
    obtain ⟨C,D,F,R,left,right,checks⟩ := rank.mp ind
    refine ⟨C,D,F,R,left,right,?_⟩
    intro T U I J a b
    have first := bsg_marks w a.1
    have second := bsg_marks w b.1
    have apart := (byy_match w hA hB mask nh path first second sum).mp (checks T U I J a b)
    obtain ⟨q,J',_,_,test,r,hr,nr,valid⟩ := byy_spectrum w hA hB mask nh first second sum
    have qo := test.mpr apart
    refine ⟨r,hr,nr,?_,(all r hr nr).2⟩
    intro p hp skip
    obtain ⟨keep,view⟩ := valid p hp skip
    obtain ⟨g,_,ph⟩ := cd_mul w hp.1 hh
    obtain ⟨H,back⟩ := bo_supply (F:=BUCoeff Q e o A B g) hk
    obtain ⟨_,_,_,_,_,_,hit⟩ := view G g H path ph back
    have pass := hit.mpr qo
    obtain ⟨c,d,x,read,px,cx⟩ := (bzb_cells w hA hB mask path hp keep).mp pass
    refine ⟨keep,c,d,x,read,px,cx,?_⟩
    intro u n l z hu pu hn pp high lost
    exact stride p u n l x z hp hu pu hn pp high px lost
  rintro ⟨C,D,F,R,left,right,all'⟩
  refine rank.mpr ⟨C,D,F,R,left,right,?_⟩
  intro T U I J a b
  obtain ⟨r,hr,nr,marks,_⟩ := all' T U I J a b
  obtain ⟨p,_,hp,_,skip⟩ := bv_witness w (bv_keep hr nr)
  obtain ⟨keep,c,d,x,obs,px,cx,_⟩ := marks p hp skip
  exact ⟨p,hp,keep,(bzb_cells w hA hB mask path hp keep).mpr ⟨c,d,x,obs,px,cx⟩⟩

#print axioms BZbMarks
#print axioms bzb_together
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
