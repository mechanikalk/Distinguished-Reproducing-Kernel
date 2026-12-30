import BSqPoints
import BSqEarlier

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

/-- For a fixed prime and length, the trial, its box, the chosen
    span and the remaining position sum can all change at each square. -/
def BSqTrials (Q : X → X → Prop) (e o A B i j m k p : X) (G : X → X → Prop) : Prop :=
  ∃ g q v b, rc_count Q e o g ∧ IntrinsicSum Q g e p ∧
      rpow_at Q e o g i q ∧ rpow_at Q e o p j v ∧ rc_count Q e o b ∧
      ∀ x n, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o b x →
        am_mul Q e o x x n → ∃ r C F s, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
          BCeWide Q e o r p ∧ BCeTrial Q e o A B k C F ∧ (∀ x y, F x y → BCeIn Q e o r x y) ∧
          BSqAt Q e o A B m q v k p n s F G

/-- Fading need only be known at a later depth. A successful sequence
    of trials on the earlier row at a single prime supplies a chain. -/
theorem bsq_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) (hk : rc_count Q e o k)
    (jl : Within Q e o j l) (fade : BOFades Q e o (BUCoeff Q e o A B h) l)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (tail : BSqTrials Q e o A B i j m k p G) :
    BUIndependent Q e o A B k := by
  obtain ⟨g,q,v,b,hf,fe,fy,pv,hb,all⟩ := tail
  obtain ⟨N,grid,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨u,_,Nq⟩ := cd_mul w hN (bmo_count w hf fy)
  obtain ⟨x,n,hx,nx,bx,xx,pass⟩ :=
    bsq_earlier w hA hB mask nh path ij jl fade eight hp ph hf fe fy pv grid Nq b hb
  obtain ⟨r,C,F,s,hr,ar,br,wide,trial,inside,obs⟩ := all x n hx nx bx xx
  have hn := count_mul w hx hx xx
  have nn := aq_live w xx nx nx
  have pts := ((bsq_points w hr ar br mask path ij eight hp wide hf fe fy pv grid Nq hn nn pass hk (bce_list trial inside)).mp obs).1
  exact ⟨C,(bv_forget w (bce_restore trial pts)).1⟩

#print axioms BSqTrials
#print axioms bsq_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
