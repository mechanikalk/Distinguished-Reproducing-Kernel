import BYjCell
import BYdChange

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

/-- Keep the two original scans and the two prefix totals. The mark,
    square, position loss t and prefix loss d are shared throughout. -/
def BYoScan (Q : X → X → Prop) (e o A B p : X) (F : X → X → Prop) (x y t d : X) : Prop :=
  ∃ m z a s b u r l, am_mul Q e o p p m ∧ IntrinsicSum Q m e z ∧
    CountRead Q e o (BVLeft Q e o A B p F) m a s ∧
    CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x y)) m b u ∧
    BVCell Q e o p x y t ∧ IntrinsicSum Q b e a ∧ IntrinsicSum Q u t s ∧
    BOTotal Q e o (BFsKeep Q o (BVLeft Q e o A B p F) (BAOnes Q e)) m r ∧
    BOTotal Q e o (BFsKeep Q o (BVLeft Q e o A B p (BVInsert Q F x y)) (BAOnes Q e)) m l ∧
    IntrinsicSum Q l d r ∧ IntrinsicSum Q t d z ∧
    rc_count Q e o t ∧ ¬ SameRow Q t o ∧ Within Q e o t m ∧
    rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d m

theorem byo_scan (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (step : BPyStep Q e o A B p F G x y) : ∃ t d, BYoScan Q e o A B p F x y t d := by
  obtain ⟨m,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨z,mz⟩ := (an_group w).reversible.toProbeSum.total m e
  obtain ⟨a,s,b,u,t,_,_,d,r,l,first,last,cell,ba,us,_,_,_,_,_,rest⟩ := byj_cell w hp pp mz step
  exact ⟨t,d,m,z,a,s,b,u,r,l,pp,mz,first,last,cell,ba,us,rest⟩

/-- No additional precision parameter. Require the two actual losses
    to pass at once on the same signed change. -/
def BYoTest (Q : X → X → Prop) (e o A B p i : X) (F G : X → X → Prop)
    (x y t d : X) : Prop :=
  ∃ b, rc_count Q e o b ∧ ∀ N u v δ, rc_count Q e o N → ¬ SameRow Q N o →
    Within Q e o b N → BMvRead Q e o A B p i F G N u →
      BMvRead Q e o A B p i (BVInsert Q F x y) G N v → IntrinsicSum Q v δ u →
        BEBox Q e o t e N δ ∧ BEBox Q e o d e N δ

theorem byo_forward (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (scan : BYoScan Q e o A B p F x y t d) (thin : BOThin Q e o G) :
    BYoTest Q e o A B p i F G x y t d := by
  obtain ⟨m,_,a,s,b,u,_,_,pp,_,first,last,_,ba,_,_,_,_,_,ht,nt,_,hd,nd,_⟩ := scan
  have late := (be_after w).mp (be_forward_stride w data hp.1 hp.2.1 thin)
  obtain ⟨l,hl,tl⟩ := late t ht nt
  obtain ⟨r,hr,dr⟩ := late d hd nd
  obtain ⟨c,hc,both⟩ := bb_middle_after w hl hr
  refine ⟨c,hc,?_⟩
  intro N v z δ hN nN cn left right diff
  obtain ⟨ln,rn,_⟩ := both N cn
  obtain ⟨g,atp⟩ := (bk_at_data w data hN).1 p hp.1 hp.2.1
  have loss := byd_loss w data hp hN nN ⟨m,pp,first⟩ ⟨m,pp,last⟩ ba atp left right
  have read := bsm_end w atp ((an_group w).cancel loss diff am_refl)
  exact ⟨tl N δ hN nN ln read,dr N δ hN nN rn read⟩

#print axioms BYoScan
#print axioms byo_scan
#print axioms BYoTest
#print axioms byo_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
