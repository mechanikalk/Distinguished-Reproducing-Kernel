import EnergyFlow
import ReleaseThreshold


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth


open Thermal
open PencilMoves (cancel_factor)
variable {κ ℓ ℓ' τ u' b' : X}

/-- Length uniqueness already holds at the compact return level for fixed
    nonzero product and fixed density. -/
theorem fixed_density (r : ReturnsAt K e f o) (nk : ¬ Origin (Links K) κ)
    (c : Cell (Links K) e f τ κ ℓ u) (d : Cell (Links K) e f τ κ ℓ' u') :
    ℓ=ℓ' ∧ u=u' := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨_,_,_,_,_,act⟩ := c.2
  obtain ⟨_,_,_,_,_,act'⟩ := d.2
  have nl := (factors p act nk).2
  obtain ⟨a,w,sq,ww,load⟩ := Thermal.fourth p c
  obtain ⟨a',w',sq',ww',load'⟩ := Thermal.fourth p d
  have ew := cancel_factor p.incidence.rays (factors p load nk).1 load load'
  have sa : SquareValue (Links K) e f a := ⟨_,_,norm_square_fixed p c.1,sq⟩
  have sa' : SquareValue (Links K) e f a' := ⟨_,_,norm_square_fixed p d.1,sq'⟩
  have ea := Thermal.square_injective p ab sa sa' (p.product_nonzero nl nl sq) ww (ew.symm ▸ ww')
  have el := Thermal.square_injective p ab c.1 d.1 nl sq (ea.symm ▸ sq')
  exact ⟨el,p.cancel_right nl act (el.symm ▸ act')⟩

/-- If all length labels are at most b, every cost is at least κ/b. -/
theorem lower (r : ReturnsAt K e f o) (sk : SquareValue (Links K) e f κ)
    (nk : ¬ Origin (Links K) κ) (sb : SquareValue (Links K) e f b)
    (ub : Times (Links K) e f u b κ) (sl : SquareValue (Links K) e f ℓ)
    (vl : Times (Links K) e f v ℓ κ) (le : NormBelow (Links K) e f ℓ b) :
    NormBelow (Links K) e f u v := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have cent : NormsCentral (Links K) e f := unit_central ab
  have sv := square_remove p cent sl (factors p vl nk).2 (ab vl) sk
  obtain ⟨w,vb⟩ := p.product (product_axes vl).1 (product_axes ub).2
  exact (norm_mul_iff p cent sb (factors p ub nk).2 (ab ub) (ab vb)).mp
    (norm_mul p cent sv vl vb le)

/-- Test a reserve assignment on admissible histories. At each new
    diagonal observation it must allow the enlarged history and a debit.
    This requirement is a conditional accounting rule. -/
def Finances (K : X → X → X → Prop) (e f : X) (B : (X → Prop) → X → Prop)
    (cost : X → Prop) :=
  ∀ S x, Batch S → (∃ i, S i) → B S x →
    SquareValue (Links K) e f x ∧
    ∀ i j, S i → ¬ S j → K i i j →
      ∃ y c, B (Growth.Step K S) y ∧ Plus (Links K) e f y c x ∧ cost c

variable {B : (X → Prop) → X → Prop} {S : X → Prop} {cost : X → Prop}

theorem charges (r : ReturnsAt K e f o)
    (pay : Finances K e f B cost) (floor : ∀ c, cost c → NormBelow (Links K) e f u c)
    (fs : Batch S) (inh : ∃ i, S i) (start : B S x) :
    ∀ n, CanPay (Links K) e f u n x := by
  let P := fun v => ∃ T, Batch T ∧ (∃ i, T i) ∧ B T v
  refine paths (S:=P) ?_ ?_ ⟨S,fs,inh,start⟩
  · rintro v ⟨T,ft,i,bv⟩
    exact (pay T v ft i bv).1
  rintro v ⟨T,ft,i,bv⟩
  obtain ⟨fn,_,a,b,sa,nb,k,_⟩ := (reflects (datum_full r.datum)).1 T ft i
  obtain ⟨y,c,by',add,ok⟩ := (pay T v ft i bv).2 a b sa nb k.2.2.2
  exact ⟨y,c,⟨_,fn,⟨a,.inl sa⟩,by'⟩,add,floor c ok⟩

/-- A uniformly bounded length would force a threshold that the released
    comparisons can never uniformly cross. Only the product is fixed.
    No density equation is required. -/
theorem barrier (r : ReturnsAt K e f o) (sk : SquareValue (Links K) e f κ)
    (nk : ¬ Origin (Links K) κ) (sb : SquareValue (Links K) e f b)
    (nb : ¬ Origin (Links K) b)
    (pay : Finances K e f B (fun c => ∃ ℓ, SquareValue (Links K) e f ℓ ∧
      Times (Links K) e f c ℓ κ ∧ NormBelow (Links K) e f ℓ b))
    (fs : Batch S) (inh : ∃ i, S i) (start : B S x) :
    ∃ u d, Times (Links K) e f u b κ ∧ Times (Links K) e f d u x ∧
      SquareValue (Links K) e f d ∧ ¬ CrossesAt K e f d := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨u,ru,ub,_⟩ := p.divide_right (norm_square_fixed p sb).1 nb (norm_square_fixed p sk).1
  have su := square_remove p (unit_central ab) sb nb (ab ub) sk
  have nu := (factors p ub nk).1
  have sx := (pay S x fs inh start).1
  obtain ⟨d,_,du,_⟩ := p.divide_right ru nu (norm_square_fixed p sx).1
  refine ⟨u,d,ub,du,square_remove p (unit_central ab) su nu (ab du) sx,?_⟩
  intro crossed
  obtain ⟨_,mk,le⟩ := (threshold_iff_mark r).mp crossed
  obtain ⟨n,stop⟩ := cutoff r su nu du mk le
  apply stop
  refine charges r pay ?_ fs inh start (n+1)
  rintro c ⟨_,sl,cl,lb⟩
  exact lower r sk nk sb ub sl cl lb

theorem unbounded_length (r : ReturnsAt K e f o)
    (cross : ∀ t, SquareValue (Links K) e f t → ¬ ¬ CrossesAt K e f t)
    (sk : SquareValue (Links K) e f κ) (nk : ¬ Origin (Links K) κ)
    (sb : SquareValue (Links K) e f b) (nb : ¬ Origin (Links K) b)
    (fs : Batch S) (inh : ∃ i, S i) (start : B S x) :
    ¬ Finances K e f B (fun c => ∃ ℓ, SquareValue (Links K) e f ℓ ∧
      Times (Links K) e f c ℓ κ ∧ NormBelow (Links K) e f ℓ b) := by
  intro pay
  obtain ⟨_,_,_,_,sd,no⟩ := barrier r sk nk sb nb pay fs inh start
  exact cross _ sd no

#print axioms fixed_density
#print axioms lower
#print axioms Finances
#print axioms charges
#print axioms barrier
#print axioms unbounded_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
