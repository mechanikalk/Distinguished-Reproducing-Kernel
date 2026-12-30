import BYoResponse
import BYoBound
import BYdPeak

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

/-- At every depth some arbitrarily late original total exceeds one.
    Use the large prime or prime-square coefficient on that same row. -/
theorem byo_peak (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hb : rc_count Q e o b) :
    ∃ n u, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      BOTotal Q e o G n u ∧ ¬ Box Q e o u e := by
  have hk := count_one w
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,kk⟩ := plus e e
  obtain ⟨s,rr⟩ := plus r r
  have hr := count_add w hk hk kk
  obtain ⟨c,bc⟩ := plus b e
  obtain ⟨d,cd⟩ := plus c e
  obtain ⟨j,dj⟩ := plus d e
  have hj := rc_succ (rc_succ (rc_succ hb bc) cd) dj
  obtain ⟨q,_,_,_,⟨u,hu,_,ju⟩,n,x,hn,qn,_,nx,big⟩ :=
    bv_witness w (bv_join w (bce_after w hj) (byd_pair w hA hB mask nh path (count_add w hr hr rr)))
  have jn := within_trans w ⟨u,hu,ju⟩ qn
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  exact byd_peak w data hk kk rr hb bc cd dj jn nx big

/-- A common large-prime failure. The endpoint and change precede the
    choice of insertion. Every completed cell has the same obstruction. -/
def BYoFailure (Q : X → X → Prop) (e o A B i : X) (G : X → X → Prop) (n u p : X) : Prop :=
  ∃ N δ, rc_count Q e o N ∧ ¬ SameRow Q N o ∧ Within Q e o n N ∧
    (∃ r a, rc_count Q e o r ∧ IntrinsicSum Q r e p ∧ am_mul Q e o p n a ∧ IntrinsicSum Q a r N) ∧
    BKAt Q e o G N p δ ∧ am_mul Q e o p u δ ∧
    ∀ F x y t d, BYoScan Q e o A B p F x y t d →
      ∃ v z, BMvRead Q e o A B p i F G N v ∧
        BMvRead Q e o A B p i (BVInsert Q F x y) G N z ∧ IntrinsicSum Q z δ v ∧
        ¬ (BEBox Q e o t e N δ ∧ BEBox Q e o d e N δ)

theorem byo_failure (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hi : rc_count Q e o i)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (orig : BOTotal Q e o G n u) (big : ¬ Box Q e o u e) :
    BVOutside Q e o (BYoFailure Q e o A B i G n u) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,two⟩ := plus e e
  obtain ⟨c,four⟩ := plus a a
  obtain ⟨k,eight⟩ := plus c c
  have ha := rc_succ (count_one w) two
  have hc := count_add w ha ha four
  have hk := count_add w hc hc eight
  obtain ⟨s,hs,sq⟩ := cd_mul w hn hn
  obtain ⟨l,hl,ks⟩ := cd_mul w hk hs
  refine bv_map (bce_after w hl) ?_
  rintro p hp ⟨g,hg,_,lg⟩
  obtain ⟨q,pc⟩ := plus p p
  obtain ⟨b,_,qb⟩ := cd_mul w (count_add w hp.1 hp.1 pc) hn
  obtain ⟨N,δ,hN,nN,low,high,atN,atp,pu,all⟩ :=
    byo_response (A := A) (B := B) w data hi hp hn nn pc qb orig
  refine ⟨N,δ,hN,nN,low,atN,atp,pu,?_⟩
  intro F x y t d scan
  obtain ⟨v,z,left,right,diff⟩ := all F x y t d scan
  refine ⟨v,z,left,right,diff,?_⟩
  rintro ⟨first,last⟩
  obtain ⟨_,_,_,_,_,_,_,_,pp,mz,_,_,_,_,_,_,_,_,td,ht,_,_,hd,_⟩ := scan
  have hu := bo_signed w (bo_sum_data w data) orig
  have cap := byo_bound w hp.1 hn hu ht hd pp mz td two four eight pc qb hN high pu first last
  exact big (be_drop w hp.1 hp.2.1 (count_one w) hu pu (am_one_right w (cd_axis w hp.1))
    (be_extent w ⟨g,hg,lg⟩ (be_read w cap pu sq ks)))

#print axioms byo_peak
#print axioms BYoFailure
#print axioms byo_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
