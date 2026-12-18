import RHBasisPad
import RHZonalUnique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- The value of band n at x. There is no chosen interval enumeration. -/
def BasisValue (Q : X → X → Prop) (e o n x y : X) :=
  ∃ a I H, BandSegment Q e o n a I H ∧ BasisEval Q e o H (BasisEntry Q e o n) x y

theorem basis_segment (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) : ∃ a I H, BandSegment Q e o n a I H := by
  obtain ⟨a,na⟩ := (an_group w).reversible.toProbeSum.total n e
  exact ⟨a,band_segment w pin hn na⟩

/-- Reading through a larger cutoff gives exactly the original value. -/
theorem basis_value_at (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (nm : Within Q e o n m)
    (seg : BandSegment Q e o m b J G) (rx : Aligned Q e x) :
    BasisValue Q e o n x y ↔ BasisEval Q e o G (BasisEntry Q e o n) x y := by
  constructor
  · rintro ⟨_,_,_,small,ev⟩
    exact basis_pad w pin hn nm small seg rx ev
  intro ev
  obtain ⟨a,I,H,small⟩ := basis_segment w pin hn
  have idx (j : X) (hj : I j) := ((small.2.1 j).mp hj).1
  obtain ⟨z,hz⟩ := basis_eval_total w small.1 idx (basis_column w pin hn idx) rx
  have big (j : X) (hj : J j) := ((seg.2.1 j).mp hj).1
  have eq := basis_eval_unique w pin seg.1 big (basis_column w pin hn big) rx ev
    (basis_pad w pin hn nm small seg rx hz)
  subst y
  exact ⟨a,I,H,small,hz⟩

theorem basis_value_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (rx : Aligned Q e x) :
    ∃ y, Aligned Q e y ∧ BasisValue Q e o n x y ∧ ∀ z, BasisValue Q e o n x z → z = y := by
  obtain ⟨a,I,H,seg⟩ := basis_segment w pin hn
  have idx (j : X) (hj : I j) := ((seg.2.1 j).mp hj).1
  have v := basis_column w pin hn idx
  obtain ⟨y,hy⟩ := basis_eval_total w seg.1 idx v rx
  refine ⟨y,basis_eval_axis w seg.1 hy,⟨a,I,H,seg,hy⟩,?_⟩
  intro z hz
  have nn : Within Q e o n n :=
    ⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).2⟩
  exact basis_eval_unique w pin seg.1 idx v rx ((basis_value_at w pin hn nn seg rx).mp hz) hy

/-- The definition agrees with every polynomial response of degree n
    to the two tables. No spectral label is chosen independently. -/
theorem basis_value_response (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hn : rc_count Q e o n) (rl : Aligned Q e l) (law : ZResponse Q e o K L l A)
    (deg : ZDegree Q e o n A) (seg : BandSegment Q e o n a I H) (rx : Aligned Q e x) :
    BasisValue Q e o n x y ↔ BasisEval Q e o H A x y := by
  have label := (zresponse_degree w pin k' l' rl hn law).mp deg
  have eq := zresponse_unique w pin k' l' rl law
  have nn : Within Q e o n n :=
    ⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).2⟩
  refine (basis_value_at w pin hn nn seg rx).trans ?_
  unfold BasisEval
  constructor
  · intro ev
    refine index_map seg.1 ev ?_
    rintro j z _ ⟨b,p,⟨m,other,entry⟩,power,bp⟩
    have lm := zlabel_unique w pin hn label other
    subst m
    exact ⟨b,p,(eq j b).mpr entry,power,bp⟩
  intro ev
  refine index_map seg.1 ev ?_
  rintro j z _ ⟨b,p,entry,power,bp⟩
  exact ⟨b,p,⟨l,label,(eq j b).mp entry⟩,power,bp⟩

#print axioms BasisValue
#print axioms basis_segment
#print axioms basis_value_at
#print axioms basis_value_total
#print axioms basis_value_response
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
