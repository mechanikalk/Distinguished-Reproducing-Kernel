import RHBasisExchange
import RHBasisValue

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

/-- The scalar identity holds for every input on the recovered axis. -/
theorem basis_point (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (target : BandSegment Q e o c c' N F)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c)
    (exp : BasisExpansion Q e o N F (BasisProduct Q e o H G (BasisEntry Q e o a) (BasisEntry Q e o b)) A)
    (rx : Aligned Q e x) (one : BasisValue Q e o a x u) (two : BasisValue Q e o b x v)
    (uv : am_mul Q e o u v y) :
    F (fun i z => ∃ a m, A i a ∧ BasisValue Q e o i x m ∧ am_mul Q e o a m z) y := by
  have self (d : X) : Within Q e o d d :=
    ⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).2⟩
  have prod := basis_product_eval w pin left right target ab rx
    ((basis_value_at w pin ha (self a) left rx).mp one)
    ((basis_value_at w pin hb (self b) right rx).mp two) uv
  have evaluated := basis_expansion_eval w pin target.1
    (fun i hi => ((target.2.1 i).mp hi).1) exp prod
  refine index_map target.1 evaluated ?_
  rintro i z hi ⟨r,m,ir,value,rm⟩
  obtain ⟨ci,ic⟩ := (target.2.1 i).mp hi
  exact ⟨r,m,ir,(basis_value_at w pin ci ic target rx).mpr value,rm⟩

/-- Every weighted sum is single valued, including at a root. -/
theorem basis_mix_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (target : BandSegment Q e o c c' N F) (vec : BasisVector Q e o N A)
    (rx : Aligned Q e x)
    (one : F (fun i z => ∃ a m, A i a ∧ BasisValue Q e o i x m ∧ am_mul Q e o a m z) y)
    (two : F (fun i z => ∃ a m, A i a ∧ BasisValue Q e o i x m ∧ am_mul Q e o a m z) z) : y = z := by
  have rz : Aligned Q e z := by
    refine index_axis w target.1 ?_ two
    rintro _ _ _ ⟨_,_,_,⟨_,_,_,seg,ev⟩,rm⟩
    exact am_closed w rm (basis_eval_axis w seg.1 ev)
  apply pin (rw_exact pin rz)
  refine index_single w target.1 ?_ one two
  rintro i _ _ hi ⟨a,p,ia,ip,ap⟩ ⟨b,q,ib,iq,bq⟩
  have eq := (vec i hi).2.2 a b ia ib
  subst b
  obtain ⟨_,_,_,only⟩ := basis_value_total w pin ((target.2.1 i).mp hi).1 rx
  have pq := (only _ ip).trans (only _ iq).symm
  subst q
  exact am_congr w ap bq am_refl am_refl

#print axioms basis_point
#print axioms basis_mix_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
