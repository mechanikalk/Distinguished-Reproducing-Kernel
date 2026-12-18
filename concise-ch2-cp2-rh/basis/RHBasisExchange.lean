import RHBasisEval
import RHContactProduct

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

/-- Evaluate a coefficient identity by exchanging the two finite sums.
    The same weight multiplies every term in its column, including when
    either the weight or the argument vanishes. -/
theorem basis_expansion_eval (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (s : IndexSum Q o I H) (idx : ∀ j, I j → rc_count Q e o j)
    (exp : BasisExpansion Q e o I H C A) (ev : BasisEval Q e o H C x y) :
    H (fun i z => ∃ a m, A i a ∧ BasisEval Q e o H (BasisEntry Q e o i) x m ∧
      am_mul Q e o a m z) y := by
  let T (j i z : X) := ∃ a b p m, A i a ∧ BasisEntry Q e o i j b ∧
    rpow_at Q e o x j p ∧ am_mul Q e o b p m ∧ am_mul Q e o a m z
  have grid : H (fun j => H (T j)) y := by
    unfold BasisEval at ev
    refine index_map s ev ?_
    rintro j _ hj ⟨c,p,jc,power,cp⟩
    have read := exp.2 j hj c jc
    unfold BasisRead at read
    refine index_mul w pin s read (aq_comm w cp (rpow_axis w power)) ?_
    rintro i _ _ hi ⟨a,b,ia,ij,ab⟩ pl
    have rb := zr_axis w (basis_entry_rational w (idx i hi) ij)
    obtain ⟨m,bp,_⟩ := am_total w rb p
    exact ⟨a,b,p,m,ia,ij,power,bp,contact_path w ab bp (aq_comm w pl (am_closed w ab rb))⟩
  have cols := index_exchange_forward (U:=T) w pin s s grid
  refine index_map s cols ?_
  intro i t hi row
  obtain ⟨a,ia⟩ := (exp.1 i hi).1
  have take : ∃ m, BasisEval Q e o H (BasisEntry Q e o i) x m ∧ am_mul Q e o a m t := by
    unfold BasisEval
    refine index_unmul w s (zr_axis w ((exp.1 i hi).2.1 a ia)) row ?_
    rintro j _ _ ⟨r,b,p,m,ir,ij,power,bp,rm⟩
    have eq := (exp.1 i hi).2.2 _ _ ia ir
    subst r
    exact ⟨m,⟨b,p,ij,power,bp⟩,rm⟩
  obtain ⟨m,im,am⟩ := take
  exact ⟨a,m,ia,im,am⟩

#print axioms basis_expansion_eval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
