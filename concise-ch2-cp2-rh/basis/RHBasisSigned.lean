import RHBasisPoint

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

/-- The same band read in the signed affine chart at q = 1 - t. -/
def BasisZonal (Q : X → X → Prop) (e o : X) (sign : Bool) (n x y z : X) :=
  ∃ q t, hs_read Q e o sign e x e y q t ∧ BasisValue Q e o n q z

theorem basis_zonal_at (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o sign e x e y q t) :
    BasisZonal Q e o sign n x y z ↔ BasisValue Q e o n q z := by
  refine ⟨?_,fun h => ⟨q,t,read,h⟩⟩
  rintro ⟨i,j,other,ev⟩
  have iq := ((hs_exact_read_unique w pin read i j).mp other).1
  subst i
  exact ev

/-- The affine comparison determines both the argument and the value. -/
theorem basis_zonal_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (read : hs_read Q e o sign e x e y q t) :
    ∃ z, Aligned Q e z ∧ ∀ r, BasisZonal Q e o sign n x y r ↔ r = z := by
  obtain ⟨z,rz,hz,only⟩ := basis_value_total w pin hn (am_star_axis w (hs_laws w read).2.1)
  refine ⟨z,rz,fun r => (basis_zonal_at w pin read).trans ⟨only r,?_⟩⟩
  intro eq
  subst r
  exact hz

/-- The product and the weighted sum name exactly the same scalar.
    The chosen weights precede the sign, the points and their reading. -/
theorem basis_signed (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (target : BandSegment Q e o c c' N F)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c)
    (exp : BasisExpansion Q e o N F (BasisProduct Q e o H G (BasisEntry Q e o a) (BasisEntry Q e o b)) A)
    (read : hs_read Q e o sign e x e y q t) :
    ∃ u v z, (∀ r, BasisZonal Q e o sign a x y r ↔ r = u) ∧
      (∀ r, BasisZonal Q e o sign b x y r ↔ r = v) ∧ am_mul Q e o u v z ∧
      ∀ r, F (fun i s => ∃ d m, A i d ∧ BasisZonal Q e o sign i x y m ∧
        am_mul Q e o d m s) r ↔ r = z := by
  obtain ⟨u,ru,first⟩ := basis_zonal_total w pin ha read
  obtain ⟨v,_,second⟩ := basis_zonal_total w pin hb read
  obtain ⟨z,uv,_⟩ := am_total w ru v
  have rq := am_star_axis w (hs_laws w read).2.1
  have sum := basis_point w pin left right target ha hb ab exp rq
    ((basis_zonal_at w pin read).mp ((first u).mpr rfl))
    ((basis_zonal_at w pin read).mp ((second v).mpr rfl)) uv
  refine ⟨u,v,z,first,second,uv,?_⟩
  intro r
  constructor
  · intro alt
    refine basis_mix_unique w pin target exp.1 rq ?_ sum
    refine index_map target.1 alt ?_
    rintro i s _ ⟨d,m,id',im,dm⟩
    exact ⟨d,m,id',(basis_zonal_at w pin read).mp im,dm⟩
  intro eq
  subst r
  refine index_map target.1 sum ?_
  rintro i s _ ⟨d,m,id',im,dm⟩
  exact ⟨d,m,id',(basis_zonal_at w pin read).mpr im,dm⟩

#print axioms BasisZonal
#print axioms basis_zonal_at
#print axioms basis_zonal_total
#print axioms basis_signed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
