import RHNearest
import Response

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}


variable {sign : Bool}

/-- Compute the coefficient and the Gram determinant from the two vectors.
    Only the pole norm has to be nonzero. -/
def ResidualGram (Q : X → X → Prop) (e o : X) (sign : Bool) (a x b y : X) : Prop :=
  ∃ k c u d v i j m n r s l z,
    hs_drop Q e o sign a x b y k c u d v ∧
    hs_pair Q e o sign a x a x i ∧ hs_pair Q e o sign b y b y j ∧
    hs_pair Q e o sign a x b y m ∧ hs_pair Q e o sign b y a x n ∧ hs_div Q e o m j k ∧
    am_mul Q e o i j r ∧ am_mul Q e o m n s ∧ IntrinsicSum Q z s r ∧
    hs_pair Q e o sign d v d v l ∧ hs_pair Q e o sign a x d v l ∧ hs_div Q e o z j l ∧
    ∀ K C U D V, hs_drop Q e o sign a x b y K C U D V →
      SameRow Q k K ∧ SameRow Q c C ∧ SameRow Q u U ∧ SameRow Q d D ∧ SameRow Q v V

theorem residual_gram (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (x : X)
    (ny : ¬ hs_pair Q e o sign b y b y o) : ResidualGram Q e o sign a x b y := by
  obtain ⟨i,xx⟩ := hs_total w sign ra ra x x
  obtain ⟨j,yy⟩ := hs_total w sign rb rb y y
  have nj := fun eq => ny ((hs_zero w yy).mp eq)
  obtain ⟨k,c,u,d,v,drop⟩ := hs_drop_total w ra x yy nj
  obtain ⟨m,xy⟩ := hs_total w sign ra rb x y
  obtain ⟨n,yx⟩ := hs_total w sign rb ra y x
  obtain ⟨r,ij,_⟩ := am_total w (hs_axis w xx) j
  obtain ⟨s,mn,_⟩ := am_total w (hs_axis w xy) n
  obtain ⟨_,l,z,vv,xv,zs,div⟩ := hs_residual_gram w xx yy nj xy yx mn ij drop
  exact ⟨k,c,u,d,v,i,j,m,n,r,s,l,z,drop,xx,yy,xy,yx,hs_drop_value w xy yy nj drop,
    ij,mn,zs,vv,xv,div,fun _ _ _ _ _ => hs_drop_unique w ra yy nj drop⟩

/-- Construct poles incident with the defining pairs. The mixed determinant
    reverses the order of the poles. Both normalized graphs have the same domain. -/
def PolarSides (Q : X → X → Prop) (e o : X) (sign : Bool) (a x b y c u d v : X) : Prop :=
  ∃ i p j s, hs_pair Q e o sign a x i p o ∧ hs_pair Q e o sign b y i p o ∧
    hs_pair Q e o sign c u j s o ∧ hs_pair Q e o sign d v j s o ∧
    (∀ h, hp_exterior Q e o sign a x b y a x b y h ↔ hs_pair Q e o sign i p i p h) ∧
    (∀ h, hp_exterior Q e o sign c u d v c u d v h ↔ hs_pair Q e o sign j s j s h) ∧
    (∀ h, hp_exterior Q e o sign a x b y c u d v h ↔ hs_pair Q e o sign j s i p h) ∧
    (∀ q t, hp_line Q e o sign a x b y c u d v q t ↔ hs_read Q e o sign i p j s q t)

theorem polar_sides (w : rw_marked Q e o f M D P) (sign : Bool)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (x y u v : X) : PolarSides Q e o sign a x b y c u d v := by
  obtain ⟨_,_,xa⟩ := hp_resolve w ra x
  obtain ⟨_,_,yb⟩ := hp_resolve w rb y
  obtain ⟨_,_,uc⟩ := hp_resolve w rc u
  obtain ⟨_,_,vd⟩ := hp_resolve w rd v
  obtain ⟨T,p,left⟩ := hp_polar_total w sign xa yb
  obtain ⟨Z,s,right⟩ := hp_polar_total w sign uc vd
  obtain ⟨_,ab,ct⟩ := left.2.2.2
  obtain ⟨_,cd,cz⟩ := right.2.2.2
  obtain ⟨ap,bp⟩ := hp_incidence w xa yb left.2.2.1 ab ct
  obtain ⟨cs,ds⟩ := hp_incidence w uc vd right.2.2.1 cd cz
  exact ⟨T.1,p,Z.1,s,ap,bp,cs,ds,fun _ => hp_norm w left,fun _ => hp_norm w right,
    fun _ => hp_lagrange w left right,fun _ _ => hp_line_iff w left right⟩

def ProjectionLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ sign a x b y, Aligned Q e a → Aligned Q e b → ¬ hs_pair Q e o sign b y b y o →
    ResidualGram Q e o sign a x b y) ∧
  (∀ sign a x b y q t i, hs_read Q e o sign a x b y q t → hs_pair Q e o sign a x a x i →
    ∃ k c u d v p l, hs_drop Q e o sign a x b y k c u d v ∧
      hs_pair Q e o sign d v c u o ∧ hs_pair Q e o sign c u d v o ∧
      hs_pair Q e o sign c u c u p ∧ hs_pair Q e o sign d v d v l ∧
      IntrinsicSum Q p l i ∧ hs_div Q e o p i t ∧ hs_div Q e o l i q ∧
      (¬ SameRow Q l o → hs_read Q e o sign a x d v t q)) ∧
  (∀ a x b y q t, hs_read Q e o true a x b y q t → PolarMinimum Q e o a x b y q t) ∧
  ∀ sign a x b y c u d v, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
    PolarSides Q e o sign a x b y c u d v

theorem projection_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ProjectionLaws Q e o :=
  ⟨fun _ _ x _ _ ra rb => residual_gram w ra rb x,
   fun _ _ _ _ _ _ _ _ => hs_projection w,
   fun _ _ _ _ _ _ => polar_minimum w pin,
   fun sign _ x _ y _ u _ v ra rb rc rd => polar_sides w sign ra rb rc rd x y u v⟩

theorem projection_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, Origin Q o ∧ hs_shared Q e K L ∧ ProjectionLaws Q e o ∧
      hs_member K L (ProjectionLaws Q e o) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have laws := projection_laws w pin
  exact ⟨e,o,K,L,ra_origin w,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem projection_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
      ∃ e o K L, Origin Q o ∧ hs_shared Q e K L ∧ ProjectionLaws Q e o ∧
        hs_member K L (ProjectionLaws Q e o) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,projection_from_datum h⟩

#print axioms residual_gram
#print axioms polar_sides
#print axioms projection_laws
#print axioms projection_from_datum
#print axioms projection_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
