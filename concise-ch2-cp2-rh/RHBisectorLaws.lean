import RHBisectorScale
import RHProjectiveLaws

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

variable {g h A B C D₀ E F G H I J N R S T U V W Y Z : X}

variable {sign : Bool} {a' b' c' x' y' z' : X}
variable {R : (X × X) → (X × X) → Prop}

/-- Incidence of two points depends only on their two polar columns. -/
theorem incidence_columns (w : rw_marked Q e o f M D P)
    (one : SamePolar Q e o sign a x a' x') (two : SamePolar Q e o sign b y b' y') :
    hs_pair Q e o sign a x b y o ↔ hs_pair Q e o sign a' x' b' y' o := by
  refine (two a x).trans ?_
  exact ⟨fun h => hs_swap w ((one b' y').mp (hs_swap w h am_star_zero)) am_star_zero,
    fun h => hs_swap w ((one b' y').mpr (hs_swap w h am_star_zero)) am_star_zero⟩

theorem focus_motion (law : hs_preserves Q e o sign R)
    (cz : R (c,z) (c',z')) (ax : R (a,x) (a',x')) :
    Focus Q e o sign c z a x j m ↔ Focus Q e o sign c' z' a' x' j m := by
  constructor
  · rintro ⟨xx,l,h,zx,xz,prod⟩
    exact ⟨(law ax ax j).mp xx,l,h,(law cz ax l).mp zx,(law ax cz h).mp xz,prod⟩
  rintro ⟨xx,l,h,zx,xz,prod⟩
  exact ⟨(law ax ax j).mpr xx,l,h,(law cz ax l).mpr zx,(law ax cz h).mpr xz,prod⟩

theorem bisector_motion (law : hs_preserves Q e o sign R)
    (cz : R (c,z) (c',z')) (ax : R (a,x) (a',x')) (by' : R (b,y) (b',y')) :
    BisectorValue Q e o sign c z a x b y r ↔ BisectorValue Q e o sign c' z' a' x' b' y' r := by
  constructor
  · rintro ⟨j,m,k,n,left,right,det⟩
    exact ⟨j,m,k,n,(focus_motion law cz ax).mp left,(focus_motion law cz by').mp right,det⟩
  rintro ⟨j,m,k,n,left,right,det⟩
  exact ⟨j,m,k,n,(focus_motion law cz ax).mpr left,(focus_motion law cz by').mpr right,det⟩

/-- For total preserving relations the preimage is recovered, up to the
    two output rows. The identity holds for every level of the polynomial. -/
theorem bisector_image (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (ax : R (a,x) (a',x')) (by' : R (b,y) (b',y')) (rc' : Aligned Q e c') :
    BisectorValue Q e o sign c' z' a' x' b' y' r ↔
      ∃ c z, Aligned Q e c ∧ hs_close Q R (c,z) (c',z') ∧ BisectorValue Q e o sign c z a x b y r := by
  have keep : hs_preserves Q e o sign (hs_close Q R) := by
    rintro A B U V ⟨_,au,h,i⟩ ⟨_,bv,j,k⟩ s
    exact (law au bv s).trans ⟨fun g => hs_move w g h i j k,
      fun g => hs_move w g (am_rev h) (am_rev i) (am_rev j) (am_rev k)⟩
  constructor
  · intro h
    obtain ⟨⟨c,z⟩,rc,cz⟩ := (hs_preserving_rigid w law all).1 (c',z') rc'
    exact ⟨c,z,rc,cz,(bisector_motion keep cz (hs_include ax) (hs_include by')).mpr h⟩
  rintro ⟨c,z,_,cz,h⟩
  exact (bisector_motion keep cz (hs_include ax) (hs_include by')).mp h

def BisectorLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ a x b y q t, hs_read Q e o true a x b y q t → (q = o ↔ SamePolar Q e o true a x b y)) ∧
  ∀ sign,
    (∀ c z a x b y, Aligned Q e c → Aligned Q e a → Aligned Q e b →
      ∃ r, BisectorValue Q e o sign c z a x b y r ∧
        ∀ s, BisectorValue Q e o sign c z a x b y s → SameRow Q s r) ∧
    (∀ c z a x b y q t p s, hs_read Q e o sign c z a x q t → hs_read Q e o sign c z b y p s →
      (BisectorValue Q e o sign c z a x b y o ↔ t = s)) ∧
    (∀ c z a x b y c' z' a' x' b' y', Aligned Q e c → Aligned Q e a → Aligned Q e b →
      Aligned Q e c' → Aligned Q e a' → Aligned Q e b' →
      SamePolar Q e o sign c z c' z' → SamePolar Q e o sign a x a' x' →
      SamePolar Q e o sign b y b' y' →
      (BisectorValue Q e o sign c z a x b y o ↔ BisectorValue Q e o sign c' z' a' x' b' y' o)) ∧
    ∀ R a x b y a' x' b' y' c' z' r, hs_preserves Q e o sign R → hs_defined Q e R →
      R (a,x) (a',x') → R (b,y) (b',y') → Aligned Q e c' →
      (BisectorValue Q e o sign c' z' a' x' b' y' r ↔
        ∃ c z, Aligned Q e c ∧ hs_close Q R (c,z) (c',z') ∧ BisectorValue Q e o sign c z a x b y r)

theorem bisector_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    BisectorLaws Q e o := by
  refine ⟨fun _ _ _ _ _ _ => exact_column_iff w pin,?_⟩
  intro sign
  exact ⟨fun _ z _ x _ y rc ra rb => bisector_total w sign rc ra rb z x y,
    fun _ _ _ _ _ _ _ _ _ _ => bisector_iff w pin,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => bisector_projective w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => bisector_image w⟩

theorem bisectors_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ ProjectionLaws Q e o ∧
      ProjectiveLaws Q e o f ∧ BisectorLaws Q e o ∧
      hs_member K L (ProjectionLaws Q e o ∧ ProjectiveLaws Q e o f ∧ BisectorLaws Q e o) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proj := projection_laws w pin
  have geom := projective_laws w pin
  have bis := bisector_laws w pin
  exact ⟨e,o,f,K,L,ra_origin w,hs_at_pair sol pin,proj,geom,bis,
    (hs_member_rule sol _).mp ⟨proj,geom,bis⟩⟩

theorem bisector_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ ProjectionLaws Q e o ∧
      ProjectiveLaws Q e o f ∧ BisectorLaws Q e o ∧
      hs_member K L (ProjectionLaws Q e o ∧ ProjectiveLaws Q e o f ∧ BisectorLaws Q e o) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,bisectors_from_datum h⟩

#print axioms incidence_columns
#print axioms focus_motion
#print axioms bisector_motion
#print axioms bisector_image
#print axioms BisectorLaws
#print axioms bisector_laws
#print axioms bisectors_from_datum
#print axioms bisector_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
