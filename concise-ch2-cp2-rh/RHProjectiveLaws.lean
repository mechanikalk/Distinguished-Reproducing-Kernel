import RHProjectionLaws
import RHJoinGeometry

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
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}

/-- On aligned triples, agreement with the unit at one frame is
    necessary and sufficient for literal equality of all volume readings. -/
theorem unit_volume_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : AlternatingVolume Q e o ν) :
    ν (e,o,o) (o,e,o) (o,o,e) e ↔
      ∀ A B C i, hp_axes Q e A → hp_axes Q e B → hp_axes Q e C →
        (ν A B C i ↔ hp_det Q e o A B C i) := by
  have std := volume_unit w
  constructor
  · intro unit A B C i ha hb hc
    obtain ⟨_,_,atUnit,scale⟩ := volume_classification w pin law
    have eq := (atUnit e).mp unit
    cases eq
    obtain ⟨d,vol⟩ := hp_det_total w ha hb hc
    apply (scale _ _ _ d i vol).trans
    constructor
    · intro di
      have h := pin (rw_exact pin (hp_det_axis w vol)) (am_congr w di am_one_left am_refl am_refl)
      subst i
      exact vol
    exact fun h => hs_exact_name (hp_det_unique w vol h)
  exact fun all => (all _ _ _ _ std.1 std.2.1 std.2.2.1).mpr std

/-- The two signs share a determinant, unit test, and join relation.
    The volume and the matrix are comparison objects inside the result. -/
def ProjectiveLaws (Q : X → X → Prop) (e o f : X) : Prop :=
  AlternatingVolume Q e o (hp_det Q e o) ∧ hp_det Q e o (e,o,o) (o,e,o) (o,o,e) e ∧
  (∀ ν, AlternatingVolume Q e o ν →
    (ν (e,o,o) (o,e,o) (o,o,e) e ↔
      ∀ A B C i, hp_axes Q e A → hp_axes Q e B → hp_axes Q e C →
        (ν A B C i ↔ hp_det Q e o A B C i))) ∧
  (∀ A B U V, hp_axes Q e A → hp_axes Q e B → hp_axes Q e U → hp_axes Q e V →
     (∀ C, (∃ a c, hp_span Q e o a c A B C) ↔ (∃ b d, hp_span Q e o b d U V C)) →
       SameJoin Q e o A B U V) ∧
  ∀ sign,
    (∀ a x b y, Aligned Q e a → Aligned Q e b →
      (SamePolar Q e o sign a x b y ↔ ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (a,x) (b,y))) ∧
    (∀ A x B y U u V v T p Z s, hp_polar Q e o f sign A x B y T p →
      hp_polar Q e o f sign U u V v Z s →
      (SameJoin Q e o A B U V ↔ ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (T.1,p) (Z.1,s))) ∧
    (∀ ν A x B y, AlternatingVolume Q e o ν → hp_coords Q e o f A x → hp_coords Q e o f B y →
      ∃ Z s, VolumePole Q e o f sign ν A B Z s ∧
        ∀ W t, VolumePole Q e o f sign ν A B W t → hp_same Q Z W ∧ SameRow Q s t) ∧
    (∀ ν μ A x B y C u E v U p V s q t,
      AlternatingVolume Q e o ν → AlternatingVolume Q e o μ →
      ¬ ν (e,o,o) (o,e,o) (o,o,e) o → ¬ μ (e,o,o) (o,e,o) (o,o,e) o →
      hp_coords Q e o f A x → hp_coords Q e o f B y →
      hp_coords Q e o f C u → hp_coords Q e o f E v →
      VolumePole Q e o f sign ν A B U p → VolumePole Q e o f sign μ C E V s →
      (hp_line Q e o sign A.1 x B.1 y C.1 u E.1 v q t ↔ hs_read Q e o sign U.1 p V.1 s q t)) ∧
    (∀ R, hs_preserves Q e o sign R → hs_defined Q e R →
      ∃ F G H d m, hp_det Q e o F G H d ∧ am_star Q e o d m ∧ am_mul Q e o d m e ∧
        ∀ S T : X × X, hp_action Q e o f F G H S T ↔ Aligned Q e S.1 ∧ hs_close Q R S T) ∧
    ¬ ∃ a p, ∀ (C U : X × X × X) z r,
      hp_wedge Q e o (e,o,o) (o,e,o) C → hp_coords Q e o f U z → hp_dot Q e o U C r →
      hs_pair Q e o sign a p U.1 z r

theorem projective_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ProjectiveLaws Q e o f := by
  refine ⟨det_volume w,volume_unit w,fun _ => unit_volume_iff w pin,
    fun _ _ _ _ => join_of_span w,?_⟩
  intro sign
  refine ⟨fun _ _ _ _ => polar_row_iff w,fun _ _ _ _ _ _ _ _ _ _ _ _ => join_ray_iff w,
    ?_,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => volume_spread w pin,?_,hp_wrong_slot w sign⟩
  · intro ν A x B y law ax by'
    obtain ⟨_,_,pol⟩ := hp_polar_total w sign ax by'
    obtain ⟨_,_,Z,s,_,_,_,_,rep,only,_⟩ := volume_pole w pin law pol
    exact ⟨Z,s,rep,only⟩
  intro R law all
  obtain ⟨F,G,H,d,m,det,dm,unit,graph,_⟩ := volume_motion w law all
  exact ⟨F,G,H,d,m,det,dm,unit,graph⟩

theorem projective_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧
      ProjectionLaws Q e o ∧ ProjectiveLaws Q e o f ∧
      hs_member K L (ProjectionLaws Q e o ∧ ProjectiveLaws Q e o f) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have base := projection_laws w pin
  have laws := projective_laws w pin
  exact ⟨e,o,f,K,L,ra_origin w,hs_at_pair sol pin,base,laws,(hs_member_rule sol _).mp ⟨base,laws⟩⟩

theorem projective_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧
      ProjectionLaws Q e o ∧ ProjectiveLaws Q e o f ∧
      hs_member K L (ProjectionLaws Q e o ∧ ProjectiveLaws Q e o f) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,projective_from_datum h⟩

#print axioms unit_volume_iff
#print axioms projective_laws
#print axioms projective_from_datum
#print axioms projective_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
