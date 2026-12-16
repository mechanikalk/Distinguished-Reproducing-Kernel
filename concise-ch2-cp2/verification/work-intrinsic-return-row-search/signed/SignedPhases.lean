import SignedDiagonal
import SignedReturn
import SignedDomains

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Transport the same ordered cells, keeping the original witnesses
    for cubing and reciprocal, even at zero. -/
theorem hp_ordered_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : ∀ sign, hs_preserves Q e o sign R) (xu : R (e,x) (e,u)) (yv : R (e,y) (e,v)) :
    (rball Q e o x ↔ rball Q e o u) ∧
    (∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z) := by
  obtain ⟨i,xx⟩ := hs_total w false am_unit am_unit x x
  have uu := (law false xu xu i).mp xx
  refine ⟨(hs_ball w xx).trans (hs_ball w uu).symm,?_,?_⟩
  · intro z
    refine ((first x y z).trans (hs_compact w)).trans
      (Iff.trans ?_ ((first u v z).trans (hs_compact w)).symm)
    exact ⟨fun ⟨r,h,g⟩ => ⟨r,(law true xu yv r).mp h,g⟩,
      fun ⟨r,h,g⟩ => ⟨r,(law true xu yv r).mpr h,g⟩⟩
  intro z
  refine ((second x y z).trans (hs_partner w)).trans
    (Iff.trans ?_ ((second u v z).trans (hs_partner w)).symm)
  exact ⟨fun ⟨r,t,h,g⟩ => ⟨r,t,(law false xu yv r).mp h,g⟩,
    fun ⟨r,t,h,g⟩ => ⟨r,t,(law false xu yv r).mpr h,g⟩⟩

/-- Exactly the scalars of unit norm occur as determinants, even among
    actions preserving both forms, the origin, the ball and both tables. -/
theorem hp_joint_phases (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (d : X) :
    (∃ m, am_star Q e o d m ∧ am_mul Q e o d m e) ↔
      ∃ F G H, hp_det Q e o F G H d ∧
        (∀ sign, hs_preserves Q e o sign (hp_action Q e o f F G H)) ∧
        hp_action Q e o f F G H (e,o) (e,o) ∧
        (∀ x, ∃ u, hp_action Q e o f F G H (e,x) (e,u)) ∧
        (∀ u, ∃ x, hp_action Q e o f F G H (e,x) (e,u)) ∧
        (∀ x u y v, hp_action Q e o f F G H (e,x) (e,u) → hp_action Q e o f F G H (e,y) (e,v) →
          (rball Q e o x ↔ rball Q e o u) ∧
          (∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z)) := by
  constructor
  · rintro ⟨m,dm,unit⟩
    have rd := ad_axis w unit
    have law := hp_phase_law w dm unit
    exact ⟨(e,o,o),(o,e,o),(o,o,d),hp_phase_det w rd,law,hp_phase_origin w rd,
      hp_phase_affine w rd,hp_phase_onto w unit,fun _ _ _ _ => hp_ordered_cells w first second law⟩
  rintro ⟨_,_,_,det,law,_⟩
  obtain ⟨m,_,dm,_⟩ := am_star_total w (hp_det_axis w det)
  exact ⟨m,dm,hp_unitary_det w det (law true) dm⟩

/-- The earlier quarter-turn witnesses a nonidentity, nonreal phase. -/
theorem hp_live_phase (w : rw_marked Q e o f M D P) :
    ∃ i j, am_star Q e o i j ∧ am_mul Q e o i j e ∧ ¬ SameRow Q i e ∧ ¬ SameRow Q i j := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,_,_,unit,_,ne,ij,_⟩ := an_quarter w en
  exact ⟨i,j,ij,unit,fun h => ne (am_trans h (am_rev (am_star_congr w ij am_star_one h))),ne⟩

#print axioms hp_ordered_cells
#print axioms hp_joint_phases
#print axioms hp_live_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
