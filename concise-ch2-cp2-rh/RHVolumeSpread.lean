import RHJoins
import RHVolumeClass
import RHVolumePole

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

/-- A pole represents the given volume in the first, linear slot.
    The resulting functional, rather than any coordinates for a wedge,
    specifies it. -/
def VolumePole (Q : X → X → Prop) (e o f : X) (sign : Bool)
    (ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop)
    (A B Z : X × X × X) (s : X) : Prop :=
  hp_coords Q e o f Z s ∧ ∀ C z i, hp_coords Q e o f C z →
    (ν A B C i ↔ hs_pair Q e o sign C.1 z Z.1 s i)

/-- The unit coefficient is nonzero exactly when at least one
    volume on the carrier is nonzero. -/
theorem volume_live (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : AlternatingVolume Q e o ν) (unit : ν (e,o,o) (o,e,o) (o,o,e) l) :
    (¬ SameRow Q l o) ↔
    ∃ A B C i, hp_axes Q e A ∧ hp_axes Q e B ∧ hp_axes Q e C ∧ ν A B C i ∧ ¬ SameRow Q i o := by
  have std := volume_unit w
  constructor
  · exact fun nl => ⟨_,_,_,l,std.1,std.2.1,std.2.2.1,unit,nl⟩
  rintro ⟨A,B,C,i,ha,hb,hc,vol,ni⟩ lo
  obtain ⟨_,_,atUnit,scale⟩ := volume_classification w pin law
  obtain ⟨_,det⟩ := hp_det_total w ha hb hc
  have zero := am_trans (law.2.1 ((atUnit _).mpr rfl) unit) lo
  exact ni ((am_zero w ((scale _ _ _ _ _ det).mp vol)).mpr (.inl zero))

theorem volume_pole (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : AlternatingVolume Q e o ν)
    (pol : hp_polar Q e o f sign A x B y T p) :
    ∃ l m Z s, ν (e,o,o) (o,e,o) (o,o,e) l ∧ am_star Q e o l m ∧
      hp_smul Q e o m T Z ∧ am_mul Q e o m p s ∧ VolumePole Q e o f sign ν A B Z s ∧
      (∀ W t, VolumePole Q e o f sign ν A B W t → hp_same Q Z W ∧ SameRow Q s t) ∧
      (¬ SameRow Q l o → (hp_same Q Z (o,o,o) ↔ hp_same Q A (o,o,o) ∨
        ∃ k, hp_smul Q e o k A B)) := by
  obtain ⟨l,rl,atUnit,scale⟩ := volume_classification w pin law
  obtain ⟨ax,by',tp,C,ab,ct⟩ := pol
  obtain ⟨m,Z,s,lm,mt,mp,rep,only⟩ := hp_scaled_unique w ct tp rl
  refine ⟨l,m,Z,s,(atUnit l).mpr rfl,lm,mt,mp,⟨rep.1,?_⟩,?_,?_⟩
  · intro U u j uu
    obtain ⟨i,dot⟩ := hp_dot_total w uu.1 C
    have det : hp_det Q e o A B U i := ⟨ax.1,by'.1,uu.1,C,ab,dot⟩
    apply (scale _ _ _ _ _ det).trans
    refine ⟨rep.2 U u i j uu dot,?_⟩
    intro hit
    obtain ⟨_,li,_⟩ := am_total w rl i
    exact am_move w li am_refl am_refl (hs_unique w (rep.2 _ _ _ _ uu dot li) hit)
  · intro W t other
    apply only W t
    refine ⟨other.1,?_⟩
    intro U u i j uu dot ij
    exact (other.2 _ _ _ uu).mp
      ((scale _ _ _ i j ⟨ax.1,by'.1,uu.1,C,ab,dot⟩).mpr ij)
  intro nl
  exact (hp_scaled_zero w nl lm mt).trans
    ((hp_zero w ct).trans (hp_dependence w ax.1 by'.1 ab))

/-- Every nonzero alternating volume selects the same incidence
    column. Both sides quantify over all probes, including signed nulls. -/
theorem volume_polar (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : AlternatingVolume Q e o ν) (live : ¬ ν (e,o,o) (o,e,o) (o,o,e) o)
    (pol : hp_polar Q e o f sign A x B y T p)
    (other : VolumePole Q e o f sign ν A B Z s) :
    SamePolar Q e o sign T.1 p Z.1 s := by
  obtain ⟨l,rl,std,scale⟩ := volume_classification w pin law
  have nl : ¬ SameRow Q l o := fun lo => live ((std o).mpr
    (pin (rw_exact pin (am_null w)) lo).symm)
  intro c z
  have both (rc : Aligned Q e c) :
      hs_pair Q e o sign c z T.1 p o ↔ hs_pair Q e o sign c z Z.1 s o := by
    obtain ⟨_,_,cz⟩ := hp_resolve w rc z
    obtain ⟨d,det⟩ := hp_det_total w pol.1.1 pol.2.1.1 cz.1
    have eval := (pole_eval_iff w pol cz).mp det
    refine (hs_zero w eval).symm.trans (Iff.trans ?_ (other.2 _ _ _ cz))
    apply Iff.trans _ (scale _ _ _ _ _ det).symm
    constructor
    · intro eq
      exact am_move w (am_zero_right w rl) am_refl (am_rev eq) am_refl
    intro prod
    exact ((am_zero w prod).mp am_refl).resolve_left nl
  exact ⟨fun h => (both (hs_args w h).1).mp h,fun h => (both (hs_args w h).1).mpr h⟩

/-- Even independently specified alternating volumes on the two sides
    yield exactly the same normalized spread and modulus. -/
theorem volume_spread (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {μ : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
    (first : AlternatingVolume Q e o ν) (second : AlternatingVolume Q e o μ)
    (n₁ : ¬ ν (e,o,o) (o,e,o) (o,o,e) o) (n₂ : ¬ μ (e,o,o) (o,e,o) (o,o,e) o)
    (ax : hp_coords Q e o f A x) (by' : hp_coords Q e o f B y)
    (cu : hp_coords Q e o f C u) (dv : hp_coords Q e o f E v)
    (left : VolumePole Q e o f sign ν A B U p) (right : VolumePole Q e o f sign μ C E V s) :
    hp_line Q e o sign A.1 x B.1 y C.1 u E.1 v q t ↔ hs_read Q e o sign U.1 p V.1 s q t := by
  obtain ⟨_,_,ab⟩ := hp_polar_total w sign ax by'
  obtain ⟨_,_,cd⟩ := hp_polar_total w sign cu dv
  exact (hp_line_iff w ab cd).trans
    (polar_read_iff w ab.2.2.1.1.1 cd.2.2.1.1.1 left.1.1.1 right.1.1.1
      (volume_polar w pin first n₁ ab left) (volume_polar w pin second n₂ cd right))

#print axioms volume_live
#print axioms volume_pole
#print axioms volume_polar
#print axioms volume_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
