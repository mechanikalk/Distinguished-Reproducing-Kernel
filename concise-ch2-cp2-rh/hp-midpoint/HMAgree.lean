import HMSimple
import HMProbe

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

/-- Passing the original missed-direction test survives
    multiplication of the weight by an arbitrary scalar. -/
theorem hm_weight (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    {T₀ : (α → X) → Prop}
    (seen : HOSeen Q e o F T₀ (a,φ)) (ha : am_mul Q e o h a b) :
    HOSeen Q e o F T₀ (b,φ) := by
  have rh := ad_axis w ha
  refine ⟨am_closed w ha seen.1,?_⟩
  intro B rb miss t read
  obtain ⟨m,bx⟩ := ht_read_total (A:=B) (B:=(a,φ)) w idx rb seen.1
  obtain ⟨n,xb⟩ := ht_read_total (A:=(a,φ)) (B:=B) w idx seen.1 rb
  have no := (aq_star_zero w (ht_read_star w idx bx xb)).mpr (seen.2 B rb miss m bx)
  have ax := ht_read_scale w ha xb (am_move w (am_zero_right w rh) am_refl (am_rev no) am_refl)
  exact (aq_star_zero w (ht_read_star w idx ax read)).mpr am_refl

/-- Compare readings directly, without asking observers to pick
    a proportionality factor. -/
def HMSame (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (U V Y : (X × (α → X)) × (X × (α → X))) : Prop :=
  ∀ x y, HTPair Q e o F U Y x → HTPair Q e o F V Y y → SameRow Q x y

theorem hm_determined (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N) :
    HMCore Q e o F R N Z ↔ HOSpace Q e o F R Z ∧
      ∀ U V, HOSpace Q e o F R U → HOSpace Q e o F R V →
        (∀ Y, HMOrbit Q e o F R N Y → HMSame Q e o F U V Y) → HMSame Q e o F U V Z := by
  constructor
  · intro core
    refine ⟨core.1,?_⟩
    intro U V ru rv same x y uz vz
    have tests : ∀ Y, HMOrbit Q e o F R N Y → HMRead Q e o F e U V Y :=
      fun Y orbit _ _ uy vy => am_move w am_one_left am_refl am_refl (same Y orbit _ _ uy vy)
    exact am_congr w am_one_left (core.2 e U V ru rv tests _ _ uz vz) am_refl am_refl
  rintro ⟨rz,det⟩
  refine ⟨rz,?_⟩
  intro a U V ru rv tests x y uz vz
  obtain ⟨_,un⟩ := ht_pair_total w idx (ho_valid ru) (ho_valid seed)
  obtain ⟨_,vn⟩ := ht_pair_total w idx (ho_valid rv) (ho_valid seed)
  have ra := ad_axis w (tests N (fun _ start _ => start) _ _ un vn)
  obtain ⟨b,ab,_⟩ := am_total w ra U.1.1
  obtain ⟨c,ac,_⟩ := am_total w ra U.2.1
  let B := ((b,U.1.2),(c,U.2.2))
  have rb : HOSpace Q e o F R B := ⟨hm_weight w idx ru.1 ab,hm_weight w idx ru.2 ac⟩
  obtain ⟨_,bz⟩ := ht_pair_total w idx (ho_valid rb) (ho_valid rz)
  refine am_move w (hk_scale w idx ab ac uz bz) am_refl am_refl (det B V rb rv ?_ _ _ bz vz)
  intro Y orbit m n by' vy
  obtain ⟨_,uy⟩ := ht_pair_total w idx (ho_valid ru) (ho_valid (hm_seen seed orbit))
  exact am_congr w (hk_scale w idx ab ac uy by') (tests Y orbit _ _ uy vy) am_refl am_refl

/-- The midpoint reading determines its unit probe by rows. -/
theorem hm_probe_unique (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (one : HMProbe Q e o I F R ν N) (two : HMProbe Q e o I F R ν O) : HKSame Q e o I N O := by
  have rn := ho_valid one.1
  have ro' := ho_valid two.1
  obtain ⟨a,an'⟩ := ht_pair_total w idx ro' rn
  obtain ⟨b,bo⟩ := ht_pair_total w idx rn ro'
  obtain ⟨x,nx,_⟩ := am_total w rn.1 (N.1.2 ν)
  obtain ⟨y,oy,_⟩ := am_total w ro'.1 (O.1.2 ν)
  have eb := ap_unique w (one.2.1 N _ _ rn nx one.2.2.1) (two.2.1 N _ _ rn nx bo)
  have ea := ap_unique w (two.2.1 O _ _ ro' oy two.2.2.1) (one.2.1 O _ _ ro' oy an')
  exact hm_two_tests w idx one.2.2.1 two.2.2.1 bo an' ea eb

#print axioms hm_weight
#print axioms HMSame
#print axioms hm_determined
#print axioms hm_probe_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
