import RHGraphLine
import RHSignedMinor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

variable {B₁ B₂ B₃ : X → X → X → Prop}
variable {ξ η μ ν α β γ δ : X}

/-- Add two action values using the same test at the shared endpoint.
    The interior test is unrestricted. -/
def JoinForm (Q : X → X → Prop) (F G : X → X → X → Prop) (ξ η t : X) :=
  ∃ μ a b, F ξ μ a ∧ G μ η b ∧ IntrinsicSum Q a b t

/-- The weak equation with zero-endpoint probes. -/
def StationaryForm (Q : X → X → Prop) (o : X) (F : X → X → X → Prop) : Prop :=
  ∀ t, F o o t → SameRow Q t o

/-- A representation of the whole form by its two boundary readings. -/
def BoundaryRead (Q : X → X → Prop) (e o : X) (F : X → X → X → Prop) (h j : X) : Prop :=
  ∀ ξ η t, F ξ η t → ∃ a b, ap_value Q e o h ξ a ∧ ap_value Q e o j η b ∧ IntrinsicSum Q a t b

theorem weak_zero (w : rw_marked Q e o f M D P) (x : X) : ap_value Q e o x o o :=
  ap_swap w (ap_zero w x) am_star_zero

theorem boundary_stationary (w : rw_marked Q e o f M D P)
    (rep : BoundaryRead Q e o B₁ h j) : StationaryForm Q o B₁ := by
  intro t entry
  obtain ⟨a,b,ha,jb,add⟩ := rep o o t entry
  exact (an_group w).cancel ((ag_rows w (ap_unique w ha (weak_zero w h)) am_refl am_refl).mp add)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 (ap_unique w jb (weak_zero w j))

theorem boundary_move (w : rw_marked Q e o f M D P) (rep : BoundaryRead Q e o B₁ h j)
    (hx : SameRow Q h x) (jy : SameRow Q j y) : BoundaryRead Q e o B₁ x y := by
  intro ξ η t entry
  obtain ⟨a,b,ha,jb,add⟩ := rep ξ η t entry
  exact ⟨a,b,ap_compat w ha hx am_refl am_refl,ap_compat w jb jy am_refl am_refl,add⟩

theorem boundary_end (w : rw_marked Q e o f M D P)
    (rj : Aligned Q e j) (rep : BoundaryRead Q e o B₁ h j) (entry : B₁ o e t) :
    SameRow Q t j := by
  obtain ⟨a,b,ha,jb,add⟩ := rep o e t entry
  exact am_trans ((rc_add_zero w (ap_unique w ha (weak_zero w h))).mp (an_swap w add))
    (ap_unique w jb (ap_scalar w rj))

theorem boundary_start (w : rw_marked Q e o f M D P)
    (rh : Aligned Q e h) (rep : BoundaryRead Q e o B₁ h j) (entry : B₁ e o t) :
    IntrinsicSum Q h t o := by
  obtain ⟨a,b,ha,jb,add⟩ := rep e o t entry
  exact (ag_rows w (ap_unique w ha (ap_scalar w rh)) am_refl
    (ap_unique w jb (weak_zero w j))).mp add

theorem boundary_unique (w : rw_marked Q e o f M D P)
    (rh : Aligned Q e h) (rj : Aligned Q e j) (rx : Aligned Q e x) (ry : Aligned Q e y)
    (total : ∀ ξ η, ∃ t, B₁ ξ η t)
    (first : BoundaryRead Q e o B₁ h j) (second : BoundaryRead Q e o B₁ x y) :
    SameRow Q h x ∧ SameRow Q j y := by
  obtain ⟨r,er⟩ := total e o
  obtain ⟨s,os⟩ := total o e
  exact ⟨an_unique w (an_swap w (boundary_start w rh first er))
    (an_swap w (boundary_start w rx second er)),
    am_trans (am_rev (boundary_end w rj first os)) (boundary_end w ry second os)⟩

theorem boundary_glue (w : rw_marked Q e o f M D P)
    (left : BoundaryRead Q e o B₁ h j) (right : BoundaryRead Q e o B₂ j k) :
    BoundaryRead Q e o (JoinForm Q B₁ B₂) h k := by
  rintro ξ η t ⟨μ,a,b,first,second,ab⟩
  obtain ⟨x,y,hx,jy,xy⟩ := left ξ μ a first
  obtain ⟨v,g,jv,kg,vg⟩ := right μ η b second
  exact ⟨x,g,hx,kg,az_rotate w ((ag_rows w am_refl am_refl (ap_unique w jy jv)).mp xy) ab vg⟩

/-- No matching assumption at a join. Testing just the shared unit
    in a stationary form forces equality of the two boundary rows. -/
theorem boundary_match (w : rw_marked Q e o f M D P) (rj : Aligned Q e j) (rv : Aligned Q e v)
    (left : BoundaryRead Q e o B₁ h j) (right : BoundaryRead Q e o B₂ v k)
    (tl : ∀ ξ η, ∃ t, B₁ ξ η t) (tr : ∀ ξ η, ∃ t, B₂ ξ η t)
    (closed : StationaryForm Q o (JoinForm Q B₁ B₂)) : SameRow Q j v := by
  obtain ⟨a,first⟩ := tl o e
  obtain ⟨b,second⟩ := tr e o
  obtain ⟨t,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have zero := closed t ⟨e,a,b,first,second,ab⟩
  have jb := (ag_rows w (boundary_end w rj left first) am_refl zero).mp ab
  exact an_unique w (an_swap w jb) (an_swap w (boundary_start w rv right second))

theorem boundary_parts (w : rw_marked Q e o f M D P) (lo : B₁ o o o) (ro : B₂ o o o)
    (closed : StationaryForm Q o (JoinForm Q B₁ B₂)) : StationaryForm Q o B₁ ∧ StationaryForm Q o B₂ :=
  let zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  ⟨fun t h => closed t ⟨o,t,o,h,ro,(zero t).2⟩,fun t h => closed t ⟨o,o,t,lo,h,(zero t).1⟩⟩

#print axioms JoinForm
#print axioms StationaryForm
#print axioms BoundaryRead
#print axioms weak_zero
#print axioms boundary_stationary
#print axioms boundary_move
#print axioms boundary_end
#print axioms boundary_start
#print axioms boundary_unique
#print axioms boundary_glue
#print axioms boundary_match
#print axioms boundary_parts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
