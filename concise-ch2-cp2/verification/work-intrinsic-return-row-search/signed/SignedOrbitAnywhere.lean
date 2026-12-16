import SignedOrbitFrame
import SignedFrameInput
import ReturnArithmeticFour

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- The base and the two comparisons are equivalent to support for
    the pair of tables. The axis class is no longer in the input. -/
theorem hs_orbit_input :
    ((∃ o f R N, hs_frame_base Q e o f R N) ∧ hs_interchange Q e) ↔
      ∃ K L, rax_solution Q e K L := by
  constructor
  · rintro ⟨⟨o,f,R,N,base⟩,test⟩
    exact hs_frame_support.mp ⟨o,f,R,N,base,(hs_orbit_frame base).mp test⟩
  intro sol
  obtain ⟨o,f,R,N,base,cls⟩ := hs_frame_support.mpr sol
  exact ⟨⟨o,f,R,N,base⟩,(hs_orbit_frame base).mpr cls⟩

/-- Recover one pair for the entire action. The solution supplies
    the frame and comparison test. -/
theorem hs_orbit_split (s : rax_solution Q e K L) (m : pmv_pair Q H G) :
    ∃ U V, sc_pair Q U V ∧
      (∀ {x y}, H x y → Chain U U x y) ∧ (∀ {x y}, G x y → Chain V V x y) := by
  obtain ⟨⟨_,_,_,_,base⟩,test⟩ := hs_orbit_input.mpr ⟨K,L,s⟩
  obtain ⟨ne,off⟩ := hs_orbit_outside base
  exact hs_orbit_factor base.1 base.2.1 off ne test m

/-- At any live point the chart supplies an ordinary motion to
    each live point on its line. Factor that motion at the unit. -/
theorem hs_orbit_line (s : rax_solution Q e K L)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (al : Aligned Q x y) :
    ∃ H G i, sc_pair Q H G ∧ H x i ∧ H i y := by
  obtain ⟨_,_,_,_,_,w⟩ := (rax_recover.mp s).1
  obtain ⟨A,B,h,xy⟩ := af_orbit w nx ny al
  obtain ⟨H,G,p,first,_⟩ := hs_orbit_split s (pmv_of h)
  obtain ⟨i,xi,iy⟩ := first xy
  exact ⟨H,G,i,p,xi,iy⟩

/-- The two comparisons hold again at every live point, including
    those outside the original marked axis. -/
theorem hs_orbit_all (s : rax_solution Q e K L) :
    ∀ x, ¬ Origin Q x → hs_interchange Q x := by
  obtain ⟨_,_,_,_,_,w⟩ := (rax_recover.mp s).1
  intro x nx
  apply hs_orbit_of_roots
  intro a al
  rcases ag_classify w a with blank|⟨k,hit⟩
  · exact .inl blank
  exact .inr (hs_orbit_line s nx (fun z => z k hit) al)

#print axioms hs_orbit_input
#print axioms hs_orbit_split
#print axioms hs_orbit_line
#print axioms hs_orbit_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
