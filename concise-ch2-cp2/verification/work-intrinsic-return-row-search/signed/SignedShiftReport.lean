import SignedShiftFive
import SignedRayReport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Existence of a solution forces the point rule at every site,
    including sites with unrelated frames and blank names. -/
theorem hs_shift_iff (s : hs_shift_site Q e o f R) :
    (∃ i K L, rax_solution Q i K L) ↔ ∀ x, ∃ y, hs_shift_point Q e o f x y := by
  constructor
  · rintro ⟨i,K,L,h⟩
    obtain ⟨N,frame,off⟩ := hs_ray_supply h (hs_shift_marks (hs_local_site s)).1 s.2.1 s.2.2.1 s.2.2.2.1
    exact (hs_shift_total (hs_local_site s)).mpr (hs_shift_drop frame off).2
  intro all
  obtain ⟨N,frame,off⟩ := hs_shift_frame s ((hs_shift_total (hs_local_site s)).mp all)
  exact (hs_ray_iff frame).mpr off

theorem hs_shift_every :
    (∃ o f R, hs_shift_site Q e o f R ∧ (∀ x, ∃ y, hs_shift_point Q e o f x y)) ↔
    (∃ i K L, rax_solution Q i K L) ∧ ¬ Origin Q e := by
  constructor
  · rintro ⟨o,f,R,s,all⟩
    exact ⟨(hs_shift_iff s).mpr all,(hs_shift_marks (hs_local_site s)).1⟩
  intro both
  obtain ⟨o,f,R,N,base,off⟩ := hs_ray_every.mpr both
  have site := (hs_shift_drop base off).1
  exact ⟨o,f,R,site,(hs_shift_iff site).mp both.1⟩

theorem hs_shift_input :
    (∃ e o f R, hs_shift_site Q e o f R ∧ (∀ x, ∃ y, hs_shift_point Q e o f x y)) ↔
      ∃ i K L, rax_solution Q i K L := by
  constructor
  · rintro ⟨e,o,f,R,s,all⟩
    exact (hs_shift_iff s).mpr all
  rintro ⟨i,K,L,h⟩
  obtain ⟨a,d,M,D,P,w⟩ := (rax_recover.mp h).1
  exact ⟨i,hs_shift_every.mpr ⟨⟨i,K,L,h⟩,pmx_live w.1 (ra_step w)⟩⟩

theorem hs_shift_displace :
    (∃ i K L, rax_solution Q i K L) ↔
      (∃ e o f R, hs_shift_site Q e o f R) ∧
      ∃ N x y, pmx_map Q N ∧ Origin Q x ∧ N x y ∧ ¬ Origin Q y := by
  constructor
  · intro solution
    obtain ⟨e,o,f,R,s,all⟩ := hs_shift_input.mpr solution
    exact ⟨⟨e,o,f,R,s⟩,(hs_shift_total (hs_local_site s)).mp all⟩
  rintro ⟨⟨e,o,f,R,s⟩,move⟩
  exact (hs_shift_iff s).mpr ((hs_shift_total (hs_local_site s)).mpr move)

/-- Record the exact input witnesses together with the geometric
    conclusions, the derived slide and the inverse laws on rows. -/
theorem hs_shift_record (s : hs_shift_site Q e o f R)
    (all : ∀ x, ∃ y, hs_shift_point Q e o f x y) :
    ∃ i z d K L, pure_record K (pure_record L
      (hs_geometry Q i z d K L ∧ hs_shift_site Q e o f R ∧
       (∀ x, ∃ y, hs_shift_point Q e o f x y) ∧
       Slide Q f (hs_shift_point Q e o f) ∧ hs_shift_point Q e o f o e ∧
       (let F := hs_shift_point Q e o f
        ∀ x y, (Chain F (Reverse F) x y ↔ SameRow Q x y) ∧
          (Chain (Reverse F) F x y ↔ SameRow Q x y)) ∧
       ∀ P, pmx_map Q P → ∀ x y u v, P x u → P y v →
         (SameRow Q x y ↔ SameRow Q u v))) := by
  obtain ⟨i,K,L,h⟩ := (hs_shift_iff s).mpr all
  obtain ⟨z,d,g⟩ := hs_report h
  obtain ⟨m,oe⟩ := hs_shift_generated (hs_local_site s) all
  have family := hs_shift_family (hs_local_site s) ((hs_shift_total (hs_local_site s)).mp all)
  exact ⟨i,z,d,K,L,(au_both (rax_solution_iff.mp h)).mpr ⟨g,s,all,m,oe,hs_shift_laws (hs_local_site s) all,family.2.2⟩⟩

/-- Requiring an individual corner at every point leaves open
    the consistency of the different possible answers. -/
theorem hs_shift_failure :
    ∃ (Q : Option (Bool × Bool) → Option (Bool × Bool) → Prop), ∃ e o f R,
      hs_shift_site Q e o f R ∧ (∀ x, Origin Q x ∨ Q x x) ∧
      (∀ x, ∃ y, hs_shift_corner Q e o f x y) ∧ ¬ ∃ i K L, rax_solution Q i K L := by
  obtain ⟨Q,e,o,f,R,s,loop,corners,fail⟩ := hs_shift_five
  exact ⟨Q,e,o,f,R,s,loop,corners,fun sol => fail ((hs_shift_iff s).mp sol f)⟩

#print axioms hs_shift_iff
#print axioms hs_shift_every
#print axioms hs_shift_input
#print axioms hs_shift_displace
#print axioms hs_shift_record
#print axioms hs_shift_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
