import SignedColFree
import SignedColAxes
import SignedShiftReport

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

/-- On any site it suffices to have one exact symmetry of triples
    moving a blank. Neither a translation nor any parallel classes
    are supplied to that symmetry. -/
theorem hs_col_one (s : hs_shift_site Q e o f R) :
    (∃ G x y, hs_col_action Q G ∧ Origin Q x ∧ G x y ∧ ¬ Origin Q y) ↔
      ∃ i K L, rax_solution Q i K L := by
  constructor
  · rintro ⟨_,x,y,g,z,xy,ny⟩
    exact (hs_shift_iff s).mpr ((hs_col_points (hs_local_site s)).mp (hs_col_transitive (hs_local_site s) g z xy ny))
  intro solution
  obtain ⟨G,g,oe⟩ := (hs_col_points (hs_local_site s)).mpr ((hs_shift_iff s).mp solution) e
  exact ⟨G,o,e,g,s.2.1,oe,(hs_shift_marks (hs_local_site s)).1⟩

theorem hs_col_iff_solution (s : hs_shift_site Q e o f R) :
    (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ↔
      ∃ i K L, rax_solution Q i K L :=
  (hs_col_collective (hs_local_site s)).trans
    ((hs_col_free (hs_local_site s)).trans ((hs_col_points (hs_local_site s)).trans (hs_shift_iff s).symm))

/-- The movement condition uses only collinearity. The site
    condition is listed separately, with no slide in either test. -/
theorem hs_col_input :
    ((∃ e o f R, hs_shift_site Q e o f R) ∧
      (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z)) ↔
      ∃ i K L, rax_solution Q i K L := by
  constructor
  · rintro ⟨⟨_,_,_,_,s⟩,move⟩
    exact (hs_col_iff_solution s).mp move
  intro solution
  obtain ⟨e,o,f,R,s,_⟩ := hs_shift_input.mpr solution
  exact ⟨⟨e,o,f,R,s⟩,(hs_col_iff_solution s).mpr solution⟩

/-- Retain the new admission rule, a common motion, the inverse
    identities and the direction action of every triple symmetry. -/
theorem hs_col_record (s : hs_shift_site Q e o f R)
    (move : ∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) :
    ∃ i a b K L, pure_record K (pure_record L
      (hs_geometry Q i a b K L ∧ hs_shift_site Q e o f R ∧
       (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ∧
       (∃ G, hs_col_action Q G ∧ ∀ x y, G x y → ∃ z, ¬ hs_col Q x y z) ∧
       (∀ G, hs_col_action Q G → ∀ k, ¬ Origin Q k → ∃ l, ¬ Origin Q l ∧
         ∀ {x y u v}, G x u → G y v → (Same Q k x y ↔ Same Q l u v)) ∧
       (let F := hs_shift_point Q e o f
        Slide Q f F ∧ F o e ∧ ∀ x y, (Chain F (Reverse F) x y ↔ SameRow Q x y) ∧
          (Chain (Reverse F) F x y ↔ SameRow Q x y)))) := by
  obtain ⟨i,K,L,h⟩ := (hs_col_iff_solution s).mp move
  obtain ⟨a,b,geo⟩ := hs_report h
  have free := (hs_col_collective (hs_local_site s)).mp move
  have hom := (hs_col_free (hs_local_site s)).mp free
  have all := (hs_col_points (hs_local_site s)).mp hom
  obtain ⟨m,oe⟩ := hs_shift_generated (hs_local_site s) all
  refine ⟨i,a,b,K,L,(au_both (rax_solution_iff.mp h)).mpr ?_⟩
  exact ⟨geo,s,move,free,fun _ g _ nk => hs_col_direction (hs_local_site s) hom g nk,
    m,oe,hs_shift_laws (hs_local_site s) all⟩

/-- In the five-point example every symmetry of the unlabelled
    triple relation still distinguishes the blank. -/
theorem hs_col_obstruction :
    ∃ (Q : Option (Bool × Bool) → Option (Bool × Bool) → Prop), ∃ e o f R,
      hs_shift_site Q e o f R ∧ (∀ x, ∃ y, hs_shift_corner Q e o f x y) ∧
      ∀ G, hs_col_action Q G → ∀ x y, G x y → (Origin Q x ↔ Origin Q y) := by
  obtain ⟨Q,e,o,f,R,s,_,corners,fail⟩ := hs_shift_failure
  exact ⟨Q,e,o,f,R,s,corners,fun _ g _ _ xy =>
    hs_col_fixed (hs_local_site s) (fun hom => fail ((hs_shift_iff s).mpr ((hs_col_points (hs_local_site s)).mp hom))) g xy⟩

/-- Separate the two additional restrictions at an ordinary
    geometric plane. The slide follows from the first before the
    shared-column condition enters the construction. -/
theorem hs_col_both (s : hs_shift_plane Q e o f R) :
    ((∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ∧
      hs_interchange Q e) ↔ ∃ i K L, rax_solution Q i K L := by
  constructor
  · rintro ⟨move,test⟩
    exact (hs_col_iff_solution (hs_shift_restore s test)).mp move
  rintro ⟨i,K,L,h⟩
  have test := hs_orbit_all h e (hs_shift_marks (hs_local_forget s)).1
  exact ⟨(hs_col_iff_solution (hs_shift_restore s test)).mpr ⟨i,K,L,h⟩,test⟩

theorem hs_col_missing :
    ∃ (Q : Option (Bool × Bool) → Option (Bool × Bool) → Prop), ∃ e o f R,
      hs_shift_plane Q e o f R ∧ hs_interchange Q e ∧
      ¬ (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) := by
  obtain ⟨Q,e,o,f,R,s,_,_,fail⟩ := hs_shift_failure
  exact ⟨Q,e,o,f,R,hs_shift_weaken s,s.2.2.2.2.2.2.2,
    fun move => fail ((hs_col_iff_solution s).mp move)⟩

/-- The geometric reference and the witness for shared-column
    placement can be sought independently. Neither names a unit. -/
theorem hs_col_joint :
    ((∃ e o f R, hs_shift_plane Q e o f R) ∧
     (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ∧
     (∃ k, ¬ Origin Q k ∧ hs_interchange Q k)) ↔
      ∃ i K L, rax_solution Q i K L := by
  constructor
  · rintro ⟨⟨_,_,_,_,s⟩,move,k,nk,test⟩
    obtain ⟨_,p⟩ := hs_col_any s nk
    exact (hs_col_both p).mp ⟨move,test⟩
  intro solution
  obtain ⟨⟨e,o,f,R,s⟩,move⟩ := hs_col_input.mpr solution
  have p := hs_shift_weaken s
  exact ⟨⟨e,o,f,R,p⟩,move,e,(hs_shift_marks (hs_local_forget p)).1,s.2.2.2.2.2.2.2⟩

/-- Fold the independent input witnesses and the uniform conclusions
    back into the same pair of tables. At the output one motion works
    on all points, and the shared-column test works on every live axis. -/
theorem hs_col_fold (s : hs_shift_plane Q e o f R)
    (move : ∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z)
    (nk : ¬ Origin Q k) (test : hs_interchange Q k) :
    ∃ i a b K L, ∀ T, pure_chain K L
      (hs_geometry Q i a b K L ∧ hs_shift_plane Q e o f R ∧
       (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ∧
       ¬ Origin Q k ∧ hs_interchange Q k ∧
       (∃ G, hs_col_action Q G ∧ ∀ x y, G x y → ∃ z, ¬ hs_col Q x y z) ∧
       (∀ x, ¬ Origin Q x → hs_interchange Q x) ∧
       (∀ x y, SameRow Q x y ↔ ∀ z, hs_col Q x y z) ∧
       (∀ x y, ¬ Aligned Q x y → ∃ t, Q x t ∧ Q y t ∧
         ∀ u, Q x u → Q y u → SameRow Q t u)) T → T := by
  obtain ⟨i,K,L,h⟩ := hs_col_joint.mp ⟨⟨e,o,f,R,s⟩,move,k,nk,test⟩
  obtain ⟨a,b,geo⟩ := hs_report h
  have free := (hs_col_collective (hs_local_forget s)).mp move
  have hom := (hs_col_free (hs_local_forget s)).mp free
  refine ⟨i,a,b,K,L,rax_register _ ?_ X Q i K L h⟩
  refine ⟨geo,s,move,nk,test,free,hs_orbit_all h,fun _ _ => hs_col_rows (hs_local_forget s) hom,?_⟩
  intro x y off
  obtain ⟨t,xt,yt⟩ := hs_col_meet (hs_local_forget s) hom off
  exact ⟨t,xt,yt,fun _ xu yu =>
    hs_col_unique (hs_local_forget s) hom (fun row => off (rw_line.mp (.inl row))) xt yt xu yu⟩

/-- The previous constructed model supplies a positive example
    as well as the two independent failure examples. -/
theorem hs_col_example :
    ∃ (X : Type) (Q : X → X → Prop), ∃ e o f R k,
      hs_shift_plane Q e o f R ∧
      (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ∧
      ¬ Origin Q k ∧ hs_interchange Q k := by
  obtain ⟨X,Q,i,_,_,K,L,g,_⟩ := hs_example
  obtain ⟨⟨e,o,f,R,s⟩,move,k,nk,test⟩ := hs_col_joint.mpr ⟨i,K,L,g.2.1⟩
  exact ⟨X,Q,e,o,f,R,k,s,move,nk,test⟩

#print axioms hs_col_one
#print axioms hs_col_iff_solution
#print axioms hs_col_input
#print axioms hs_col_record
#print axioms hs_col_obstruction
#print axioms hs_col_both
#print axioms hs_col_missing
#print axioms hs_col_joint
#print axioms hs_col_fold
#print axioms hs_col_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
