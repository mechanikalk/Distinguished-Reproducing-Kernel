import SignedAltReturn
import SignedColReport
import SignedSectionReturn
import SignedPerpMotion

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

/-- No preferred comparison, normalization, common motion or point
    has to be specified. The four witnesses can be unrelated. -/
theorem hs_alt_joint :
    ((∃ e o f R, hs_local_plane Q e o f R) ∧
     (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ∧
     (∃ k, ¬ Origin Q k ∧ hs_interchange Q k) ∧
     (∃ S x y, hs_sections Q S ∧ S x y)) ↔ ∃ i K L, rax_solution Q i K L := by
  constructor
  · rintro ⟨⟨_,_,_,_,s⟩,move,⟨_,nk,test⟩,_,_,_,sec,hit⟩
    exact hs_alt_forward s move nk test sec hit
  rintro ⟨i,K,L,h⟩
  obtain ⟨⟨e,o,f,R,s⟩,move,shared⟩ := hs_col_joint.mpr ⟨i,K,L,h⟩
  have p := hs_local_forget s
  obtain ⟨k,_,ek⟩ := hs_col_axis p (hs_shift_marks p).1
  obtain ⟨S,sec,⟨x,y,hit⟩,_⟩ := hs_alt_sections p.1 ek s.2.2.1
  exact ⟨⟨e,o,f,R,p⟩,move,shared,S,x,y,sec,hit⟩

/-- Under the other three tests the relational comparison, order
    of paired motions, global perpendicular symmetry and existence
    of a solution are equivalent. -/
theorem hs_alt_conditions (s : hs_local_plane Q e o f R)
    (move : ∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z)
    (nk : ¬ Origin Q k) (test : hs_interchange Q k) :
    ((∃ S x y, hs_sections Q S ∧ S x y) ↔ hs_pair_order Q) ∧
    (hs_pair_order Q ↔ ∃ T, hs_perp_motion Q T) ∧
    ((∃ T, hs_perp_motion Q T) ↔ ∃ i K L, rax_solution Q i K L) := by
  have hom := (hs_col_free s).mp ((hs_col_collective s).mp move)
  have toOrder : (∃ S x y, hs_sections Q S ∧ S x y) → hs_pair_order Q := by
    rintro ⟨_,_,_,sec,hit⟩
    exact hs_alt_order s hom sec hit
  have toReturn := hs_alt_from_order s move nk test
  have toMotion : (∃ i K L, rax_solution Q i K L) → ∃ T, hs_perp_motion Q T := by
    rintro ⟨_,_,_,h⟩
    obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp h)
    obtain ⟨T,rot,_⟩ := hs_perp_exists w
    exact ⟨T,rot⟩
  have toSection : (∃ T, hs_perp_motion Q T) → ∃ S x y, hs_sections Q S ∧ S x y := by
    rintro ⟨T,rot⟩
    obtain ⟨_,_,ek⟩ := hs_col_axis s (hs_shift_marks s).1
    obtain ⟨S,sec,⟨x,y,hit⟩,_⟩ := hs_alt_sections s.1 ek rot
    exact ⟨S,x,y,sec,hit⟩
  exact ⟨⟨toOrder,fun c => toSection (toMotion (toReturn c))⟩,
    ⟨fun c => toMotion (toReturn c),fun r => toOrder (toSection r)⟩,
    ⟨fun r => toReturn (toOrder (toSection r)),toMotion⟩⟩

/-- Retain the supplied predicate itself. Every nonempty predicate
    passing the same test reads both tables and separates point rows.
    A recovered motion squares to the additive inverse on rows. -/
theorem hs_alt_fold (s : hs_local_plane Q e o f R)
    (move : ∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z)
    (nk : ¬ Origin Q k) (test : hs_interchange Q k) (sec : hs_sections Q S) (hit : S x y) :
    ∃ i a b K L, ∀ T, pure_chain K L
      (hs_geometry Q i a b K L ∧ hs_local_plane Q e o f R ∧
       (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ∧
       ¬ Origin Q k ∧ hs_interchange Q k ∧ hs_sections Q S ∧ S x y ∧ hs_pair_order Q ∧
       ∃ d, Origin Q d ∧
       (∃ J, hs_perp_motion Q J ∧ ∀ {x u v}, J x u → J u v → IntrinsicSum Q x v d) ∧
       ∀ U, hs_sections Q U → (∃ r t, U r t) →
         (∀ x y, (∀ z, U x z ↔ U y z) → SameRow Q x y) ∧
         (∀ x y z, K x y z ↔ hs_section_read U (hs_chart_action Q i d true x y) i z) ∧
         (∀ x y z, L x y z ↔
           (Origin Q z ∧ hs_section_read U (hs_chart_action Q i d false x y) i z) ∨
             hs_section_read U (hs_chart_action Q i d false x y) z i)) T → T := by
  obtain ⟨i,K,L,h⟩ := hs_alt_forward s move nk test sec hit
  obtain ⟨a,b,geo⟩ := hs_report h
  have hom := (hs_col_free s).mp ((hs_col_collective s).mp move)
  have comm : hs_pair_order Q := fun p q xa ab xc cd => hs_alt_order s hom sec hit p q xa ab xc cd
  obtain ⟨d,_,_,_,_,w,first,second⟩ := au_criterion.mp (rax_solution_iff.mp h)
  obtain ⟨J,rot,twice,_⟩ := hs_perp_exists w
  refine ⟨i,a,b,K,L,rax_register _ ?_ X Q i K L h⟩
  refine ⟨geo,s,move,nk,test,sec,hit,comm,d,ra_origin w,⟨J,rot,twice⟩,?_⟩
  intro U good live
  exact ⟨fun _ _ => hs_section_separates w good live,
    fun x y z => (first x y z).trans (hs_section_compact w good live).symm,
    fun x y z => (second x y z).trans (hs_section_partner w good live).symm⟩


/-- Instead of specifying a comparison on the entire plane, test
    whether the two placements for any two axial targets can share
    one mixed corner. Ordinary placement follows on the diagonal. -/
theorem hs_rectangle_joint :
    ((∃ e o f,
      (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (∃ R, Bridge Q Q R ∧ R f e) ∧
      sx_quiet Q f e ∧ ¬ Aligned Q e f ∧
      (∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) ∧
      (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧ hs_rectangle Q e) ∧
     (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z)) ↔
      ∃ i K L, rax_solution Q i K L := by
  constructor
  · rintro ⟨⟨_,_,_,base⟩,move⟩
    exact hs_rectangle_forward base move
  rintro ⟨i,K,L,h⟩
  obtain ⟨⟨e,o,f,R,s⟩,move,_,S,x,y,sec,hit⟩ := hs_alt_joint.mpr ⟨i,K,L,h⟩
  have hom := (hs_col_free s).mp ((hs_col_collective s).mp move)
  have comm : hs_pair_order Q := fun p q xa ab xc cd => hs_alt_order s hom sec hit p q xa ab xc cd
  have test := hs_orbit_all h e (hs_shift_marks s).1
  obtain ⟨sym,zero,⟨d,quiet⟩,fe,off,cover,turn,_⟩ := s
  have joint := hs_rectangle_of sym zero (fun all => off (all f)) test comm
  exact ⟨⟨e,o,f,sym,zero,⟨R,d,fe⟩,quiet,off,cover,turn,joint⟩,move⟩


/-- A successful return supplies the mixed test on every live axis.
    The order and the mixed witnesses are recovered from the solution. -/
theorem hs_rectangle_all (h : rax_solution Q i K L) :
    hs_pair_order Q ∧ ∀ k, ¬ Origin Q k → hs_rectangle Q k := by
  obtain ⟨⟨e,o,f,R,s⟩,move,_,S,x,y,sec,hit⟩ := hs_alt_joint.mpr ⟨i,K,L,h⟩
  have hom := (hs_col_free s).mp ((hs_col_collective s).mp move)
  have comm : hs_pair_order Q := fun p q xa ab xc cd => hs_alt_order s hom sec hit p q xa ab xc cd
  refine ⟨comm,?_⟩
  intro k nk
  obtain ⟨l,_,_,_,off⟩ := hs_col_perp s nk
  exact hs_rectangle_of s.1 s.2.1 (fun all => off (all l)) (hs_orbit_all h k nk) comm

/-- Keep all original geometric witnesses, including the reference
    symmetry, and return a possibly different perpendicular motion. -/
theorem hs_rectangle_fold
    (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (d : Bridge Q Q R) (fe : R f e) (quiet : sx_quiet Q f e) (off : ¬ Aligned Q e f)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (joint : hs_rectangle Q e)
    (move : ∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) :
    ∃ i a b K L, ∀ T, pure_chain K L
      (hs_geometry Q i a b K L ∧ hs_local_plane Q e o f R ∧ hs_rectangle Q e ∧
       (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ∧
       hs_pair_order Q ∧ (∀ k, ¬ Origin Q k → hs_rectangle Q k) ∧
       (∃ J, hs_perp_motion Q J) ∧ (∃ S x y, hs_sections Q S ∧ S x y)) T → T := by
  obtain ⟨i,K,L,h⟩ := hs_rectangle_forward (e := e) (o := o) (f := f)
    ⟨sym,zero,⟨R,d,fe⟩,quiet,off,cover,turn,joint⟩ move
  have test := hs_rectangle_single joint
  have s : hs_local_plane Q e o f R :=
    ⟨sym,zero,⟨d,quiet⟩,fe,off,cover,turn,fun al => hs_orbit_axes zero test al⟩
  obtain ⟨a,b,geo⟩ := hs_report h
  obtain ⟨comm,all⟩ := hs_rectangle_all h
  obtain ⟨sec,rot,_⟩ := hs_alt_conditions s move (hs_shift_marks s).1 test
  refine ⟨i,a,b,K,L,rax_register _ ?_ X Q i K L h⟩
  exact ⟨geo,s,joint,move,comm,all,rot.mp comm,sec.mpr comm⟩

#print axioms hs_alt_joint
#print axioms hs_alt_conditions
#print axioms hs_alt_fold
#print axioms hs_rectangle_joint
#print axioms hs_rectangle_all
#print axioms hs_rectangle_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
