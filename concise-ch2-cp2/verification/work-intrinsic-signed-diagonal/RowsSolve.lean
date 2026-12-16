import RowsCut

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

theorem rows_cut_axis (p : Spine Q e f o) (hit : Intercept Q e f o x y t b d) :
    Radial Q e d := by
  rcases hit with ⟨_,rfl⟩|⟨_,_,_,g,_⟩
  · exact zero_axis p.origin
  exact g.2.1

theorem rows_cut_unique (p : Spine Q e f o) (left : Intercept Q e f o x y t b d)
    (right : Intercept Q e f o x y t b c) : d=c := by
  rcases left with ⟨z,rfl⟩|⟨nb,P,U,g,k,a⟩
  · rcases right with ⟨_,h⟩|⟨n,_⟩
    · exact h.symm
    exact (n z).elim
  obtain ⟨j,bj⟩ := adjoint_exists p k.2.1
  obtain ⟨_,_,xy,_⟩ := pair_value p x y
  obtain ⟨u,du,su⟩ := rows_cut_read p xy nb bj (.inr ⟨nb,P,U,g,k,a⟩)
  obtain ⟨v,cv,sv⟩ := rows_cut_read p xy nb bj right
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin su sv
  exact p.cancel_right (bj.live p (fun z => nb (p.pin z))) du cv

/-- Even in the silent case there is exactly one intercept. -/
theorem rows_cut_total (p : Spine Q e f o) (x y : X) (rt : Radial Q e t) (rb : Radial Q e b) :
    ∃ d, Radial Q e d ∧ Intercept Q e f o x y t b d ∧
      ∀ c, Intercept Q e f o x y t b c → c=d := by
  rcases p.split rb with z|nz
  · have hit : Intercept Q e f o x y t b o := .inl ⟨p.pin z,rfl⟩
    exact ⟨o,zero_axis p.origin,hit,fun _ q => rows_cut_unique p q hit⟩
  obtain ⟨j,bj⟩ := adjoint_exists p rb
  obtain ⟨a,ra,xy,_⟩ := pair_value p x y
  obtain ⟨u,s⟩ := (Seed.moves p.incidence p.moves).solve p.origin rt ra
  have ru := ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1
  obtain ⟨d,rd,m,_⟩ := p.divide_right bj.1 (bj.live p nz) ru
  have hit := rows_cut_build p xy (fun (eq : b=o) => nz (eq.symm ▸ p.origin)) bj m s
  exact ⟨_,rd,hit,fun _ q => rows_cut_unique p q hit⟩

/-- The same grid height is recovered for any other admissible
    second mark. The scale tests involve only the first mark. -/
theorem rows_cut_independent (p : Spine Q e f o) (r : Spine Q e h o)
    (rb : Radial Q e b) (x y d : X) :
    Intercept Q e f o x y t b d ↔ Intercept Q e h o x y t b d := by
  have change {f h : X} (p : Spine Q e f o) (r : Spine Q e h o)
      (hit : Intercept Q e f o x y t b d) : Intercept Q e h o x y t b d := by
    rcases p.split rb with z|nz
    · have old : Intercept Q e f o x y t b o := .inl ⟨p.pin z,rfl⟩
      exact .inl ⟨p.pin z,rows_cut_unique p hit old⟩
    have nb : b≠o := fun eq => nz (eq.symm ▸ p.origin)
    obtain ⟨j,bj⟩ := adjoint_exists p rb
    obtain ⟨a,_,xy,_⟩ := pair_value p x y
    obtain ⟨u,m,s⟩ := rows_cut_read p xy nb bj hit
    have star := pair_hermitian r (r.unit_pair rb)
      (pair_grid p (p.row_zero (.inl rfl)) (p.row_zero rb) bj (adjoint_zero p)
        (p.unit_left bj.1) (p.times_zero_left (zero_axis p.origin))
        ((Seed.moves p.incidence p.moves).plus_zero bj.1 p.origin))
    exact rows_cut_build r xy nb star
      ((r.incidence.projective_times r.moves _ _ _).mp ((p.incidence.projective_times p.moves _ _ _).mpr m))
      ((r.incidence.projective_plus r.moves _ _ _).mp ((p.incidence.projective_plus p.moves _ _ _).mpr s))
  exact ⟨change p r,change r p⟩

#print axioms rows_cut_axis
#print axioms rows_cut_unique
#print axioms rows_cut_total
#print axioms rows_cut_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
