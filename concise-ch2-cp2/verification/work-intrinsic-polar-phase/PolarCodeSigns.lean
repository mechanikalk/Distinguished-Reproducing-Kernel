import PolarCodeChart

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw Rows
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

theorem polar_code_mul_neg (r : ReturnsAt K e f o) (A B : polar_code_carrier (Links K) e) :
    polar_code_eq (polar_code_mul r.spine (polar_code_neg r.spine A) B)
      (polar_code_neg r.spine (polar_code_mul r.spine A B)) := by
  have p := r.spine
  have ab : Abelian (Links K) e f := (Release.geometry r).2.2.1
  obtain ⟨_,_,a,_⟩ := A.property
  obtain ⟨_,rb,b,_⟩ := B.property
  obtain ⟨_,_,n,_⟩ := (polar_code_neg p A).property
  obtain ⟨_,_,m,_⟩ := (polar_code_mul p A B).property
  obtain ⟨_,_,u,_⟩ := (polar_code_mul p (polar_code_neg p A) B).property
  have s := p.left_dist ((polar_code_neg_read p a).mp n)
    (ab ((polar_code_mul_read p a b).mp m)) (ab ((polar_code_mul_read p n b).mp u))
    (p.times_zero_right rb)
  exact ⟨_,u,(polar_code_neg_read p m).mpr s⟩

theorem polar_code_star_neg (r : ReturnsAt K e f o) (A : polar_code_carrier (Links K) e) :
    polar_code_eq (polar_code_star r.spine (polar_code_neg r.spine A))
      (polar_code_neg r.spine (polar_code_star r.spine A)) := by
  have p := r.spine
  obtain ⟨_,_,a,_⟩ := A.property
  obtain ⟨_,_,n,_⟩ := (polar_code_neg p A).property
  obtain ⟨_,ra,u,_⟩ := (polar_code_star p A).property
  obtain ⟨_,rn,v,_⟩ := (polar_code_star p (polar_code_neg p A)).property
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ra rn
  have j := ((polar_code_star_read p a).mp u).add p ((polar_code_star_read p n).mp v)
    ((polar_code_neg_read p a).mp n) s
  exact ⟨_,v,(polar_code_neg_read p u).mpr (adjoint_unique p j (adjoint_zero p) ▸ s)⟩

theorem polar_code_neg_add (r : ReturnsAt K e f o) (A B : polar_code_carrier (Links K) e) :
    polar_code_eq (polar_code_neg r.spine (polar_code_add r.spine A B))
      (polar_code_add r.spine (polar_code_neg r.spine A) (polar_code_neg r.spine B)) := by
  have p := r.spine
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,ra,a,_⟩ := A.property
  obtain ⟨_,_,b,_⟩ := B.property
  obtain ⟨_,_,u,_⟩ := (polar_code_neg p A).property
  obtain ⟨_,rv,v,_⟩ := (polar_code_neg p B).property
  obtain ⟨i,ri,s,_⟩ := (polar_code_add p A B).property
  obtain ⟨j,rj,t,_⟩ := (polar_code_add p (polar_code_neg p A) (polar_code_neg p B)).property
  have na := (polar_code_neg_read p a).mp u
  have nb := (polar_code_neg_read p b).mp v
  have xy := (polar_code_add_read p a b).mp s
  have vu := op.commute p.origin ((polar_code_add_read p u v).mp t)
  obtain ⟨_,m⟩ := op.sum_exists p.origin ri rv
  have ix := p.plus_assoc xy nb m (op.plus_zero ra p.origin)
  obtain ⟨_,n⟩ := op.sum_exists p.origin ri rj
  have zero := p.plus_assoc (ix ▸ m) vu na n
  exact ⟨_,(polar_code_neg_read p s).mpr (zero.symm ▸ n),t⟩

theorem polar_code_neg_neg (r : ReturnsAt K e f o) (A : polar_code_carrier (Links K) e) :
    polar_code_eq (polar_code_neg r.spine (polar_code_neg r.spine A)) A := by
  have p := r.spine
  obtain ⟨_,_,a,_⟩ := A.property
  obtain ⟨_,_,n,_⟩ := (polar_code_neg p A).property
  have s := (Seed.moves p.incidence p.moves).commute p.origin ((polar_code_neg_read p a).mp n)
  exact ⟨_,(polar_code_neg_read p n).mpr s,a⟩

#print axioms polar_code_mul_neg
#print axioms polar_code_star_neg
#print axioms polar_code_neg_add
#print axioms polar_code_neg_neg
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
