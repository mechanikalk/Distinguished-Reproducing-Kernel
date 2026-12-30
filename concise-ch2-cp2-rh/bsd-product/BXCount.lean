import BQReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c p q x y r N : X}

/-- A change of name for the modulus preserves both division witnesses. -/
theorem bx_division_move (w : rw_marked Q e o f M D P)
    (left : CountDivision Q e o p x y r) (pq : SameRow Q p q) :
    CountDivision Q e o q x y r := by
  obtain ⟨hy,hr,⟨b,hb,nb,rb⟩,a,py,ar⟩ := left
  exact ⟨hy,hr,⟨b,hb,nb,(ag_rows w am_refl am_refl pq).mp rb⟩,
    a,am_move w py pq am_refl am_refl,ar⟩

theorem bx_point_move (w : rw_marked Q e o f M D P)
    (left : BQPoint Q e o p c x y) (pq : SameRow Q p q) :
    BQPoint Q e o q c x y := by
  obtain ⟨a,b,d,xa,ac,yy,i,j,t,first,last⟩ := left
  exact ⟨a,b,d,xa,ac,yy,i,j,t,bx_division_move w first pq,bx_division_move w last pq⟩

/-- Keep the entire scan, including the misses and the sum of hit indices. -/
theorem bx_count_move (w : rw_marked Q e o f M D P)
    (left : BQCount Q e o p c N) (pq : SameRow Q p q) : BQCount Q e o q c N := by
  have hit {u v t : X} (h : BQHit Q e o u c t) (uv : SameRow Q u v) : BQHit Q e o v c t := by
    obtain ⟨a,b,⟨l,le,div⟩,point⟩ := h
    exact ⟨a,b,⟨l,le,bx_division_move w div uv⟩,bx_point_move w point uv⟩
  obtain ⟨m,a,s,pp,read,ae⟩ := left
  refine ⟨m,a,s,am_move w pp pq pq am_refl,?_,ae⟩
  refine read (CountRead Q e o (BQHit Q e o q c))
    (fun _ _ _ io jo uo => count_read_start io jo uo) ?_
  rintro i t j u k v hi prev it (⟨yes,jk,ut⟩|⟨no,jk,uv⟩)
  · exact count_read_next hi prev it (.inl ⟨hit yes pq,jk,ut⟩)
  exact count_read_next hi prev it (.inr ⟨fun h => no (hit h (am_rev pq)),jk,uv⟩)

theorem bx_critical_move (w : rw_marked Q e o f M D P)
    (left : BQCritical Q e o p c) (pq : SameRow Q p q) : BQCritical Q e o q c := by
  obtain ⟨a,b,d,s,t,u,ha,hb,pt,aa,dd,sd,bb,dt,du⟩ := left
  exact ⟨a,b,d,s,t,u,ha,hb,bx_point_move w pt pq,aa,dd,sd,bb,
    cd_move w dt pq am_refl,cd_move w du pq am_refl⟩

#print axioms bx_division_move
#print axioms bx_point_move
#print axioms bx_count_move
#print axioms bx_critical_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
