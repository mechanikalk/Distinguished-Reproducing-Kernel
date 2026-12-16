import SignedSkew

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Choose the unit representative of the leading coordinate on both
    sides. The construction works on every affine point. -/
theorem hs_affine_mirror (w : rw_marked Q e o f M D P) (x : X) :
    ∃ u, hs_mirror Q e o f (e,x) (e,u) := by
  obtain ⟨i,j,xa⟩ := hp_resolve w am_unit x
  obtain ⟨k,rk,ik,_⟩ := am_star_total w xa.1.2.1
  obtain ⟨l,rl,jl,_⟩ := am_star_total w xa.1.2.2
  have ht : hp_axes Q e (e,k,l) := ⟨am_unit,rk,rl⟩
  obtain ⟨u,tu⟩ := hp_coords_total w ht
  exact ⟨u,i,j,k,l,xa,tu,am_star_one,ik,jl⟩

theorem hs_mirror_ball (w : rw_marked Q e o f M D P)
    (h : hs_mirror Q e o f (e,x) (e,u)) : rball Q e o x ↔ rball Q e o u := by
  obtain ⟨i,xx⟩ := hs_total w false am_unit am_unit x x
  have uu := (hs_mirror_law w false h h i).mp xx
  exact (hs_ball w xx).trans (hs_ball w uu).symm

/-- Every pair measurement is preserved on its own domain. Each oriented
    comparison is carried to the cell with the two indices interchanged. -/
theorem hs_whole_mirror (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xu : hs_mirror Q e o f (e,x) (e,u)) (yv : hs_mirror Q e o f (e,y) (e,v)) :
    (∀ sign q t, hs_read Q e o sign e x e y q t ↔ hs_read Q e o sign e u e v q t) ∧
    (∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z) := by
  have forth (z : X) := hs_reflect_cells w (r := z) (s := z) xu yv
  have back (z : X) := hs_reflect_cells w (r := z) (s := z)
    (hs_mirror_back w yv) (hs_mirror_back w xu)
  exact ⟨fun sign _ _ => hs_reversed_read w (hs_mirror_law w sign) xu yv,
    fun z => (first x y z).trans (Iff.trans ⟨(forth z).1,(back z).1⟩ (first v u z).symm),
    fun z => (second x y z).trans (Iff.trans ⟨(forth z).2,(back z).2⟩ (second v u z).symm)⟩

/-- The same reflection changes an ordered cell on each face, even on
    the interior. Single-valuedness is used to exclude the old outputs. -/
theorem hs_ordered_loss (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ x y z i k, rball Q e o x ∧ rball Q e o y ∧ rball Q e o z ∧
      hs_mirror Q e o f (e,x) (e,x) ∧ hs_mirror Q e o f (e,y) (e,z) ∧
      K x y i ∧ ¬ K x z i ∧ L x y k ∧ ¬ L x z k := by
  obtain ⟨x,y,z,i,_,k,_,_,hx,hy,hz,sx,yz,ki,kj,ij,lk,ll,kl,_⟩ := hs_exact_gap w first second
  exact ⟨x,y,z,i,k,hx,hy,hz,hs_scalar_mirror w sx,hs_scalar_mirror w yz,ki,
    fun g => ij (ac_compact_unique w ((first _ _ _).mp g) ((first _ _ _).mp kj)),lk,
    fun g => kl (ac_partner_unique w ((second _ _ _).mp g) ((second _ _ _).mp ll))⟩

#print axioms hs_affine_mirror
#print axioms hs_mirror_ball
#print axioms hs_whole_mirror
#print axioms hs_ordered_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
