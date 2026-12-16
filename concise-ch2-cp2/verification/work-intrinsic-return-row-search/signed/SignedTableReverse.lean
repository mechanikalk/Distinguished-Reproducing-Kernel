import SignedTableLift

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
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

/-- Reflection exchanges the two indices in each cell without changing
    its output. Compose on the output side to reduce a reversal to the
    order-preserving test. -/
theorem hs_table_reflect (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : hs_match K L x y v u)
    (ua : hs_mirror Q e o f (e,u) (e,a)) (vb : hs_mirror Q e o f (e,v) (e,b)) :
    hs_match K L x y a b := by
  obtain ⟨⟨r,xy,vu⟩,s,yx,uv⟩ := h
  obtain ⟨_,keep,other⟩ := hs_whole_mirror w first second vb ua
  exact ⟨⟨r,xy,(keep r).mp vu⟩,s,yx,(other s).mp uv⟩

theorem hs_mirror_after (w : rw_marked Q e o f M D P)
    (au : hs_extend Q e (am_star Q e o) R A U) :
    ∃ W, hs_mirror Q e o f U W ∧ hs_extend Q e (SameRow Q)
      (fun x y => ∃ u, R x u ∧ hs_mirror Q e o f (e,u) (e,y)) A W := by
  obtain ⟨y,uy⟩ := hs_affine_mirror w U.2
  obtain ⟨i,j,k,l,⟨hu,up⟩,⟨hy,yp⟩,_,ik,jl⟩ := uy
  have back := am_star_rev w au.2.1
  have mir : hs_mirror Q e o f U (A.1,y) :=
    ⟨i,j,k,l,⟨⟨am_star_axis w back,hu.2⟩,up⟩,⟨⟨au.1,hy.2⟩,yp⟩,back,ik,jl⟩
  exact ⟨(A.1,y),mir,au.1,am_refl,U.2,au.2.2,i,j,k,l,⟨hu,up⟩,⟨hy,yp⟩,am_star_one,ik,jl⟩

theorem hs_table_reversal (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → hs_match K L x y v u)
    (sign : Bool) : hs_reversal Q e o sign (hs_extend Q e (am_star Q e o) R) := by
  let S := fun x y => ∃ u, R x u ∧ hs_mirror Q e o f (e,u) (e,y)
  have total : ∀ x, ∃ y, S x y := by
    intro x
    obtain ⟨u,xu⟩ := all x
    obtain ⟨y,uy⟩ := hs_affine_mirror w u
    exact ⟨y,u,xu,uy⟩
  have same : ∀ {x y a b}, S x a → S y b → hs_match K L x y a b := by
    rintro x y a b ⟨_,xu,ua⟩ ⟨_,yv,vb⟩
    exact hs_table_reflect w first second (hits xu yv) ua vb
  have keep : hs_preserves Q e o sign (hs_extend Q e (SameRow Q) S) :=
    (hs_table_iff w first second total).mp same sign
  intro A B U V au bv r
  obtain ⟨W,uw,aw⟩ := hs_mirror_after w au
  obtain ⟨Z,vz,bz⟩ := hs_mirror_after w bv
  exact (keep aw bz r).trans (hs_mirror_law w sign vz uw r).symm

theorem hs_reversed_tables (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : ∀ sign, hs_reversal Q e o sign (hs_extend Q e (am_star Q e o) R))
    (xu : R x u) (yv : R y v) :
    (∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z) := by
  have au : hs_extend Q e (am_star Q e o) R (e,x) (e,u) := ⟨am_unit,am_star_one,xu⟩
  have bv : hs_extend Q e (am_star Q e o) R (e,y) (e,v) := ⟨am_unit,am_star_one,yv⟩
  constructor
  · intro z
    refine ((first x y z).trans (hs_compact w)).trans
      (Iff.trans ?_ ((first v u z).trans (hs_compact w)).symm)
    exact ⟨fun ⟨r,h,g⟩ => ⟨r,(law true au bv r).mp h,g⟩,
      fun ⟨r,h,g⟩ => ⟨r,(law true au bv r).mpr h,g⟩⟩
  intro z
  refine ((second x y z).trans (hs_partner w)).trans
    (Iff.trans ?_ ((second v u z).trans (hs_partner w)).symm)
  exact ⟨fun ⟨r,t,h,g⟩ => ⟨r,t,(law false au bv r).mp h,g⟩,
    fun ⟨r,t,h,g⟩ => ⟨r,t,(law false au bv r).mpr h,g⟩⟩

theorem hs_table_reverse_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u) :
    (∀ {x y u v}, R x u → R y v → hs_match K L x y v u) ↔
      ∀ sign, hs_reversal Q e o sign (hs_extend Q e (am_star Q e o) R) := by
  refine ⟨fun hits => hs_table_reversal w first second all hits,?_⟩
  intro law x y u v xu yv
  obtain ⟨h,g⟩ := hs_reversed_tables w first second law xu yv
  exact hs_match_of_cells w first second (fun r => (h r).mp) (fun s => (g s).mp)

#print axioms hs_table_reflect
#print axioms hs_mirror_after
#print axioms hs_table_reversal
#print axioms hs_reversed_tables
#print axioms hs_table_reverse_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
