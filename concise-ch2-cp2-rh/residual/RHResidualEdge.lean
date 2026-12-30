import RHDoublePass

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

/-- Two readings at the same reciprocal pair recover the mixed row.
    This is the multiplication identity used in a cell ratio, with
    no requirement that the output row have a unique name. -/
theorem residual_ratio (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hq : Gaussian Q e o i q) (hs : Gaussian Q e o i s)
    (qx : am_mul Q e o q x e) (sy : am_mul Q e o s y e)
    (cz : K z z c) (kx : K x y k) (lx : L x y l)
    (zz : ap_value Q e o z z m) (xy : ap_value Q e o x y a)
    (ratio : CellRatio Q e o K L c k l r) : am_mul Q e o a r m := by
  obtain ⟨b,_,sb,_⟩ := am_star_total w (ad_axis w sy)
  obtain ⟨d,qb,_⟩ := am_total w (ad_axis w qx) b
  have da := inverse_mixed w qx sy sb qb xy
  have gd := gaussian_mul w hi hq (gaussian_star w hi hs sb) qb
  obtain ⟨z',u,v,g,j,cu,ku,lu,uu,uv,jr⟩ := ratio
  have aj := reciprocal_match w hi k' l' gd da xy uv ⟨⟨k,kx,ku⟩,l,lx,lu⟩
  have gh := ap_unique w uu (hs_single_diagonal w (.inl k') ⟨c,cz,cu⟩ zz)
  exact am_move w jr (am_rev aj) am_refl gh

/-- Read a positive step directly from the diagonals. Inclusion gives
    the Gaussian endpoint. Both cell ratios share the same mixed row,
    so n N(y) = N(x) follows before any decomposition into primes. -/
theorem residual_edge (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (edge : ReadingEdge Q e o S K L q s n) :
    ro_positive Q e o n ∧ ∃ x y a b, am_mul Q e o q x e ∧ am_mul Q e o s y e ∧
      ap_value Q e o x x a ∧ ap_value Q e o y y b ∧ am_mul Q e o n b a := by
  obtain ⟨t,r,⟨sq,cover,x,y,c,d,k,l,qx,sy,cx,dy,kx,lx,ht,hr⟩,nr⟩ := edge
  obtain ⟨A,B,C,E,pair,eq',_,es,inc⟩ := cover
  have hq := (eq q).mp sq
  have hs := (eq s).mp (((image_inside w hi eq pair eq').mpr sq)
    (inc.1.1 ⟨e,(eq e).mpr (unit_one w hi).1,es⟩))
  obtain ⟨a,xx,_⟩ := ap_total w x x
  obtain ⟨b,yy,_⟩ := ap_total w y y
  obtain ⟨u,xy,_⟩ := ap_total w x y
  have at' := residual_ratio w hi k' l' hq hs qx sy cx kx lx xx xy ht
  have ar := residual_ratio w hi k' l' hq hs qx sy dy kx lx yy xy hr
  have nb := packet_commute w ar nr at'
  have na : ¬ SameRow Q a o := fun h =>
    am_one_live w ((am_zero w qx).mpr (.inr ((ah_anisotropic w xx).mp h)))
  have live : ¬ SameRow Q b o := fun h => na ((am_zero w nb).mpr (.inr h))
  exact ⟨⟨ro_quot w (ro_diag w yy) (ro_diag w xx) live nb,
    fun h => na ((am_zero w nb).mpr (.inl h))⟩,x,y,a,b,qx,sy,xx,yy,nb⟩

#print axioms residual_ratio
#print axioms residual_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
