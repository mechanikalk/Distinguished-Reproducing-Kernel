import SignedSectionReturn
import SignedFrameData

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
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

/-- If u represents the oriented functional at x, then the oriented
    functional of u in the first position is the pairing against x. -/
theorem hs_section_dual (w : rw_marked Q e o f M D P)
    (j : ∀ {k r}, wa Q e f o k x r → ap_value Q e o k u r) (y : X) :
    ∃ m, wa Q e f o u y m ∧ ap_value Q e o y x m := by
  have g := an_group w
  obtain ⟨a,b,i,ra,rb,bf,ai⟩ := av_coordinates w x
  obtain ⟨c,d,l,rc,rd,df,cl⟩ := av_coordinates w y
  obtain ⟨xe,xf⟩ := ap_coordinates w ai bf ra
  obtain ⟨ye,yf⟩ := ap_coordinates w cl df rc
  obtain ⟨p,rp,ap,_⟩ := am_star_total w ra
  obtain ⟨q,rq,bq,_⟩ := am_star_total w rb
  obtain ⟨n,an,_⟩ := g.inverse a
  obtain ⟨r,pr,_⟩ := g.inverse p
  have nr := hs_sign_star w (sign := false) ap an pr
  have ue := ap_swap w (j (wa_second w xf)) bq
  have uf := ap_swap w (j (wa_flip w (wa_first w xe) an)) nr
  obtain ⟨s,cs,_⟩ := am_total w rc p
  obtain ⟨t,dt,_⟩ := am_total w rd q
  obtain ⟨k,ck,_⟩ := am_total w rc r
  obtain ⟨m,st⟩ := g.reversible.toProbeSum.total s t
  obtain ⟨v,mk⟩ := g.reversible.toProbeSum.total m k
  have sk := ag_distrib w pr cs ck (am_zero_right w rc)
  have vt := g.assoc (an_swap w st) sk mk (g.reversible.toProbeSum.zero g.origin t).2
  exact ⟨m,⟨q,r,c,d,t,k,ue,uf,ye,yf,ah_reverse w rq dt,ah_reverse w uf.1 ck,
    (ag_rows w am_refl am_refl vt).mp mk⟩,ap_formula w cl df ai bf ap bq cs dt st⟩

/-- The representing motion is a quarter turn on point rows.
    This uses the alternating functional in both orders. -/
theorem hs_section_twice (w : rw_marked Q e o f M D P)
    (j : ∀ {k r}, wa Q e f o k x r → ap_value Q e o k u r)
    (p : ∀ {k r}, wa Q e f o k u r → ap_value Q e o k v r) :
    IntrinsicSum Q x v o := by
  have g := an_group w
  obtain ⟨s,xv⟩ := g.reversible.toProbeSum.total x v
  have blank : Origin Q s := by
    intro k sk
    obtain ⟨a,h,kx⟩ := hs_section_dual w j k
    obtain ⟨b,ab,_⟩ := g.inverse a
    have ko := ah_add_right w kx (p (wa_flip w h ab)) xv ab
    exact g.origin e ((ap_contact ko).mp (w.1 _ _ sk))
  exact (ag_rows w am_refl am_refl ((am_is_zero w).mp blank)).mp xv

/-- Existence of an orthogonal contact symmetry. The reversal of the
    pairing and the square of the motion are conclusions. -/
theorem hs_perp_exists (w : rw_marked Q e o f M D P) :
    ∃ R, hs_perp_motion Q R ∧
      (∀ {x u v}, R x u → R u v → IntrinsicSum Q x v o) ∧
      ∀ {x y u v}, R x u → R y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a := by
  let J := fun x u => ∀ {k r}, wa Q e f o k x r → ap_value Q e o k u r
  have all : ∀ x, ∃ u, J x u := hs_section_direction w
  have twice : ∀ {x u v}, J x u → J u v → IntrinsicSum Q x v o :=
    fun h p => hs_section_twice w h p
  have onto : ∀ v, ∃ u, J u v := by
    intro v
    obtain ⟨x,vx,_⟩ := (an_group w).inverse v
    obtain ⟨u,xu⟩ := all x
    obtain ⟨t,ut⟩ := all u
    have tv := an_unique w (twice xu ut) (an_swap w vx)
    exact ⟨u,fun h => ap_compat w (ut h) am_refl tv am_refl⟩
  have flip : ∀ {x y u v}, J x u → J y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a := by
    intro x y u v xu yv a
    obtain ⟨b,h,xy⟩ := hs_section_dual w yv x
    have vu := xu h
    exact ⟨fun p => ap_compat w vu am_refl am_refl (ap_unique w xy p),
      fun p => ap_compat w xy am_refl am_refl (ap_unique w vu p)⟩
  refine ⟨J,⟨⟨all,onto,?_⟩,?_⟩,twice,flip⟩
  · intro x y u v xu yv
    obtain ⟨a,p,_⟩ := ap_total w x y
    exact (ap_contact p).trans ((ap_contact ((flip xu yv a).mp p)).symm.trans
      ⟨w.1 v u,w.1 u v⟩)
  intro x u xu y line yu
  obtain ⟨R,s,read⟩ := hs_section_family w am_unit
  obtain ⟨a,h⟩ := wa_total w y x
  exact s.2.2 y x line ((read h).mpr ((ap_contact (xu h)).mp yu))

#print axioms hs_section_dual
#print axioms hs_section_twice
#print axioms hs_perp_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
