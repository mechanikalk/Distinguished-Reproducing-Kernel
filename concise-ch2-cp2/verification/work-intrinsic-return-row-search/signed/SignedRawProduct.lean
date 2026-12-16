import SignedRealCubes
import ReturnOrderRoots
import RowProbe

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

open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Both the base and the result of any compact cube lie on the
    scalar line. No name on that line needs to be unique. -/
theorem hs_raw_factor (w : rw_marked Q e o f M D P)
    (h : ac_compact Q e o a b x) :
    Aligned Q e x ∧ ∃ t, Aligned Q e t ∧ hs_cube Q e o t x := by
  obtain ⟨_,_,t,i,_,tt,ti⟩ := h
  have rt := ad_axis w tt
  exact ⟨am_closed w ti (am_closed w tt rt),t,rt,i,tt,ti⟩

theorem hs_raw_cube_row (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o a x) (g : hs_cube Q e o a y) : SameRow Q x y := by
  obtain ⟨_,aa,ax⟩ := h
  obtain ⟨_,bb,bj⟩ := g
  exact am_congr w ax bj am_refl (am_congr w aa bb am_refl am_refl)

/-- Given a cube q and a nonblank middle point b, find a reading u
    at b whose square is q. Take a square root of the base, subtract
    the unit and realize this value against b. -/
theorem hs_raw_square (w : rw_marked Q e o f M D P)
    (live : ¬ Origin Q b) (rp : Aligned Q e p) (cube : hs_cube Q e o p q) :
    ∃ d u, ac_compact Q e o d b u ∧ am_mul Q e o u u q := by
  have g := an_group w
  obtain ⟨r,rr,sq⟩ := rr_root w rp
  obtain ⟨n,en,_⟩ := g.inverse e
  obtain ⟨s,nr⟩ := g.reversible.toProbeSum.total n r
  have es := az_rotate w en nr (g.reversible.toProbeSum.zero g.origin r).1
  obtain ⟨d,db⟩ := rpb_fibre w live (an_sum_axis w (an_axis w en).1 rr nr)
  obtain ⟨u,ru,_⟩ := am_total w rr p
  have cu : hs_cube Q e o r u := ⟨p,sq,ru⟩
  obtain ⟨v,uu,_⟩ := am_total w (am_closed w ru rp) u
  have vq := hs_raw_cube_row w (hs_cube_product w cu cu sq uu) cube
  exact ⟨d,u,⟨s,db,r,p,es,sq,ru⟩,am_move w uu am_refl am_refl vq⟩

/-- Over any middle point close the two edges so that the pairing
    of their labels is reproduced. The closing point is chosen before
    any further test. At a blank middle point the original labels can
    be reused, even when they are different names for the unit. -/
theorem hs_raw_close (w : rw_marked Q e o f M D P)
    (ax : ac_compact Q e o a b x) (cy : ac_compact Q e o b c y) :
    ∃ d u v q, ac_compact Q e o d b u ∧ ac_compact Q e o b d v ∧
      ap_value Q e o x y q ∧ ap_value Q e o u v q := by
  rcases ag_classify w b with blank|⟨i,bi⟩
  · have ey := ac_compact_unique w (ac_unit w (ap_zero w c)).1
      ((ac_move w ((am_is_zero w).mp blank) am_refl am_refl).1 cy)
    obtain ⟨q,xy,_⟩ := ap_total w x y
    have ba := (ac_move w (am_rev ((am_is_zero w).mp blank)) am_refl ey).1
      (ac_unit w (ap_zero w a)).1
    exact ⟨a,x,y,q,ax,ba,xy,xy⟩
  obtain ⟨z,cz,_⟩ := (ac_total w c b).1
  have yz := (ac_hermitian w).1 cy cz
  obtain ⟨rx,s,rs,sx⟩ := hs_raw_factor w ax
  obtain ⟨rz,t,rt,tz⟩ := hs_raw_factor w cz
  obtain ⟨p,st,_⟩ := am_total w rs t
  obtain ⟨q,xz,_⟩ := am_total w rx z
  obtain ⟨d,u,du,uu⟩ := hs_raw_square w (fun h => h i bi)
    (am_closed w st rt) (hs_cube_product w sx tz st xz)
  obtain ⟨v,dv,_⟩ := (ac_total w b d).1
  have vu := (ac_hermitian w).1 dv du
  exact ⟨d,u,v,q,du,dv,
    ah_right w (ap_scalar w rx) yz (am_one_right w (am_star_axis w yz)) xz,
    ah_right w (ap_scalar w (ad_axis w uu)) vu (am_one_right w (am_star_axis w vu)) uu⟩

#print axioms hs_raw_factor
#print axioms hs_raw_cube_row
#print axioms hs_raw_square
#print axioms hs_raw_close
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
