import SignedActionLinear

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
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- A split relative to any chosen direction, including the origin. -/
theorem hs_ray_split (w : rw_marked Q e o f M D P) (i x : X) :
    ∃ a p v, am_mul Q e o a i p ∧ IntrinsicSum Q p v x ∧ ap_value Q e o v i o := by
  obtain ⟨c,ii,_⟩ := ap_total w i i
  rcases ro_cases w c with co|live
  · have zi := (am_is_zero w).mpr ((ah_anisotropic w ii).mp co)
    exact ⟨o,o,x,am_zero_left,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1,ap_null w zi x⟩
  obtain ⟨d,xi,_⟩ := ap_total w x i
  obtain ⟨a,ac⟩ := ap_divide w ii.1 xi.1 live
  obtain ⟨p,ip,_⟩ := am_total w (ad_axis w ac) i
  obtain ⟨v,pv⟩ := (an_group w).reversible.onto p x
  exact ⟨a,p,v,ip,pv,hs_probe_difference w pv (ap_linear w ii ip ac) xi⟩

theorem hs_split_form (w : rw_marked Q e o f M D P)
    (ip : am_mul Q e o a i p) (iq : am_mul Q e o b i q)
    (vx : IntrinsicSum Q p v x) (uy : IntrinsicSum Q q u y)
    (vi : ap_value Q e o v i o) (ui : ap_value Q e o u i o)
    (pq : ap_value Q e o p q r) (vu : ap_value Q e o v u s)
    (rs : IntrinsicSum Q r s t) : ap_value Q e o x y t := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pu := ap_linear w (ap_swap w ui am_star_zero) ip (am_zero_right w (ad_axis w ip))
  have qv := ap_linear w (ap_swap w vi am_star_zero) iq (am_zero_right w (ad_axis w iq))
  exact ah_add_right w (ap_add w pq (ap_swap w qv am_star_zero) vx (zero r).2)
    (ap_add w pu vu vx (zero s).1) uy rs

/-- There is a comparison symmetry fixing the chosen direction,
    reversing its orthogonal complement and fixing only multiples
    of the direction. The witness uses no chosen coordinates. -/
theorem hs_group_reflection (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (i : X) :
    ∃ T, TableAction K T ∧ T i i ∧
      (∀ y, T y y → ∃ a, am_mul Q e o a i y) ∧
      (∀ y z, ap_value Q e o y i o → IntrinsicSum Q y z o → T y z) := by
  let T := fun x y => ∃ a p v u, am_mul Q e o a i p ∧ IntrinsicSum Q p v x ∧
    ap_value Q e o v i o ∧ IntrinsicSum Q v u o ∧ IntrinsicSum Q p u y
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have total (x : X) : ∃ y, T x y := by
    obtain ⟨a,p,v,ip,pv,vi⟩ := hs_ray_split w i x
    obtain ⟨u,vu,_⟩ := g.inverse v
    obtain ⟨y,pu⟩ := g.reversible.toProbeSum.total p u
    exact ⟨y,a,p,v,u,ip,pv,vi,vu,pu⟩
  have names {x y z : X} (h : T x y) (eq : SameRow Q y z) : T x z := by
    obtain ⟨a,p,v,u,ip,pv,vi,vu,pu⟩ := h
    exact ⟨a,p,v,u,ip,pv,vi,vu,(ag_rows w am_refl am_refl eq).mp pu⟩
  have keep : ∀ {x y j k r}, T x j → T y k → ap_value Q e o x y r → ap_value Q e o j k r := by
    rintro x y j k r ⟨a,p,v,m,ip,pv,vi,vm,pm⟩ ⟨b,q,u,n,iq,qu,ui,un,qn⟩ xy
    obtain ⟨c,pq,_⟩ := ap_total w p q
    obtain ⟨d,vu,_⟩ := ap_total w v u
    obtain ⟨t,cd⟩ := g.reversible.toProbeSum.total c d
    have old := hs_split_form w ip iq pv qu vi ui pq vu cd
    have mi := hs_negate_pair w vm (zero o).1 vi
    have ni := hs_negate_pair w un (zero o).1 ui
    have new := hs_split_form w ip iq pm qn mi ni pq (hs_two_negatives w vm un vu) cd
    exact ap_compat w new am_refl am_refl (ap_unique w old xy)
  refine ⟨T,hs_pair_to_action w first second total names keep,
    ⟨e,i,o,o,am_one_left,(zero i).2,ap_zero w i,(zero o).1,(zero i).2⟩,?_,?_⟩
  · rintro y ⟨a,p,v,u,ip,pv,_,vu,pu⟩
    have vo := (an_fixed w vu).mp (g.cancel pv pu am_refl)
    have py := g.single (zero p).2 ((ag_rows w am_refl vo am_refl).mp pv)
    exact ⟨a,am_move w ip am_refl am_refl py⟩
  intro y z yi yz
  exact ⟨o,o,y,z,am_zero_left,(zero y).1,yi,yz,(zero z).1⟩

/-- A line through the origin can be tested using just the stabilizer
    of one point. At the origin this picks out only the zero row. -/
theorem hs_group_line (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    (∀ T, TableAction K T → T x x → T y y) ↔ ∃ a, am_mul Q e o a x y := by
  constructor
  · intro fixed
    obtain ⟨T,h,xx,ray,_⟩ := hs_group_reflection w first second x
    exact ray y (fixed T h xx)
  rintro ⟨a,xy⟩ T h xx
  obtain ⟨v,yv⟩ := h.total y
  have xv := (hs_action_linear w first second h).2.2.2 xx yv xy
  have vy := am_congr w xv xy am_refl am_refl
  exact h.respects am_refl ((hs_point_rows w first second v y).2.mp vy) yv

#print axioms hs_ray_split
#print axioms hs_split_form
#print axioms hs_group_reflection
#print axioms hs_group_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
