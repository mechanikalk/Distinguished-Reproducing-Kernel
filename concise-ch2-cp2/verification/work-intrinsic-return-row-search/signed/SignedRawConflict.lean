import SignedRawBoth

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

/-- On either face two unit readings at opposite second arguments
    force zero pairing. This uses both readings to exclude collisions
    with the unit under cubing. -/
theorem hs_raw_zero (w : rw_marked Q e o f M D P) (yk : IntrinsicSum Q y k o)
    (obs : (ac_compact Q e o x y e ∧ ac_compact Q e o x k e) ∨
      (ac_partner Q e o x y e ∧ ac_partner Q e o x k e)) :
    ap_value Q e o x y o := by
  have one : ac_recip Q e o e e := .inr am_one_left
  have both : ac_compact Q e o x y e ∧ ac_partner Q e o x y e := by
    rcases obs with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨r,h,_⟩ := (ac_total w x y).2
      have re := ac_recip_unique w (hs_raw_right w (an_swap w yk) b h) one am_refl
      exact ⟨a,(ac_move w am_refl am_refl re).2 h⟩
    obtain ⟨r,h,_⟩ := (ac_total w x y).1
    have re := ac_recip_unique w (hs_inverse_flip w (hs_raw_right w yk h b)) one am_refl
    exact ⟨(ac_move w am_refl am_refl re).1 h,a⟩
  have zero := ap_zero w o
  have unit := ac_unit w zero
  exact hs_match_real w zero am_star_zero ⟨⟨e,unit.1,both.1⟩,e,unit.2,both.2⟩

/-- Conjugate labels pair to a square. Its vanishing forces the
    first label to represent the origin. -/
theorem hs_raw_vanish (w : rw_marked Q e o f M D P)
    (vu : am_star Q e o v u) (uv : ap_value Q e o u v o) : SameRow Q u o := by
  have ru := am_star_axis w (am_star_rev w vu)
  obtain ⟨q,uu,_⟩ := am_total w ru u
  have h := ah_right w (ap_scalar w ru) vu (am_one_right w (am_star_axis w vu)) uu
  exact ((am_zero w uu).mp (ap_unique w h uv)).elim id id

/-- Test the same opening point, the opposite of the unit, in
    both marked columns. Each face admits a reply on its own.
    Their reply points cannot be the same. The labels and the
    reflected labels can use any names allowed by the table. -/
theorem hs_raw_conflict (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (en : IntrinsicSum Q e n o)
    (nx : K n e x) (_ey : K e e y) (_np : L n e p) (eq' : L e e q)
    (qi : IntrinsicSum Q q i o) :
    ¬ ∃ d u v k r s a b c t l,
        K d e u ∧ K e d v ∧ IntrinsicSum Q v k o ∧
        K x y r ∧ K u v r ∧ K x j s ∧ K u k s ∧
        L d e a ∧ L e d b ∧ IntrinsicSum Q b c o ∧
        L p q t ∧ L a b t ∧ L p i l ∧ L a c l := by
  rintro ⟨d,u,v,k,r,s,a,b,c,t,l,du,dv,vk,xr,ur,xs,us,da,db,bc,pt,at',pl,al⟩
  have xo := (ac_recip_zero w (ac_duality w en ((first n e x).mp nx) (ac_marks w).1)).mp am_refl
  have qo := ac_partner_unique w ((second e e q).mp eq') (ac_marks w).1
  have io := (an_group w).cancel qi ((an_group w).reversible.toProbeSum.zero (ra_origin w) q).2 (am_rev qo)
  have left {h z : X} (cell : K x h z) : SameRow Q z e :=
    ac_compact_unique w ((ac_move w xo am_refl am_refl).1 ((first x h z).mp cell))
      (ac_unit w (ap_zero w h)).1
  have right {h z : X} (ho : SameRow Q h o) (cell : L p h z) : SameRow Q z e :=
    ac_partner_unique w ((ac_move w am_refl ho am_refl).2 ((second p h z).mp cell))
      (ac_unit w (ap_null w (ra_origin w) p)).2
  have uv := hs_raw_zero w vk (.inl
    ⟨(ac_move w am_refl am_refl (left xr)).1 ((first u v r).mp ur),
     (ac_move w am_refl am_refl (left xs)).1 ((first u k s).mp us)⟩)
  have ab := hs_raw_zero w bc (.inr
    ⟨(ac_move w am_refl am_refl (right qo pt)).2 ((second a b t).mp at'),
     (ac_move w am_refl am_refl (right io pl)).2 ((second a c l).mp al)⟩)
  have h := (first d e u).mp du
  have g := (second d e a).mp da
  have uo := hs_raw_vanish w ((ac_hermitian w).1 ((first e d v).mp dv) h) uv
  have ao := hs_raw_vanish w ((ac_hermitian w).2 ((second e d b).mp db) g) ab
  exact ac_disjoint w ((ac_move w am_refl am_refl uo).1 h) ((ac_move w am_refl am_refl ao).2 g)

/-- A concrete failure of the shared endpoint condition for every
    paired solution. The two nonempty sets of valid replies are
    disjoint even as sets of rows. -/
theorem hs_raw_split (s : rax_solution Q e K L) :
    ∃ o n, IntrinsicSum Q e n o ∧
    ∃ x y p q j i, K n e x ∧ K e e y ∧ L n e p ∧ L e e q ∧
      IntrinsicSum Q y j o ∧ IntrinsicSum Q q i o ∧
      (let left := fun d =>
        ∃ u v k r t, K d e u ∧ K e d v ∧ IntrinsicSum Q v k o ∧
          K x y r ∧ K u v r ∧ K x j t ∧ K u k t
       let right := fun d =>
        ∃ u v k r t, L d e u ∧ L e d v ∧ IntrinsicSum Q v k o ∧
          L p q r ∧ L u v r ∧ L p i t ∧ L u k t
       left n ∧ right e ∧ ∀ d h, left d → right h → ¬ SameRow Q d h) := by
  obtain ⟨o,f,M,D,P,w,first,second⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have g := an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  have oo := (g.reversible.toProbeSum.zero g.origin o).1
  have ee := (ac_marks w).1
  have no' : ac_compact Q e o n e o :=
    (hs_opposite_back w (an_swap w en)).mpr ⟨o,ee,.inl ⟨am_refl,am_refl⟩⟩
  obtain ⟨v,ev,_⟩ := (ac_total w e n).1
  have vo := am_star_congr w ((ac_hermitian w).1 no' ev) am_star_zero am_refl
  have eo := (ac_move w am_refl am_refl vo).1 ev
  obtain ⟨y,ey,_⟩ := (ac_total w e e).1
  obtain ⟨p,np,_⟩ := (ac_total w n e).2
  obtain ⟨j,yj,_⟩ := g.inverse y
  have blank (z : X) := (first o z e).mpr (ac_unit w (ap_zero w z)).1
  have endAtZero (z : X) := (second z o e).mpr (ac_unit w (ap_null w g.origin z)).2
  have ax := (first n e o).mpr no'
  have ky := (first e e y).mpr ey
  have ap := (second n e p).mpr np
  have bq := (second e e o).mpr ee
  refine ⟨o,n,en,o,y,p,o,j,o,ax,ky,ap,bq,yj,oo,?_,?_,?_⟩
  · exact ⟨o,o,o,e,e,ax,(first e n o).mpr eo,oo,blank y,blank o,blank j,blank o⟩
  · exact ⟨o,o,o,e,e,bq,bq,oo,endAtZero p,endAtZero o,endAtZero p,endAtZero o⟩
  rintro d h ⟨u,v,k,r,t,du,dv,vk,xr,ur,xt,ut⟩
    ⟨a,b,c,l,m,ha,hb,bc,pl,al,pm,bm⟩ row
  have da := (second d e a).mpr ((ac_move w (am_rev row) am_refl am_refl).2
    ((second h e a).mp ha))
  have db := (second e d b).mpr ((ac_move w am_refl (am_rev row) am_refl).2
    ((second e h b).mp hb))
  exact hs_raw_conflict w first second en ax ky ap bq (j := j) oo
    ⟨d,u,v,k,r,t,a,b,c,l,m,du,dv,vk,xr,ur,xt,ut,da,db,bc,pl,al,pm,bm⟩

#print axioms hs_raw_zero
#print axioms hs_raw_vanish
#print axioms hs_raw_conflict
#print axioms hs_raw_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
