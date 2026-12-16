import ReturnOrderCounting

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {n p q r s : X}

/-- For each scalar base, the least graph containing every representative
    of (zero, unit) and closed under successor with multiplication.
    Its exponent domain is derived below. -/
def rpow_at (Q : X → X → Prop) (e o x a y : X) :=
  Aligned Q e x ∧
    ∀ R : X → X → Prop,
      (∀ b u, SameRow Q b o → SameRow Q u e → R b u) →
      (∀ b c u v, R b u → IntrinsicSum Q b e c → am_mul Q e o x u v → R c v) →
      R a y

theorem rpow_null (ax : Aligned Q e x) (ao : SameRow Q a o) (ye : SameRow Q y e) :
    rpow_at Q e o x a y := ⟨ax,fun _ zero _ => zero a y ao ye⟩

theorem rpow_zero (ax : Aligned Q e x) : rpow_at Q e o x o e :=
  rpow_null ax am_refl am_refl

theorem rpow_succ (h : rpow_at Q e o x a y) (s : IntrinsicSum Q a e b)
    (m : am_mul Q e o x y z) : rpow_at Q e o x b z :=
  ⟨h.1,fun R zero step => step a b y z (h.2 R zero step) s m⟩

theorem rpow_induct (h : rpow_at Q e o x a y) (R : X → X → Prop)
    (zero : ∀ b u, SameRow Q b o → SameRow Q u e → R b u)
    (step : ∀ b c u v, rpow_at Q e o x b u → R b u →
      IntrinsicSum Q b e c → am_mul Q e o x u v → R c v) : R a y :=
  (h.2 (fun b u => rpow_at Q e o x b u ∧ R b u)
    (fun b u bo ue => ⟨rpow_null h.1 bo ue,zero b u bo ue⟩)
    (fun b c u v p s m => ⟨rpow_succ p.1 s m,step b c u v p.1 p.2 s m⟩)).2

theorem rpow_cases (h : rpow_at Q e o x a y) :
    (SameRow Q a o ∧ SameRow Q y e) ∨
      ∃ b u, rpow_at Q e o x b u ∧ IntrinsicSum Q b e a ∧ am_mul Q e o x u y :=
  rpow_induct h (fun a y => (SameRow Q a o ∧ SameRow Q y e) ∨
    ∃ b u, rpow_at Q e o x b u ∧ IntrinsicSum Q b e a ∧ am_mul Q e o x u y)
    (fun _ _ ao ye => .inl ⟨ao,ye⟩) (fun b _ u _ p _ s m => .inr ⟨b,u,p,s,m⟩)

theorem rpow_count (h : rpow_at Q e o x a y) : rc_count Q e o a :=
  h.2 (fun a _ => rc_count Q e o a)
    (fun _ _ ao _ => rc_null ao) (fun _ _ _ _ p s _ => rc_succ p s)

theorem rpow_axis (w : rw_marked Q e o f M D P) (h : rpow_at Q e o x a y) :
    Aligned Q e y :=
  h.2 (fun _ y => Aligned Q e y)
    (fun _ _ _ ye => am_along am_unit (am_rev ye)) (fun _ _ _ _ p _ m => am_closed w m p)

theorem rpow_closed (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (h : rpow_at Q e o x a y) : rc_count Q e o y :=
  h.2 (fun _ y => rc_count Q e o y) (fun _ _ _ ye => rc_move w (rc_one w) (am_rev ye))
    (fun _ _ _ _ p _ m => rc_mul w hx p m)

theorem rpow_base (w : rw_marked Q e o f M D P) (h : rpow_at Q e o x a y)
    (xt : SameRow Q x t) : rpow_at Q e o t a y :=
  h.2 (rpow_at Q e o t) (fun _ _ => rpow_null (am_along h.1 xt))
    (fun _ _ _ _ p s m => rpow_succ p s (am_move w m xt am_refl am_refl))

theorem rpow_move (w : rw_marked Q e o f M D P) (h : rpow_at Q e o x a y)
    (xt : SameRow Q x t) (ab : SameRow Q a b) (yz : SameRow Q y z) :
    rpow_at Q e o t b z := by
  rcases rpow_cases (rpow_base w h xt) with ⟨ao,ye⟩|⟨c,u,p,s,m⟩
  · exact rpow_null (am_along h.1 xt) (am_trans (am_rev ab) ao) (am_trans (am_rev yz) ye)
  exact rpow_succ p ((ag_rows w am_refl am_refl ab).mp s) (am_move w m am_refl am_refl yz)

/-- At zero exponent, a successor derivation would contradict strict
    growth on the generated rows. -/
theorem rpow_zero_iff (w : rw_marked Q e o f M D P) (ax : Aligned Q e x)
    (ao : SameRow Q a o) : rpow_at Q e o x a y ↔ SameRow Q y e := by
  refine ⟨?_,rpow_null ax ao⟩
  intro h
  rcases rpow_cases h with ⟨_,ye⟩|⟨_,_,p,s,_⟩
  · exact ye
  exact (roc_live w (rpow_count p) s ao).elim

theorem rpow_congr (w : rw_marked Q e o f M D P) (h : rpow_at Q e o x a y)
    (j : rpow_at Q e o t b z) (xt : SameRow Q x t) (ab : SameRow Q a b) :
    SameRow Q y z := by
  refine rpow_induct h (fun a y => ∀ b z, rpow_at Q e o t b z →
    SameRow Q a b → SameRow Q y z) ?_ ?_ b z j ab
  · intro a y ao ye b z p r
    exact am_trans ye (am_rev ((rpow_zero_iff w p.1 (am_trans (am_rev r) ao)).mp p))
  intro a c y u p ih s m b z k r
  rcases rpow_cases k with ⟨bo,_⟩|⟨d,v,q,l,n⟩
  · exact (roc_live w (rpow_count p) s (am_trans r bo)).elim
  exact am_congr w m n xt (ih d v q (rc_injective w s l r))

theorem rpow_unique (w : rw_marked Q e o f M D P)
    (h : rpow_at Q e o x a y) (j : rpow_at Q e o x a z) : SameRow Q y z :=
  rpow_congr w h j am_refl am_refl

theorem rpow_total (w : rw_marked Q e o f M D P) (ax : Aligned Q e x)
    (ha : rc_count Q e o a) :
    ∃ y, Aligned Q e y ∧ rpow_at Q e o x a y ∧
      ∀ z, rpow_at Q e o x a z → SameRow Q z y := by
  suffices ∃ y, rpow_at Q e o x a y by
    obtain ⟨y,h⟩ := this
    exact ⟨y,rpow_axis w h,h,fun _ k => rpow_unique w k h⟩
  refine ha (fun b => ∃ u, rpow_at Q e o x b u)
    (fun _ bo => ⟨e,rpow_null ax bo am_refl⟩) ?_
  rintro b c ⟨u,p⟩ s
  obtain ⟨v,m,_⟩ := am_total w ax u
  exact ⟨v,rpow_succ p s m⟩

theorem rpow_domain (w : rw_marked Q e o f M D P) :
    (∃ y, rpow_at Q e o x a y) ↔ Aligned Q e x ∧ rc_count Q e o a := by
  constructor
  · rintro ⟨_,p⟩
    exact ⟨p.1,rpow_count p⟩
  rintro ⟨ax,ha⟩
  obtain ⟨y,_,p,_⟩ := rpow_total w ax ha
  exact ⟨y,p⟩


theorem rpow_step (w : rw_marked Q e o f M D P) (h : rpow_at Q e o x a y)
    (s : IntrinsicSum Q a e b) : rpow_at Q e o x b z ↔ am_mul Q e o x y z := by
  refine ⟨?_,rpow_succ h s⟩
  intro p
  obtain ⟨v,m,_⟩ := am_total w h.1 y
  exact am_move w m am_refl am_refl (rpow_unique w (rpow_succ h s m) p)

theorem rpow_one (w : rw_marked Q e o f M D P) (ax : Aligned Q e x) :
    rpow_at Q e o x e x :=
  rpow_succ (rpow_zero ax) ((an_group w).reversible.zero (ra_origin w) e).1 (am_one_right w ax)

/-- Addition of exponents is multiplication of the corresponding powers. -/
theorem rpow_add (w : rw_marked Q e o f M D P)
    (h : rpow_at Q e o x a p) (j : rpow_at Q e o x b q)
    (s : IntrinsicSum Q a b c) (m : am_mul Q e o p q z) : rpow_at Q e o x c z := by
  refine rpow_induct h (fun a p => ∀ c z, IntrinsicSum Q a b c → am_mul Q e o p q z →
    rpow_at Q e o x c z) ?_ ?_ c z s m
  · intro a p ao pe c z t k
    have bc := (rc_add_zero w ao).mp (an_swap w t)
    exact rpow_move w j am_refl bc (am_rev (am_congr w k am_one_left pe am_refl))
  intro a d p u pa ih step xp c z t uq
  obtain ⟨l,ba⟩ := (an_group w).reversible.total b a
  obtain ⟨v,pq,_⟩ := am_total w (rpow_axis w pa) q
  obtain ⟨r,xv,_⟩ := am_total w h.1 v
  have lc := (rc_add_step w step ba).mp (an_swap w t)
  exact rpow_succ (ih l v (an_swap w ba) pq) lc
    (am_move w xv am_refl am_refl (am_rev (am_assoc w xp pq uq xv)))

theorem rpow_add_iff (w : rw_marked Q e o f M D P)
    (h : rpow_at Q e o x a p) (j : rpow_at Q e o x b q) (s : IntrinsicSum Q a b c) :
    rpow_at Q e o x c z ↔ am_mul Q e o p q z := by
  refine ⟨?_,rpow_add w h j s⟩
  intro k
  obtain ⟨u,m,_⟩ := am_total w (rpow_axis w h) q
  exact am_move w m am_refl am_refl (rpow_unique w (rpow_add w h j s m) k)

/-- Iterating a power multiplies the exponents. -/
theorem rpow_mul (w : rw_marked Q e o f M D P)
    (h : rpow_at Q e o x a p) (j : rpow_at Q e o p b z) (m : am_mul Q e o a b c) :
    rpow_at Q e o x c z := by
  have ra := rc_axis w (rpow_count h)
  refine j.2 (fun b z => ∀ c, am_mul Q e o a b c → rpow_at Q e o x c z) ?_ ?_ c m
  · intro b z bo ze c k
    exact rpow_null h.1 ((rc_mul_zero w ra bo).mp k) ze
  intro b d y z ih step py c ac
  obtain ⟨u,ab,_⟩ := am_total w ra b
  exact rpow_add w h (ih u ab) (an_swap w ((rc_mul_step w step ab).mp ac)) py

theorem rpow_mul_iff (w : rw_marked Q e o f M D P)
    (h : rpow_at Q e o x a p) (hb : rc_count Q e o b) (m : am_mul Q e o a b c) :
    rpow_at Q e o x c z ↔ rpow_at Q e o p b z := by
  refine ⟨?_,fun j => rpow_mul w h j m⟩
  intro k
  obtain ⟨u,_,j,_⟩ := rpow_total w (rpow_axis w h) hb
  exact rpow_move w j am_refl am_refl (rpow_unique w (rpow_mul w h j m) k)


/-- Exponentiation also preserves products of scalar bases. -/
theorem rpow_product (w : rw_marked Q e o f M D P) (xy : am_mul Q e o x y z)
    (h : rpow_at Q e o x a p) (j : rpow_at Q e o y a q) :
    rpow_at Q e o z a r ↔ am_mul Q e o p q r := by
  have az := am_closed w xy j.1
  have build : ∃ p q r, rpow_at Q e o x a p ∧ rpow_at Q e o y a q ∧
      rpow_at Q e o z a r ∧ am_mul Q e o p q r := by
    refine (rpow_count h) (fun a => ∃ p q r, rpow_at Q e o x a p ∧
      rpow_at Q e o y a q ∧ rpow_at Q e o z a r ∧ am_mul Q e o p q r) ?_ ?_
    · intro a ao
      exact ⟨e,e,e,rpow_null h.1 ao am_refl,rpow_null j.1 ao am_refl,
        rpow_null az ao am_refl,am_one_left⟩
    rintro a d ⟨p,q,r,px,qy,rz,pq⟩ step
    obtain ⟨u,xp,_⟩ := am_total w h.1 p
    obtain ⟨v,yq,_⟩ := am_total w j.1 q
    obtain ⟨l,yp,_⟩ := am_total w j.1 p
    obtain ⟨t,yr,_⟩ := am_total w j.1 r
    obtain ⟨s,xt,_⟩ := am_total w h.1 t
    have pv := az_exchange w yp (ah_reverse w (rpow_axis w px) yp) pq yq yr
    exact ⟨u,v,s,rpow_succ px step xp,rpow_succ qy step yq,
      rpow_succ rz step (am_compose w xy yr xt),am_compose w xp pv xt⟩
  obtain ⟨u,v,t,ux,vy,tz,uv⟩ := build
  have pq := am_move w uv (rpow_unique w ux h) (rpow_unique w vy j) am_refl
  exact ⟨fun k => am_move w pq am_refl am_refl (rpow_unique w tz k),
    fun m => rpow_move w tz am_refl am_refl (am_congr w pq m am_refl am_refl)⟩

/-- The returned rows provide the graph, its exact domain and its
    arithmetic laws. Counting bases stay inside the counting domain. -/
theorem rpow_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧
      (∀ x a, (∃ y, rpow_at Q e o x a y) ↔ Aligned Q e x ∧ rc_count Q e o a) ∧
      (∀ x a, Aligned Q e x → rc_count Q e o a →
        ∃ y, Aligned Q e y ∧ rpow_at Q e o x a y ∧
          ∀ z, rpow_at Q e o x a z → SameRow Q z y) ∧
      (∀ x a y, rc_count Q e o x → rpow_at Q e o x a y → rc_count Q e o y) ∧
      (∀ x a y t b z, rpow_at Q e o x a y → SameRow Q x t →
        SameRow Q a b → SameRow Q y z → rpow_at Q e o t b z) ∧
      (∀ x a y, Aligned Q e x → SameRow Q a o →
        (rpow_at Q e o x a y ↔ SameRow Q y e)) ∧
      (∀ x a y b z, rpow_at Q e o x a y → IntrinsicSum Q a e b →
        (rpow_at Q e o x b z ↔ am_mul Q e o x y z)) ∧
      (∀ x a p b q c z, rpow_at Q e o x a p → rpow_at Q e o x b q →
        IntrinsicSum Q a b c → (rpow_at Q e o x c z ↔ am_mul Q e o p q z)) ∧
      (∀ x a p b c z, rpow_at Q e o x a p → rc_count Q e o b →
        am_mul Q e o a b c → (rpow_at Q e o x c z ↔ rpow_at Q e o p b z)) ∧
      ∀ x y z a p q r, am_mul Q e o x y z → rpow_at Q e o x a p →
        rpow_at Q e o y a q → (rpow_at Q e o z a r ↔ am_mul Q e o p q r) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  exact ⟨e,o,f,M,D,P,w,fun _ _ => rpow_domain w,fun _ _ => rpow_total w,
    fun _ _ _ => rpow_closed w,fun _ _ _ _ _ _ => rpow_move w,
    fun _ _ _ => rpow_zero_iff w,fun _ _ _ _ _ => rpow_step w,
    fun _ _ _ _ _ _ _ => rpow_add_iff w,fun _ _ _ _ _ _ => rpow_mul_iff w,
    fun _ _ _ _ _ _ _ => rpow_product w⟩

#print axioms rpow_at
#print axioms rpow_null
#print axioms rpow_zero
#print axioms rpow_succ
#print axioms rpow_induct
#print axioms rpow_cases
#print axioms rpow_count
#print axioms rpow_axis
#print axioms rpow_closed
#print axioms rpow_base
#print axioms rpow_move
#print axioms rpow_zero_iff
#print axioms rpow_congr
#print axioms rpow_unique
#print axioms rpow_total
#print axioms rpow_domain
#print axioms rpow_step
#print axioms rpow_one
#print axioms rpow_add
#print axioms rpow_add_iff
#print axioms rpow_mul
#print axioms rpow_mul_iff
#print axioms rpow_product
#print axioms rpow_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
