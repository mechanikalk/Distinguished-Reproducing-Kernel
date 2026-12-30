import PairedActions

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

/-! ## RHReadingFamily -/
section
variable {X : Type} {Q R S H G A B : X → X → Prop}
variable {x y u v i j k z : X}

theorem views_reverse (h : SameViews Q R) : SameViews R Q :=
  ⟨fun k p => (h.1 k p).symm,fun k p => (h.2 k p).symm⟩

theorem views_transpose (h : SameViews Q R) :
    SameViews (fun a b => Q b a) (fun a b => R b a) :=
  ⟨h.2,h.1⟩

theorem views_find (h : SameViews Q R) (kx : Contact.A Q k x) :
    ∃ i, Contact.A R k i ∧ ∀ t, Q x t ↔ R i t := by
  obtain ⟨i,ki,eq⟩ := (h.1 k (Q x)).mp ⟨x,kx,fun _ => Iff.rfl⟩
  exact ⟨i,ki,fun t => (eq t).symm⟩

theorem views_row (h : SameViews Q R) (x : X) : ∃ i, ∀ t, Q x t ↔ R i t := by
  obtain ⟨i,_,eq⟩ := views_find h (k:=x) (x:=x) (.inl (fun _ => Iff.rfl))
  exact ⟨i,eq⟩

/-- Column coverage recovers equality of named rows. -/
theorem views_equal (h : SameViews Q R) (xy : Contact.Row Q x y) : Contact.Row R x y := by
  intro t
  obtain ⟨a,ta⟩ := views_row (views_transpose (views_reverse h)) t
  exact (ta x).trans ((xy a).trans (ta y).symm)

theorem views_by_columns (cols : ∀ i, ∃ t, ∀ a, R a i ↔ Q a t)
    (kx : Contact.A Q k x) : Contact.A R k x := by
  rcases kx with row|apart
  · refine .inl ?_
    intro i
    obtain ⟨t,it⟩ := cols i
    exact (it x).trans ((row t).trans (it k).symm)
  refine .inr ?_
  rintro ⟨i,ki,xi⟩
  obtain ⟨t,it⟩ := cols i
  exact apart ⟨t,(it k).mp ki,(it x).mp xi⟩

theorem views_axis (h : SameViews Q R) (kx : Contact.A Q k x) : Contact.A R k x :=
  views_by_columns (fun i => views_row (views_transpose (views_reverse h)) i) kx

theorem views_replace (ki : Contact.A Q k i) (ix : Contact.Row Q i x) : Contact.A Q k x := by
  rcases ki with row|apart
  · exact .inl (fun t => (ix t).symm.trans (row t))
  exact .inr (fun ⟨t,kt,xt⟩ => apart ⟨t,kt,(ix t).mpr xt⟩)

theorem views_move (h : SameViews Q R) (xi : ∀ t, Q x t ↔ R i t)
    (kx : Contact.A Q k x) : Contact.A Q k i := by
  obtain ⟨j,kj,xj⟩ := views_find h kx
  exact views_axis (views_reverse h)
    (views_replace kj (x:=i) (fun t => (xj t).symm.trans (xi t)))

/-- Every input and output is covered even with repeated names. -/
theorem views_motion (h : SameViews Q R) :
    Contact.Motion Q (fun x i => ∀ t, Q x t ↔ R i t) := by
  refine ⟨views_row h,?_,?_⟩
  · intro i
    obtain ⟨x,ix⟩ := views_row (views_reverse h) i
    exact ⟨x,fun t => (ix t).symm⟩
  intro x i xi k
  exact ⟨views_move h xi,fun ki => views_axis (views_reverse h)
    (views_move (views_reverse h) (x:=i) (i:=x) (fun t => (xi t).symm) (views_axis h ki))⟩

theorem views_flip_axis (sym : ∀ x y, Q x y → Q y x) :
    Contact.A Q k x ↔ Contact.A (fun a b => Q b a) k x := by
  have go {B : X → X → Prop} (s : ∀ a b, B a b → B b a) (h : Contact.A B k x) :
      Contact.A (fun a b => B b a) k x := by
    rcases h with row|apart
    · exact .inl (fun t => ⟨fun tx => s _ _ ((row t).mp (s _ _ tx)),
        fun tk => s _ _ ((row t).mpr (s _ _ tk))⟩)
    exact .inr (fun ⟨t,tk,tx⟩ => apart ⟨t,s _ _ tk,s _ _ tx⟩)
  exact ⟨go sym,go (B:=fun a b => Q b a) (fun a b => sym b a)⟩

/-- The two motions are computed by matching full rows and full
    columns in opposite orders. Their joint action preserves Q. -/
theorem views_paired (sym : ∀ x y, Q x y → Q y x) (h : SameViews Q R) :
    Contact.Paired Q (fun x i => ∀ t, R x t ↔ Q i t) (fun y j => ∀ t, Q t y ↔ R t j) := by
  have m := views_motion (views_reverse h)
  have n := views_motion (views_transpose h)
  refine ⟨⟨m.1,m.2.1,?_⟩,⟨n.1,n.2.1,?_⟩,?_⟩
  · intro x i xi k
    exact Iff.trans ⟨views_axis h,views_axis (views_reverse h)⟩
      ((m.2.2 xi k).trans ⟨views_axis (views_reverse h),views_axis h⟩)
  · intro y j yj k
    exact (views_flip_axis sym).trans ((n.2.2 yj k).trans (views_flip_axis sym).symm)
  intro x y i j xi yj
  exact (yj x).trans (xi j)

theorem views_build (row : ∀ x, ∃ i, (∀ k, Contact.A Q k x ↔ Contact.A Q k i) ∧
      ∀ t, Q x t ↔ R i t)
    (cols : ∀ i, ∃ t, ∀ a, R a i ↔ Q a t) (k : X) (p : X → Prop) :
    VisibleRows Q k p → VisibleRows R k p := by
  rintro ⟨x,kx,xp⟩
  obtain ⟨i,axis,xi⟩ := row x
  exact ⟨i,views_by_columns cols ((axis k).mp kx),fun t => (xi t).symm.trans (xp t)⟩

/-- Conversely any exact paired action gives a table with these views.
    Its entries are determined by either leg, with no choice of outputs. -/
theorem views_table (sym : ∀ x y, Q x y → Q y x) (m : Contact.Paired Q H G) :
    ∃ R, SameViews Q R ∧
    (∀ x i, H x i → ∀ t, R x t ↔ Q i t) ∧ (∀ y j, G y j → ∀ t, Q t y ↔ R t j) := by
  let R := fun x t => ∃ i, H x i ∧ Q i t
  have col (y j : X) (yj : G y j) (t : X) : Q t y ↔ R t j := by
    obtain ⟨i,ti⟩ := m.1.1 t
    exact ⟨fun ty => ⟨i,ti,(m.2.2 ti yj).mp ty⟩,
      fun ⟨_,ta,aj⟩ => (m.2.2 ta yj).mpr aj⟩
  have row (x i : X) (xi : H x i) (t : X) : R x t ↔ Q i t := by
    obtain ⟨y,yt⟩ := m.2.1.2.1 t
    exact (col y t yt x).symm.trans (m.2.2 xi yt)
  have rc (x : X) : ∃ i, ∀ t, R x t ↔ Q i t := by
    obtain ⟨i,xi⟩ := m.1.1 x
    exact ⟨i,row x i xi⟩
  have cr (i : X) : ∃ x, ∀ t, Q i t ↔ R x t := by
    obtain ⟨x,xi⟩ := m.1.2.1 i
    exact ⟨x,fun t => (row x i xi t).symm⟩
  have cc (y : X) : ∃ j, ∀ t, Q t y ↔ R t j := by
    obtain ⟨j,yj⟩ := m.2.1.1 y
    exact ⟨j,col y j yj⟩
  have rr (j : X) : ∃ y, ∀ t, R t j ↔ Q t y := by
    obtain ⟨y,yj⟩ := m.2.1.2.1 j
    exact ⟨y,fun t => (col y j yj t).symm⟩
  let U := fun a b => Q b a
  let V := fun a b => R b a
  have dir {y j : X} (yj : G y j) (k : X) : Contact.A U k y ↔ Contact.A U k j :=
    (views_flip_axis sym).symm.trans ((m.2.1.2.2 yj k).trans (views_flip_axis sym))
  refine ⟨R,⟨fun k p => ⟨views_build ?_ rr k p,views_build ?_ cc k p⟩,
    fun k p => ⟨views_build (Q:=U) (R:=V) ?_ rc k p,views_build (Q:=V) (R:=U) ?_ cr k p⟩⟩,row,col⟩
  · intro i
    obtain ⟨x,xi⟩ := m.1.2.1 i
    exact ⟨x,fun k => (m.1.2.2 xi k).symm,fun t => (row x i xi t).symm⟩
  · intro x
    obtain ⟨i,xi⟩ := m.1.1 x
    exact ⟨i,fun k => ⟨fun kx => views_by_columns rr ((m.1.2.2 xi k).mp (views_by_columns cc kx)),
      fun ki => views_by_columns rr ((m.1.2.2 xi k).mpr (views_by_columns cc ki))⟩,row x i xi⟩
  · intro y
    obtain ⟨j,yj⟩ := m.2.1.1 y
    exact ⟨j,dir yj,col y j yj⟩
  intro j
  obtain ⟨y,yj⟩ := m.2.1.2.1 j
  have a {k v : X} := @views_by_columns X U V v k rc
  have b {k v : X} := @views_by_columns X V U v k cr
  exact ⟨y,fun k => ⟨fun kj => a ((dir yj k).mpr (b kj)),
    fun ky => a ((dir yj k).mp (b ky))⟩,fun t => (col y j yj t).symm⟩

/-- Return using complete rows and columns alone. The third match
    evaluates R once more on the matched row. This is equivalent
    to using the two legs of one action in opposite directions. -/
theorem views_cross (sym : ∀ x y, Q x y → Q y x) :
    (∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j) ↔
    (∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  constructor
  · rintro ⟨R,h,hit⟩
    refine ⟨_,_,views_paired sym h,?_⟩
    intro A B p i j u v zi xj iu vj
    obtain ⟨S,g,row,col⟩ := views_table sym p
    exact (vj u).mpr (hit S g i j u (row z i zi) (col x j xj) iu)
  rintro ⟨H,G,p,hit⟩
  obtain ⟨R,h,row,col⟩ := views_table sym p
  refine ⟨R,h,?_⟩
  intro S g i j u zi xj iu
  obtain ⟨a,ia⟩ := p.1.1 i
  obtain ⟨v,vj⟩ := p.2.1.2.1 j
  have av := hit _ _ (views_paired sym g) i j a v zi xj ia vj
  exact (col v j vj u).mp ((iu v).mp ((row i a ia v).mpr av))

end

/-! ## RHReachTransport -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b c i j k l p r s t u v x y z : X}
variable {A : X → X → Prop}

/-- Transport a positive test between points already known to have
    identical directions. The only two path outputs used are at
    the seed itself and its endpoint. -/
theorem reach_up (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s) :
    ∃ r, (∀ i, Contact.A Q i t → Contact.A Q i r) ∧ Q y r := by
  rcases (same x).mp (.inl am_refl) with row|off
  · exact ⟨t,fun _ a => a,(row t).mpr xt⟩
  obtain ⟨a,xa,keep⟩ := gap y x s t ys xt (fun ⟨j,yj,xj⟩ => off ⟨j,xj,yj⟩)
  have dir (i : X) := (xa.1 i).symm.trans (same i)
  have ay : ContactPath Q a y a y := by
    rcases xa.2 with ⟨zero,_⟩|⟨z,b,⟨_,u,v,au,_,uv,yv,_⟩,_⟩
    · exact (zero t xt).elim
    have one : SharedContact Q a y a y :=
      ⟨(dir a).mp (.inl am_refl),u,v,au,au,uv,yv,yv⟩
    exact ⟨dir,.inr ⟨a,y,one,one⟩⟩
  obtain ⟨j,tj,aj,_⟩ := keep x x t a a xt xt xa xa
  obtain ⟨r,jr,yr,_⟩ := keep a a j y y aj aj ay ay
  exact ⟨r,fun i it => jr i (tj i it),yr⟩

/-- The return in the other order makes inclusion exact. Both
    tests at the original point agree because they meet there. -/
theorem reach_back (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s) :
    ∃ r, (∀ i, Contact.A Q i t ↔ Contact.A Q i r) ∧ Q y r := by
  obtain ⟨r,tr,yr⟩ := reach_up gap same xt ys
  obtain ⟨v,rv,xv⟩ := reach_up gap (fun i => (same i).symm) yr xt
  have tv := ge_touch (frame_direction.mp (rv t (tr t (.inl am_refl))))
    (sym _ _ xt) (sym _ _ xv)
  exact ⟨r,fun i => ⟨tr i,fun ir =>
    frame_direction.mpr (am_along (frame_direction.mp (rv i ir)) (am_rev tv))⟩,yr⟩

theorem reach_tests (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s)
    (ts : Contact.A Q t s) : ∀ i, Contact.A Q i t ↔ Contact.A Q i s := by
  obtain ⟨r,tr,yr⟩ := reach_back sym gap same xt ys
  have rs := ge_touch (frame_direction.mp ((tr s).mp (local_incidence ts)))
    (sym _ _ ys) (sym _ _ yr)
  intro i
  exact (tr i).trans ⟨fun ir => frame_direction.mpr
    (am_along (frame_direction.mp ir) (am_rev rs)),fun is' => frame_direction.mpr
    (am_along (frame_direction.mp is') rs)⟩

/-- Read a shared comparison backwards through both of its tests. -/
theorem reach_reverse (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y)
    (share : SharedContact Q e f x y) (ef : Contact.A Q e f) :
    ∀ i, Contact.A Q i e ↔ Contact.A Q i f := by
  obtain ⟨_,t,s,et,xt,ts,fs,ys⟩ := share
  exact reach_tests sym gap (reach_tests sym gap same xt ys ts) (sym _ _ et) (sym _ _ fs) ef

/-- A single specified output across disjoint live rows suffices.
    No second step or coverage on arbitrary inputs is assumed. -/
theorem reach_same (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) (xt : Q x t) (ys : Q y s)
    (xy : Contact.A Q x y) : ∀ i, Contact.A Q i x ↔ Contact.A Q i y := by
  rcases xy with row|off
  · exact fun i => ⟨fun p => frame_direction.mpr
      (am_along (frame_direction.mp p) (am_rev row)),fun p => frame_direction.mpr
      (am_along (frame_direction.mp p) row)⟩
  obtain ⟨a,ya,_⟩ := gap x y t s xt ys off
  have ax := local_incidence ((ya.1 x).mp (.inr off))
  rcases ya.2 with ⟨blank,_⟩|⟨b,c,l,r⟩
  · exact (blank s ys).elim
  have bc := reach_reverse sym gap ya.1 r l.1
  have endpt := reach_reverse sym gap bc l ax
  exact fun i => ((ya.1 i).trans (endpt i)).symm

theorem reach_flat (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j := by
  intro x y t s xt ys xy i
  have p := reach_same sym gap xt ys xy i
  exact ⟨fun a => local_incidence (p.mp (local_incidence a)),
    fun a => local_incidence (p.mpr (local_incidence a))⟩

theorem reach_transfer (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i := by
  intro x y t s xt ys xy
  obtain ⟨r,tr,yr⟩ := reach_up gap (reach_same sym gap xt ys xy) xt ys
  exact ⟨r,tr t (.inl am_refl),yr⟩

end

/-! ## RHRecoveryTests -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a k p q s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {A : X → X → Prop}

/-- The two-step coverage of a direction is forced by returning
    the cell and its readings. No change of coordinates is specified. -/
theorem recovery_axis (cells : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)) :
    ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a := by
  obtain ⟨sym,loop,whole⟩ := self_return_iff.mp cells
  have run := ((raw_whole sym loop).mp whole).1
  intro a
  constructor
  · intro ea
    rcases repeat_roots sym loop run a (frame_direction.mp ea) with blank|⟨H,G,u,p,eu,ua⟩
    · exact .inl blank
    exact .inr ⟨H,G,u,repeat_paired.mpr p,eu,ua⟩
  rintro (blank|⟨H,G,u,p,eu,ua⟩)
  · exact .inr (fun ⟨t,_,at'⟩ => blank t at')
  exact (p.1.2.2 ua e).mp ((p.1.2.2 eu e).mp (.inl (fun _ => Iff.rfl)))

/-- At the same two contacts, the local comparison rule actually
    is a perpendicular motion. Its inverse is three forward steps.
    No search for an extension to a global transformation is needed. -/
theorem recovery_motion (cells : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a))
    (ff : Q f f) (step : (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v))
    (point : (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    hs_perp_motion Q (TestAt Q f e) ∧ TestAt Q f e f e ∧
    (∀ x y, TestAt Q f e x y ↔
      ∃ z u, TestAt Q f e y z ∧ TestAt Q f e z u ∧ TestAt Q f e u x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    DirectionTests Q e := by
  obtain ⟨sym,loop,_⟩ := self_return_iff.mp cells
  have roots := recovery_axis cells
  have share := blank_restrict point
  have small := blank_pre share
  obtain ⟨_,o,zero⟩ := blank_start sym loop roots step small
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots step small
  exact ⟨rot,across,blank_inverse sym loop ff roots step small,blank_point zero share,
    blank_recover ⟨sym,loop,roots,f,ff,step,share⟩⟩

/-- Characterize normalized solutions by three comparison laws.
    The relations LocalStep and TestAt are fixed formulas on Q. -/
theorem recovery_tests :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  constructor
  · rintro ⟨loop,K,L,s⟩
    obtain ⟨sym,_,roots,f,ff,step,share⟩ := blank_criterion.mp ⟨loop,K,L,s⟩
    obtain ⟨o,f',M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact ⟨(shear_supply w loop).1,f,ff,step,blank_complete sym loop ff roots step share⟩
  rintro ⟨cells,f,ff,step,point⟩
  exact contact_direction_iff.mp (recovery_motion cells ff step point).2.2.2.2

end

/-! ## RHIncidenceAxis -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e a b k p r s t u v x z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A H G : X → X → Prop}

/-- For the two paths, the entrywise test is exactly the old
    comparison condition. Neither implication uses geometry. -/
theorem incidence_return :
    PathReturn Q e a b ↔ Contact.Paired Q (ContactPath Q e a) (ContactPath Q e b) := by
  constructor
  · rintro ⟨left,right,same⟩
    refine ⟨⟨?_,?_,fun h => h.1⟩,⟨?_,?_,fun h => h.1⟩,fun h k => same _ _ _ _ h k⟩
    · intro x
      obtain ⟨u,_,xu,_⟩ := left x
      exact ⟨u,xu⟩
    · intro x
      obtain ⟨u,_,ux,_⟩ := right x
      exact ⟨u,ux⟩
    · intro x
      obtain ⟨_,v,_,xv⟩ := left x
      exact ⟨v,xv⟩
    intro x
    obtain ⟨_,v,_,vx⟩ := right x
    exact ⟨v,vx⟩
  intro p
  refine ⟨?_,?_,fun _ _ _ _ h k => p.2.2 h k⟩
  · intro x
    obtain ⟨u,xu⟩ := p.1.1 x
    obtain ⟨v,xv⟩ := p.2.1.1 x
    exact ⟨u,v,xu,xv⟩
  intro x
  obtain ⟨u,ux⟩ := p.1.2.1 x
  obtain ⟨v,vx⟩ := p.2.1.2.1 x
  exact ⟨u,v,ux,vx⟩

/-- The direction reconstructed from tests is always contained in (4). -/
theorem incidence_along (h : PathAxis Q e x) : Contact.A Q e x := by
  rcases h with z|⟨a,_,_,ea,ax⟩
  · exact .inr (fun ⟨t,_,xt⟩ => z t xt)
  exact (ax.1 e).mp ((ea.1 e).mp (.inl (fun _ => Iff.rfl)))

/-- The original two-step condition now follows by specializing
    explicit paths. This direction does not assume a solution. -/
theorem incidence_roots (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) :
    ∀ x, Contact.A Q e x ↔ (Origin Q x ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u x) := by
  intro x
  constructor
  · intro ex
    rcases axis x ex with z|⟨a,b,r,ea,ax⟩
    · exact .inl z
    exact .inr ⟨_,_,a,incidence_return.mp r,ea,ax⟩
  rintro (z|⟨H,G,u,p,eu,ux⟩)
  · exact .inr (fun ⟨t,_,xt⟩ => z t xt)
  exact (p.1.2.2 ux e).mp ((p.1.2.2 eu e).mp (.inl (fun _ => Iff.rfl)))

/-- Conversely, the solution supplies both images of the same
    reference. No specific change has to be encoded or chosen. -/
theorem incidence_axis (s : rax_solution Q e K L) (loop : Q e e) :
    ∀ x, Contact.A Q e x ↔ PathAxis Q e x := by
  obtain ⟨cells,_⟩ := recovery_tests.mp ⟨loop,K,L,s⟩
  have sym := (self_return_iff.mp cells).1
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have cover := incidence_identity w
  intro x
  refine ⟨?_,incidence_along⟩
  intro ex
  rcases (recovery_axis cells x).mp ex with z|⟨H,G,a,p,ea,ax⟩
  · exact .inl z
  obtain ⟨b,eb⟩ := p.2.1.1 e
  exact .inr ⟨a,b,incidence_return.mpr (incidence_pair sym cover p ea eb),
    incidence_lift p ea ea (cover e),incidence_lift p ea ax (cover a)⟩

end

/-! ## RHIncidenceMatch -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f a b i j p q r s u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Two uses of a returning path realize any live name on (4).
    A bare name, including a repeated one, suffices. -/
theorem incidence_reach (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (ex : Contact.A Q e x) :
    Origin Q x ∨ ∃ H G, Contact.Paired Q H G ∧ H e x := by
  rcases (incidence_roots axis x).mp ex with z|⟨H,G,u,p,eu,ux⟩
  · exact .inl z
  have q := repeat_paired.mp p
  exact .inr ⟨_,_,repeat_paired.mpr (sc_join q q),u,eu,ux⟩

/-- Coverage follows already from applying the direction test to
    the mark itself. -/
theorem incidence_routes (loop : Q e e) (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) :
    ∀ x, ContactPath Q e e x x := by
  rcases axis e (.inl (fun _ => Iff.rfl)) with z|⟨_,_,r,_⟩
  · exact (z e loop).elim
  intro x
  obtain ⟨_,_,h,_⟩ := r.1 x
  exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl h

/-- Every image of the mark having a local path extends to a pair
    returning the entire table. No global motion is an input. -/
theorem incidence_extend (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) (ea : ContactPath Q e a e a) :
    ∃ b, PathReturn Q e a b := by
  rcases incidence_reach axis ((ea.1 e).mp (.inl (fun _ => Iff.rfl))) with z|⟨H,G,p,hit⟩
  · rcases ea.2 with ⟨zero,_⟩|⟨_,_,⟨_,_,s,_,_,_,h,_⟩,_⟩
    · exact (zero e loop).elim
    exact (z s h).elim
  obtain ⟨b,eb⟩ := p.2.1.1 e
  exact ⟨b,incidence_return.mpr (incidence_pair sym (incidence_routes loop axis) p hit eb)⟩

/-- Coverage and extension have distinct suppliers before and after
    constructing the solution. The same path test applies to both. -/
theorem incidence_compare (all : ∀ i, ContactPath Q e e i i)
    (extend : ∀ a, ContactPath Q e a e a → ∃ b, PathReturn Q e a b) :
    Contact.Match Q x y u v ↔ PathMatch Q e x y u v := by
  constructor
  · intro h a i j ea xi uj
    obtain ⟨_,r⟩ := extend a ea
    exact h _ _ (incidence_return.mp r) i j xi uj
  intro h H G p i j xi uj
  obtain ⟨a,ea⟩ := p.1.1 e
  exact h a i j (incidence_lift p ea ea (all e))
    (incidence_lift p ea xi (all x)) (incidence_lift p ea uj (all u))

/-- Comparison by all paired changes is equivalent to comparison
    by point paths. The proof uses only symmetry and the direction
    test at a diagonal contact, before the local step or point law. -/
theorem incidence_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) :
    Contact.Match Q x y u v ↔ PathMatch Q e x y u v :=
  incidence_compare (incidence_routes loop axis) (fun _ => incidence_extend sym loop axis)

theorem incidence_turn (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) :
    TestAt Q f e x u ↔ PathTurn Q f e x u := by
  constructor
  · exact fun h => ⟨(spin_quiet sym).mp h.1,fun p q pf qe silent =>
      (incidence_match sym loop axis).mp (h.2 p q pf qe ((spin_quiet sym).mpr silent))⟩
  exact fun h => ⟨(spin_quiet sym).mpr h.1,fun p q pf qe silent =>
    (incidence_match sym loop axis).mpr (h.2 p q pf qe ((spin_quiet sym).mp silent))⟩

end

/-! ## RHIncidenceBlank -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j p q r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- One output at e suffices to construct the blank. We do not
    require the perpendicular test to reflect a blank output. -/
theorem incidence_blank (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (ej : PathTurn Q f e e j) : ∃ o, Origin Q o := by
  obtain ⟨o,eo,jo⟩ := step_project total j
  refine ⟨o,?_⟩
  rcases incidence_reach axis eo with z|⟨_,_,p,h⟩
  · exact z
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have a := (p.2.1.2.2 ev e).mp (.inl (fun _ => Iff.rfl))
  exact (ej.1 v a ((jo v a).mpr ((p.2.2 h ev).mp loop))).elim

/-- Direction recovery at the two marks forces the intermediate
    point of a blank evaluation to meet e while missing f. -/
theorem incidence_middle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (other : ∀ x, Contact.A Q f x → PathAxis Q f x)
    (zero : Origin Q o) (step : LocalStep Q e f o r) :
    ∃ w, Q w e ∧ sx_quiet Q f w := by
  obtain ⟨d,_,df,_,a,b,w,_,ea,oa,fb,ab,we,bw,_⟩ := step
  have za : Origin Q a := by
    rcases incidence_reach axis ea with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have et := (p.2.1.2.2 ev e).mp (.inl (fun _ => Iff.rfl))
    exact (zero v ((oa v et).mpr ((p.2.2 h ev).mp loop))).elim
  have zb : Origin Q b := by
    rcases incidence_reach other fb with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,dv⟩ := p.2.1.1 d
    have dt := (p.2.1.2.2 dv d).mp (.inl (fun _ => Iff.rfl))
    exact (za v ((ab v dt).mpr ((p.2.2 h dv).mp (sym _ _ df)))).elim
  exact ⟨w,we,(spin_quiet sym).mpr (fun t ft wt => zb t ((bw t ft).mpr wt))⟩

/-- Blank reflection on the second direction is forced. Neither
    point recognition nor preservation under the step is used. -/
theorem incidence_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (other : ∀ x, Contact.A Q f x → PathAxis Q f x)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j)
    (fx : Contact.A Q f x) (xu : TestAt Q f e x u) (zu : Origin Q u) :
    Origin Q x := by
  obtain ⟨o,zero⟩ := incidence_blank loop axis total ej
  obtain ⟨_,step⟩ := total o
  obtain ⟨w,we,fw⟩ := incidence_middle sym loop axis other zero step
  rcases incidence_reach other fx with z|⟨H,G,p,h⟩
  · exact z
  obtain ⟨i,fi⟩ := p.2.1.1 f
  obtain ⟨v,uv⟩ := p.2.1.1 u
  have q := sc_swap sym (repeat_paired.mp p)
  have vw := (xu.2 f w ff we fw G H (repeat_paired.mpr q) v i uv fi).mpr
    (sym _ _ ((p.2.2 h fi).mp ff))
  exact ((sc_origin q uv).mp zu w vw).elim

end

/-! ## RHIncidenceCriterion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a i j k r s u v x y : X}
variable {K L : X → X → X → Prop}
variable {A : X → X → Prop}

/-- All diagonal contacts of a normalized solution regenerate
    their directions using point paths. -/
theorem incidence_all (s : rax_solution Q e K L) (loop : Q e e) (i : X) (ii : Q i i) :
    ∀ x, Contact.A Q i x ↔ PathAxis Q i x := by
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨units,_⟩ := shear_tables (shear_supply w loop) (.inl (cancel_point s))
  obtain ⟨_,_,r⟩ := (units i).mpr ii
  exact incidence_axis r ii

/-- First-order characterization in the contact relation. All the
    quantifiers on the right range over points. No function or
    relation witness is supplied. Both tests use the same f. -/
theorem incidence_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ (∀ x, Contact.A Q e x ↔ PathAxis Q e x) ∧
    ∃ f, Q f f ∧ (∀ x, Contact.A Q f x ↔ PathAxis Q f x) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  constructor
  · rintro ⟨loop,K,L,s⟩
    obtain ⟨point,sym,_,_,f,ff,total,forward,one,_⟩ :=
      cancel_criterion.mp ⟨loop,K,L,s⟩
    have axis := incidence_axis s loop
    refine ⟨point,sym,loop,axis,f,ff,incidence_all s loop f ff,?_,forward⟩
    intro x
    obtain ⟨u,xu⟩ := total x
    obtain ⟨v,xv⟩ := one x
    exact ⟨u,v,xu,(incidence_turn sym loop (fun i => (axis i).mp)).mp xv⟩
  rintro ⟨point,sym,loop,left,f,ff,right,each,forward⟩
  have axis := fun i => (left i).mp
  have total (x : X) : ∃ u, LocalStep Q e f x u := by
    obtain ⟨u,_,xu,_⟩ := each x
    exact ⟨u,xu⟩
  obtain ⟨_,j,_,ej⟩ := each e
  refine cancel_criterion.mpr ⟨point,sym,loop,incidence_roots axis,
    f,ff,total,forward,?_,fun _ _ => incidence_reflect sym loop ff axis
      (fun i => (right i).mp) total ej⟩
  intro x
  obtain ⟨_,v,_,xv⟩ := each x
  exact ⟨v,(incidence_turn sym loop axis).mpr xv⟩

end

/-! ## RHIncidenceValue -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b m p r s t u v x y z : X}
variable {h : X}
variable {H G : X → X → Prop}

/-- A solved table also extends the local path at a mark on the
    presentation without diagonal contacts. -/
theorem incidence_image (w : rw_marked Q e o f M D P) (ea : ContactPath Q e a e a) :
    ∃ b, PathReturn Q e a b := by
  have ne : ¬ Origin Q e := fun z => am_one_live w ((am_is_zero w).mp z)
  have na : ¬ Origin Q a := by
    intro z
    rcases ea.2 with ⟨zero,_⟩|⟨_,_,⟨_,_,s,_,_,_,h,_⟩,_⟩
    · exact ne zero
    exact z s h
  obtain ⟨_,_,p,hit⟩ := rsl_orbit w ne na (frame_direction.mp
    ((ea.1 e).mp (.inl (fun _ => Iff.rfl))))
  obtain ⟨b,eb⟩ := p.2.1.1 e
  exact ⟨b,incidence_return.mpr
    (incidence_pair w.1 (incidence_identity w) (repeat_paired.mpr p) hit eb)⟩

theorem incidence_read (w : rw_marked Q e o f M D P) :
    Contact.Match Q x y u v ↔ PathMatch Q e x y u v :=
  incidence_compare (incidence_identity w) (fun _ => incidence_image w)

/-- The reference comparison is precisely the intrinsic pairing. -/
theorem incidence_value (w : rw_marked Q e o f M D P) :
    PathValue Q e x y a ↔ ap_value Q e o x y a := by
  constructor
  · rintro ⟨ea,m⟩
    apply (matches_value w (frame_direction.mp ea)).mp
    intro H G p t b et yb
    have eq := ((incidence_read w).mpr m) H G
      (repeat_paired.mpr (am_exact w p)) b t yb et
    exact ⟨fun h => w.1 _ _ (eq.mp (w.1 _ _ h)),fun h => w.1 _ _ (eq.mpr (w.1 _ _ h))⟩
  intro h
  refine ⟨frame_direction.mpr h.1,(incidence_read w).mp ?_⟩
  intro H G p b t yb et
  have eq := (matches_value w h.1).mpr h H G (pmv_of (repeat_paired.mp p)) t b et yb
  exact ⟨fun h => w.1 _ _ (eq.mp (w.1 _ _ h)),fun h => w.1 _ _ (eq.mpr (w.1 _ _ h))⟩

/-- A common reading is transported by the comparison of two cells.
    This equivalence includes silent readings. -/
theorem incidence_cell (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o t x a) :
    PathMatch Q e x t r u ↔ ap_value Q e o u r a := by
  have m := incidence_read (x:=x) (y:=t) (u:=r) (v:=u) w
  have tx := (incidence_value w).mpr h
  have hit := (incidence_read w).mpr tx.2
  constructor
  · intro z
    exact (incidence_value w).mp ⟨tx.1,(incidence_read w).mp
      (raw_chain (raw_flip (m.mpr z)) hit)⟩
  intro ur
  have out := (incidence_value w).mpr ur
  exact m.mp (raw_chain hit (raw_flip ((incidence_read w).mpr out.2)))

/-- Multiplication, including the zero case, needs only two shared
    contacts. Its second argument need not lie on the reference axis. -/
theorem incidence_mul (w : rw_marked Q e o f M D P) :
    PathMul Q e a x y ↔ am_mul Q e o a x y := by
  constructor
  · rintro (⟨za,zy⟩|⟨ea,xy⟩)
    · exact .inl ⟨(am_is_zero w).mp za,(am_is_zero w).mp zy⟩
    obtain ⟨_,r⟩ := incidence_image w ea
    exact am_of (repeat_paired.mp (incidence_return.mp r)) ea xy
  rintro (⟨za,zy⟩|⟨H,G,p,ea,xy⟩)
  · exact .inl ⟨(am_is_zero w).mpr za,(am_is_zero w).mpr zy⟩
  have pair := repeat_paired.mpr (am_exact w p)
  have all := incidence_identity w
  exact .inr ⟨incidence_lift pair ea ea (all e),incidence_lift pair ea xy (all x)⟩

end

/-! ## RHIncidenceSum -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j m p r t u v x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- The common contact of two perpendicular marks is their sum.
    The two agreements hold even before a
    uniqueness test on the corner. -/
theorem incidence_corner (w : rw_marked Q e o f M D P)
    (live : ∃ t, Q g t) (eg : ∀ t, Contact.A Q e t → ¬ Q g t)
    (ge : ∀ t, Contact.A Q g t → ¬ Q e t) (sum : IntrinsicSum Q e g d) :
    Contact.Agree Q e d e ∧ Contact.Agree Q g d g := by
  obtain ⟨t,gt⟩ := live
  have z := ra_origin w
  have p := (an_group w).reversible.toProbeSum
  have go : Same Q e g o := fun t et =>
    ⟨fun h => ((spin_quiet w.1).mpr eg t et h).elim,fun h => (z t h).elim⟩
  have eo : Same Q g e o := fun t gt =>
    ⟨fun h => ((spin_quiet w.1).mpr ge t gt h).elim,fun h => (z t h).elim⟩
  have de := p.compatible (fun h => am_one_live w ((am_is_zero w).mp h)) (fun _ _ => Iff.rfl) go sum (p.zero z e).2
  have dg := p.compatible (fun h => h t gt) eo (fun _ _ => Iff.rfl) sum (p.zero z g).1
  exact ⟨(frame_directional w.1).mpr de,(frame_directional w.1).mpr dg⟩

/-- Two scalar readings in the first slot can be represented
    simultaneously in the second slot of the reference pair. -/
theorem incidence_dual (w : rw_marked Q e o f M D P)
    (ea : Aligned Q e a) (eb : Aligned Q e b) :
    ∃ r, ap_value Q e o e r a ∧ ap_value Q e o f r b := by
  obtain ⟨i,ei,_,ia,_⟩ := am_star_total w ea
  obtain ⟨j,ej,_,jb,_⟩ := am_star_total w eb
  obtain ⟨u,ju,_⟩ := am_total w ej f
  obtain ⟨r,ir⟩ := (an_group w).reversible.toProbeSum.total i u
  obtain ⟨re,rf⟩ := ap_coordinates w ir ju ei
  exact ⟨r,ap_swap w re ia,ap_swap w rf jb⟩

/-- Read the same three cells in two ways. The equality for every
    t determines addition on the whole carrier, including repeated
    names. No addition table is quantified in PathSum. -/
theorem incidence_sum (w : rw_marked Q e o f M D P) :
    PathSum Q e x y z ↔ IntrinsicSum Q x y z := by
  have p := (an_group w).reversible.toProbeSum
  constructor
  · rintro ⟨g,d,gg,eg,ge,_,_,only,reads⟩
    obtain ⟨m,em⟩ := p.total e g
    obtain ⟨me,mg⟩ := incidence_corner w gg eg ge em
    have ed := (ag_rows w am_refl am_refl (only m me mg)).mp em
    obtain ⟨u,xu⟩ := p.total x y
    refine (ag_rows w am_refl am_refl ?_).mp xu
    intro t
    obtain ⟨r,hx,hy,hz⟩ := reads t
    obtain ⟨a,xa,_⟩ := ap_total w x t
    obtain ⟨b,yb,_⟩ := ap_total w y t
    obtain ⟨c,ab⟩ := p.total a b
    have er := (incidence_cell w xa).mp hx
    have gr := (incidence_cell w yb).mp hy
    have dr := ap_add w er gr ed ab
    have uc := ap_add w xa yb xu ab
    have zc : ap_value Q e o z t c := by
      obtain ⟨v,zv,_⟩ := ap_total w z t
      exact ap_compat w zv am_refl am_refl
        (ap_unique w ((incidence_cell w zv).mp hz) dr)
    exact (ap_contact uc).trans (ap_contact zc).symm
  intro xy
  have ff := (ag_classify w f).resolve_left (rsl_nf w)
  have ef := (spin_quiet w.1).mp w.2.2.2.1
  have fe := (spin_quiet w.1).mp (rsl_reverse w (rsl_nf w) w.2.2.2.1)
  obtain ⟨d,ed⟩ := p.total e f
  obtain ⟨de,df⟩ := incidence_corner w ff ef fe ed
  refine ⟨f,d,ff,ef,fe,de,df,fun m me mf =>
    av_separate w ((frame_directional w.1).mp (fun t et => (me t et).trans (de t et).symm))
      ((frame_directional w.1).mp (fun t ft => (mf t ft).trans (df t ft).symm)),?_⟩
  intro t
  obtain ⟨a,xa,_⟩ := ap_total w x t
  obtain ⟨b,yb,_⟩ := ap_total w y t
  obtain ⟨r,er,fr⟩ := incidence_dual w xa.1 yb.1
  obtain ⟨c,ab⟩ := p.total a b
  exact ⟨r,(incidence_cell w xa).mpr er,(incidence_cell w yb).mpr fr,
    (incidence_cell w (ap_add w xa yb xy ab)).mpr (ap_add w er fr ed ab)⟩

end

/-! ## RHIncidenceEquation -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c r s t x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {U V : X → X → Prop}

theorem incidence_cubic (w : rw_marked Q e o f M D P) :
    PathCubic Q e a z ↔ ac_shift Q e o a z :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr (incidence_sum w) (and_congr (incidence_mul w) (incidence_mul w))

theorem incidence_compact (w : rw_marked Q e o f M D P) :
    PathCompact Q e x y z ↔ ac_compact Q e o x y z :=
  exists_congr fun _ => and_congr (incidence_value w) (incidence_cubic w)

theorem incidence_partner (w : rw_marked Q e o f M D P) :
    PathPartner Q e x y z ↔ ac_partner Q e o x y z := by
  have inv (c : X) : (((∀ t, ¬ Q c t) ∧ (∀ t, ¬ Q z t)) ∨ PathMul Q e c z e) ↔
      ac_recip Q e o c z :=
    or_congr (and_congr (am_is_zero w) (am_is_zero w)) (incidence_mul w)
  constructor
  · rintro ⟨r,a,b,c,blank,val,ab,bc,cz⟩
    have neg := (ag_rows w am_refl am_refl ((am_is_zero w).mp blank)).mp
      ((incidence_sum w).mp ab)
    exact ⟨a,b,c,(incidence_value w).mp val,neg,(incidence_cubic w).mp bc,(inv c).mp cz⟩
  rintro ⟨a,b,c,val,ab,bc,cz⟩
  exact ⟨o,a,b,c,ra_origin w,(incidence_value w).mpr val,(incidence_sum w).mpr ab,
    (incidence_cubic w).mpr bc,(inv c).mpr cz⟩

/-- At any admissible mark the point formulas themselves are a
    solution. The old observation rule accepts exactly those graphs,
    including the partner's blank at a pole. -/
theorem incidence_equation (s : rax_solution Q e K L) :
    rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
    (∀ U V, Concise.ContactInput.observe Q e U V ↔
      (∀ x y z, U x y z ↔ PathCompact Q e x y z) ∧
      (∀ x y z, V x y z ↔ PathPartner Q e x y z)) ∧
    (∀ x y z, K x y z ↔ PathCompact Q e x y z) ∧
    (∀ x y z, L x y z ↔ PathPartner Q e x y z) := by
  obtain ⟨o,f,M,D,P,w,first,second⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,
    fun _ _ _ => incidence_compact w,fun _ _ _ => incidence_partner w⟩),?_,
    fun x y z => (first x y z).trans (incidence_compact w).symm,
    fun x y z => (second x y z).trans (incidence_partner w).symm⟩
  intro U V
  apply ((rax_literal w).trans (rax_formula w)).trans
  exact and_congr
    ⟨fun h x y z => (h x y z).trans (incidence_compact w).symm,
      fun h x y z => (h x y z).trans (incidence_compact w)⟩
    ⟨fun h x y z => (h x y z).trans (incidence_partner w).symm,
      fun h x y z => (h x y z).trans (incidence_partner w)⟩

end

/-! ## RHInwardBlank -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b i j k m p q s t x y z : X}
variable {g h : X}
variable {A H G : X → X → Prop}

/-- A comparison with a blank is enough. When k is live, every
    name in its direction which reads as blank at k is blank. -/
theorem inward_visible (w : rw_marked Q e o f M D P)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :
    ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i := by
  intro k x t z kt kx zero m i xi
  have nk : ¬ Origin Q k := fun h => h t kt
  obtain ⟨_,_,p,h⟩ := rsl_orbit w nk (fun z => z i xi) (frame_direction.mp kx)
  apply cancel_diagonal w.1 zero point x xi
  apply (spin_quiet w.1).mpr
  intro j xj hit
  have jk := ((repeat_paired.mpr p).1.2.2 h j).mpr (local_incidence xj)
  obtain ⟨_,_,q,g⟩ := rsl_orbit w nk (fun z => z x (w.1 _ _ hit))
    (frame_direction.mp (local_incidence jk))
  exact zero j (w.1 _ _ (((incidence_read w).mpr m _ _ (repeat_paired.mpr q) j j g g).mp
    (w.1 _ _ hit)))

/-- Recognition of arbitrary points follows from the diagonal case
    of blank detection. No field or recovered geometry occurs here. -/
theorem inward_point (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  apply (self_point_iff zero).mpr
  intro k silent t kt
  refine detect k k t o kt (.inl (fun _ => Iff.rfl)) zero ?_ t kt
  intro a i j _ ki _
  exact ⟨fun h => (silent i ((ki.1 k).mp (.inl (fun _ => Iff.rfl))) (sym _ _ h)).elim,
    fun h => (zero j (sym _ _ h)).elim⟩

/-- For any self-contacting point, an unreachable live name in its
    direction would give the same comparison as a blank. -/
theorem inward_access (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (zero : Origin Q o) (ff : Q f f)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) :
    ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft live miss
  apply live
  apply detect f t f o ff ft zero
  apply (incidence_match sym loop axis).mp
  intro H G h i j fi _
  refine ⟨?_,fun hit => (zero j (sym _ _ hit)).elim⟩
  intro it
  have p := repeat_paired.mp h
  obtain ⟨b,bt⟩ := p.2.1.2.1 t
  have bf := (p.2.1.2.2 bt f).mpr (frame_direction.mp ft)
  have fb := ge_touch bf ff (sym _ _ ((p.2.2 fi bt).mpr it))
  obtain ⟨g,fg⟩ := p.2.1.1 f
  obtain ⟨_,s,sat⟩ := ge_saturate (sc_swap sym p)
  exact (miss ⟨_,_,s,sat _ _ _ fg (rw_pair_congr (sc_swap sym p) fg bt fb)⟩).elim

end

/-! ## RHInwardEvery -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b c d i j k l m n p q r t u v x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- No initial return of the particular comparison is needed.
    Use inward reachability at its image i of the reference.
    The return used there is already reversible by inward_return. -/
theorem inward_every (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → ReachesUnit Q e x) :
    SendsContacts Q e a b ↔ PathReturn Q e a b := by
  refine ⟨?_,fun r => ⟨r.1,fun x y u v h k => (r.2.2 x y u v h k).mp⟩⟩
  intro p
  obtain ⟨i,v,ei,ev⟩ := p.1 e
  rcases axis i ((ei.1 e).mp (.inl (fun _ => Iff.rfl))) with z|⟨c,d,j,q,ij,je⟩
  · exact (z v (p.2 _ _ _ _ ei ev loop)).elim
  have m := inward_send p
  have n := inward_chain (inward_send q) (inward_send q)
  have fixed := inward_both sym loop (b:=a) m.1 (inward_chain m n) ⟨i,ei,j,ij,je⟩
  have r := repeat_paired.mp (incidence_return.mp (inward_return sym loop axis q je))
  have rev := rb_shift_back (sc_join r r)
  obtain ⟨u,eu⟩ := n.1 e
  obtain ⟨x,ux⟩ := m.1 u
  obtain ⟨y,xy⟩ := n.1 x
  have xe := rw_pair_congr rev xy eu (am_rev (fixed.1 ⟨x,ux,xy⟩))
  exact inward_return sym loop axis p (inward_name ux xe)

/-- Turn two applications around. The direction test is not
    needed once the forward comparison has been made reversible. -/
theorem inward_reverse (sym : ∀ x y, Q x y → Q y x)
    (r : PathReturn Q e a b) (xu : ContactPath Q e a x u)
    (uy : ContactPath Q e a u y) :
    ∃ c d, PathReturn Q e c d ∧ ContactPath Q e c y u ∧ ContactPath Q e c u x := by
  have p := repeat_paired.mpr (rb_shift_back (repeat_paired.mp (incidence_return.mp r)))
  obtain ⟨c,ec⟩ := p.1.1 e
  obtain ⟨d,ed⟩ := p.2.1.1 e
  have routes (t : X) : ContactPath Q e e t t := by
    obtain ⟨_,_,h,_⟩ := r.1 t
    exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl h
  exact ⟨c,d,incidence_return.mpr (incidence_pair sym routes p ec ed),
    incidence_lift p ec uy (routes y),incidence_lift p ec xu (routes u)⟩

/-- An entire direction can be checked by asking for a return
    to one point, with only forward preservation of contacts. -/
theorem inward_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) ↔
    (∀ x, Contact.A Q e x → PathAxis Q e x) := by
  constructor
  · intro axis x ex
    rcases axis x ex with z|⟨a,b,u,p,xu,ue⟩
    · exact .inl z
    have r := (inward_every sym loop axis).mp p
    have h := repeat_paired.mpr (rb_shift_back (repeat_paired.mp (incidence_return.mp r)))
    obtain ⟨v,ev⟩ := h.2.1.1 e
    have routes (t : X) : ContactPath Q e e t t := by
      obtain ⟨_,_,g,_⟩ := r.1 t
      exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl g
    exact .inr ⟨u,v,incidence_return.mpr (incidence_pair sym routes h ue ev),
      incidence_lift h ue ue (routes e),incidence_lift h ue xu (routes u)⟩
  intro axis x ex
  rcases axis x ex with z|⟨a,b,p,eu,ux⟩
  · exact .inl z
  obtain ⟨_,_,r,xu,ue⟩ := inward_reverse sym p eu ux
  exact .inr ⟨_,_,a,⟨r.1,fun i j k l h t => (r.2.2 i j k l h t).mp⟩,xu,ue⟩

end

/-! ## RHInwardReflect -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k p r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- In the diagram at the blank, the two projections are both
    blank. The second follows from visibility, without testing a
    second direction for two-step returns. -/
theorem inward_middle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i)
    (zero : Origin Q o) (step : LocalStep Q e f o r) :
    ∃ w, Q w e ∧ sx_quiet Q f w := by
  obtain ⟨d,_,df,_,a,b,w,_,ea,oa,fb,ab,we,bw,_⟩ := step
  have za : Origin Q a := by
    rcases incidence_reach axis ea with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have et := (p.2.1.2.2 ev e).mp (.inl (fun _ => Iff.rfl))
    exact (zero v ((oa v et).mpr ((p.2.2 h ev).mp loop))).elim
  have reach := inward_access sym loop axis zero ff detect
  have zb := blank_axis_zero sym reach df fb ((spin_quiet sym).mpr
    (fun t dt bt => za t ((ab t dt).mpr bt)))
  exact ⟨w,we,(spin_quiet sym).mpr (fun t ft wt => zb t ((bw t ft).mpr wt))⟩

/-- Read the perpendicular test against the single contact from
    the blank diagram. A blank output then detects a blank input. -/
theorem inward_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j)
    (fx : Contact.A Q f x) (xu : TestAt Q f e x u) (zu : Origin Q u) :
    Origin Q x := by
  obtain ⟨o,zero⟩ := incidence_blank loop axis total ej
  obtain ⟨_,step⟩ := total o
  obtain ⟨w,we,fw⟩ := inward_middle sym loop ff axis detect zero step
  apply detect f x f u ff fx zu
  apply (incidence_match sym loop axis).mp
  intro H G p i j fi _
  obtain ⟨v,uv⟩ := p.1.1 u
  have z := (sc_origin (repeat_paired.mp p) uv).mp zu
  have test := xu.2 f w ff we fw H G p v i uv fi
  exact ⟨fun ix => (z w (test.mpr ix)).elim,fun ju => (zu j (sym _ _ ju)).elim⟩

end

/-! ## RHInwardCriterion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a i j k s t u v x y : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A : X → X → Prop}

/-- Recover the solution from forward comparisons. Blank detection
    supplies point recognition and the missing reflection on f. -/
theorem inward_solve (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) ∧
    (∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    Q e e ∧ ∃ K L, rax_solution Q e K L := by
  obtain ⟨sym,loop,back,detect,f,ff,each,forward⟩ := h
  have axis := (inward_axis sym loop).mp back
  have total (x : X) : ∃ u, LocalStep Q e f x u := by
    obtain ⟨u,_,xu,_⟩ := each x
    exact ⟨u,xu⟩
  obtain ⟨_,j,_,ej⟩ := each e
  obtain ⟨_,zero⟩ := incidence_blank loop axis total ej
  refine cancel_criterion.mpr ⟨inward_point sym zero detect,sym,loop,incidence_roots axis,
    f,ff,total,forward,?_,fun _ _ => inward_reflect sym loop ff axis detect total ej⟩
  intro x
  obtain ⟨_,v,_,xv⟩ := each x
  exact ⟨v,(incidence_turn sym loop axis).mpr xv⟩

/-- Exactly one unit direction needs a two-step test. The
    perpendicular output is tested locally at the same f used in
    the displacement. Its global motion laws are conclusions. -/
theorem inward_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) ∧
    (∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  refine ⟨?_,inward_solve⟩
  rintro ⟨loop,K,L,s⟩
  obtain ⟨point,sym,_,axis,f,ff,_,each,forward⟩ := incidence_criterion.mp ⟨loop,K,L,s⟩
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact ⟨sym,loop,(inward_axis sym loop).mpr (fun _ => (axis _).mp),
    inward_visible w point,f,ff,each,forward⟩

end

/-! ## RHRereadCell -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b c k p q r t u v w x y : X}
variable {h : X}
variable {A B H G : X → X → Prop}

/-- An image can be renamed by any identical row. -/
theorem reread_names (p : Contact.Paired Q H G) :
    Contact.Paired Q (fun x v => ∃ u, H x u ∧ Contact.Row Q u v) G := by
  refine ⟨⟨?_,?_,?_⟩,p.2.1,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := p.1.1 x
    exact ⟨u,u,xu,am_refl⟩
  · intro u
    obtain ⟨x,xu⟩ := p.1.2.1 u
    exact ⟨x,u,xu,am_refl⟩
  · rintro x v ⟨u,xu,uv⟩ k
    refine (p.1.2.2 xu k).trans ⟨?_,?_⟩
    · exact fun a => frame_direction.mpr (am_along (frame_direction.mp a) uv)
    exact fun a => frame_direction.mpr (am_along (frame_direction.mp a) (am_rev uv))
  rintro x y w v ⟨u,xu,uw⟩ yv
  exact (p.2.2 xu yv).trans (uw v)

/-- Total readings determine the action on every row from the
    image of the reference alone. -/
theorem reread_pin (total : ∀ x y, ∃ a, RawRead Q e x y a)
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (ea : H e a) (eb : A e b) (ab : Contact.Row Q a b)
    (xu : H x u) (xv : A x v) : Contact.Row Q u v := by
  intro t
  obtain ⟨c,read⟩ := total x t
  exact (read.2.1 H G p u a xu ea).trans
    ((ab c).trans (read.2.1 A B q v b xv eb).symm)

/-- Comparing two cells amounts to equality of every returned value. -/
theorem reread_equal (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    Contact.Match Q x y u v ↔ ∀ a, RawRead Q e x y a ↔ RawRead Q e u v a := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  constructor
  · intro h a
    exact ⟨fun r => raw_of_match sym ee run r.1 (raw_chain (raw_flip h) r.2.1),
      fun r => raw_of_match sym ee run r.1 (raw_chain h r.2.1)⟩
  intro h
  obtain ⟨a,r⟩ := total x y
  exact raw_chain r.2.1 (raw_flip ((h a).mp r).2.1)

end

/-! ## RHRereadInvariant -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b c d i j l m p q s t u v x y : X}
variable {h : X}
variable {A B H G : X → X → Prop}

/-- Preserving all comparisons under every paired change is exactly
    commutation on rows. No assumption on Q is needed. -/
theorem reread_invariant :
    hs_pair_order Q ↔ (∀ H G, Contact.Paired Q H G → ∀ x y u v, H x u → G y v → Contact.Match Q x y u v) := by
  constructor
  · intro comm H G p x y u v xu yv A B q i j xi uj
    obtain ⟨l,il⟩ := p.1.1 i
    have row := comm (repeat_paired.mp p) (repeat_paired.mp q) xu uj xi il
    exact (p.2.2 il yv).trans (row v).symm
  intro inv H G A B x u j i l p q xu uj xi il t
  obtain ⟨s,st⟩ := p.2.1.2.1 t
  have m := inv H G (repeat_paired.mpr p) x s u t xu st
  exact (m A B (repeat_paired.mpr q) i j xi uj).symm.trans (p.2.2 il st)

/-- Equality in the unit row propagates to the full comparison
    table. Only the original cell-return equation is used. -/
theorem reread_order (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    ((∀ H G, Contact.Paired Q H G → ∀ y u v a, H e u → G y v →
      (RawRead Q e e y a ↔ RawRead Q e u v a)) ↔ hs_pair_order Q) ∧
    (hs_pair_order Q ↔ (∀ H G, Contact.Paired Q H G → ∀ x y u v a, H x u → G y v →
      (RawRead Q e x y a ↔ RawRead Q e u v a))) := by
  have full : hs_pair_order Q → (∀ H G, Contact.Paired Q H G → ∀ x y u v a, H x u → G y v →
      (RawRead Q e x y a ↔ RawRead Q e u v a)) := by
    intro comm H G p x y u v a xu yv
    exact (reread_equal cells).mp (reread_invariant.mp comm H G p x y u v xu yv) a
  have restrict : (∀ H G, Contact.Paired Q H G → ∀ x y u v a, H x u → G y v →
      (RawRead Q e x y a ↔ RawRead Q e u v a)) → (∀ H G, Contact.Paired Q H G → ∀ y u v a, H e u → G y v →
      (RawRead Q e e y a ↔ RawRead Q e u v a)) :=
    fun h H G p y u v a => h H G p e y u v a
  have base : (∀ H G, Contact.Paired Q H G → ∀ y u v a, H e u → G y v →
      (RawRead Q e e y a ↔ RawRead Q e u v a)) → hs_pair_order Q := by
    intro pin H G A B x a b c d p q xa ab xc cd
    obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
    have total := ((raw_whole sym ee).mp whole).2
    obtain ⟨u,eu⟩ := p.1.1 e
    obtain ⟨v,uv⟩ := q.1.1 u
    obtain ⟨i,ei⟩ := q.1.1 e
    obtain ⟨j,ij⟩ := p.1.1 i
    have same : Contact.Row Q v j := by
      intro t
      obtain ⟨s,st⟩ := p.2.1.2.1 t
      have m := (reread_equal (x:=e) (y:=s) (u:=u) (v:=t) cells).mpr
        (fun a => pin H G (repeat_paired.mpr p) s u t a eu st)
      exact (m A B (repeat_paired.mpr q) i v ei uv).symm.trans (p.2.2 ij st)
    exact reread_pin total (repeat_paired.mpr (sc_join p q)) (repeat_paired.mpr (sc_join q p))
      ⟨u,eu,uv⟩ ⟨i,ei,ij⟩ same ⟨a,xa,ab⟩ ⟨c,xc,cd⟩
  exact ⟨⟨base,fun comm => restrict (full comm)⟩,⟨full,fun h => base (restrict h)⟩⟩

end

/-! ## RHRereadOrbit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j k l m p q r s t u v x y z : X}
variable {g h : X}
variable {A H G : X → X → Prop}

/-- A local symmetry of missing contacts, only at columns touching
    the reference. It initially gives only a negative result. -/
theorem reread_missing (sym : ∀ x y, Q x y → Q y x)
    (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)
    (et : Q e t) (kt : Q k t) (xi : Q x i) (kx : Contact.A Q k x) :
    ¬ (∀ j, Contact.A Q t j → ¬ Q x j) :=
  fun m => quiet t x i et xi m k (local_incidence kx) (sym _ _ kt)

/-- A contact shared with the reference rules out the absence of a
    paired comparison. Two applications of reciprocity suffice. -/
theorem reread_shared (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (run : Contact.Reproduce Q e) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)
    (kt : Q k t) (et : Q e t) (xi : Q x i) (kx : Contact.A Q k x) :
    ¬ ¬ (∃ H G, Contact.Paired Q H G ∧ H k x) := by
  intro none
  apply reread_missing sym quiet et kt xi kx
  intro j tj xj
  apply reread_missing sym quiet ee (sym _ _ et) (sym _ _ xj) tj
  intro b eb jb
  rcases contact_reach sym ee run (frame_direction.mp eb) with blank|⟨H,G,p,h⟩
  · exact blank j (sym _ _ jb)
  have q := repeat_paired.mpr p
  obtain ⟨u,ku⟩ := q.1.1 k
  have row := incidence_pin sym q h am_refl ku
    (show SharedContact Q e b k x from ⟨kx,t,j,et,kt,tj,sym _ _ jb,xj⟩)
  exact none ⟨_,_,reread_names q,u,ku,row⟩

theorem reread_dense (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (run : Contact.Reproduce Q e) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)
    (kt : Q k t) (xi : Q x i) (kx : Contact.A Q k x) :
    ¬ ¬ (∃ H G, Contact.Paired Q H G ∧ H k x) := by
  intro none
  have ek : Contact.A Q e k := .inr (by
    rintro ⟨j,ej,kj⟩
    exact reread_shared sym ee run quiet kj ej xi kx none)
  rcases contact_reach sym ee run (frame_direction.mp ek) with z|⟨_,_,p,h⟩
  · exact z t kt
  have ex := local_incidence (((repeat_paired.mpr p).1.2.2 h x).mpr (local_incidence kx))
  rcases contact_reach sym ee run (frame_direction.mp ex) with z|⟨_,_,q,g⟩
  · exact z i xi
  exact none ⟨_,_,repeat_paired.mpr (sc_join (rb_shift_back p) q),e,h,g⟩

/-- The report for a single cell gives a constructive case split.
    A blank contradicts density. A detected comparison supplies an
    actual witness. No stability principle for existence is needed. -/
theorem reread_orbit (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) :
    ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  intro k x t s kt xs kx
  obtain ⟨a,r⟩ := total k s
  rcases r.2.2 with blank|⟨H,G,i,p,ki,is'⟩
  · apply False.elim
    apply reread_dense sym ee run quiet kt xs kx
    rintro ⟨H,G,p,kx'⟩
    obtain ⟨j,ej⟩ := p.1.1 e
    exact blank j (sym _ _ ((r.2.1 H G p x j kx' ej).mp xs))
  have dir := (p.1.2.2 ki x).mp (local_incidence kx)
  have row := ge_touch (frame_direction.mp dir) xs is'
  exact ⟨_,_,reread_names p,i,ki,am_rev row⟩

theorem reread_columns (orbit : ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x) :
    ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r := by
  intro x y t s xt ys gap
  obtain ⟨_,_,p,xy⟩ := orbit x y t s xt ys (.inr gap)
  obtain ⟨r,tr⟩ := p.2.1.1 t
  exact ⟨r,(p.2.2 xy tr).mp xt,fun l => (p.2.1.2.2 tr l).mp⟩

end

/-! ## RHRereadSquare -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j p q s t u v x y z : X}
variable {g h : X}
variable {A B H G : X → X → Prop}

theorem reread_second (sym : ∀ x y, Q x y → Q y x)
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (first : ∀ x u v, H x u → A x v → Contact.Row Q u v)
    (xu : G x u) (xv : B x v) : Contact.Row Q u v := by
  intro t
  obtain ⟨s,st⟩ := p.1.2.1 t
  obtain ⟨j,sj⟩ := q.1.1 s
  have row := first s t j st sj
  have eq := ((p.2.2 st xu).symm.trans (q.2.2 sj xv)).trans (row v).symm
  exact ⟨fun h => sym _ _ (eq.mp (sym _ _ h)),fun h => sym _ _ (eq.mpr (sym _ _ h))⟩

theorem reread_saturate (sym : ∀ x y, Q x y → Q y x) (p : Contact.Paired Q H G) :
    Contact.Paired Q (fun x v => ∃ u, H x u ∧ Contact.Row Q u v)
      (fun x v => ∃ u, G x u ∧ Contact.Row Q u v) :=
  repeat_paired.mpr (sc_swap sym (repeat_paired.mp
    (reread_names (repeat_paired.mpr (sc_swap sym (repeat_paired.mp (reread_names p)))))))

/-- The original return equation supplies a square root for a change
    of the ENTIRE comparison, in both slots at once. Every actual
    image is reached, and every two-step image has the required row. -/
theorem reread_square (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    ∀ H G, Contact.Paired Q H G → ∃ A B, Contact.Paired Q A B ∧
      (∀ x u, H x u → ∃ y, A x y ∧ A y u) ∧
      (∀ x u, G x u → ∃ y, B x y ∧ B y u) ∧
      (∀ x y z u, A x y → A y z → H x u → Contact.Row Q z u) ∧
      (∀ x y z u, B x y → B y z → G x u → Contact.Row Q z u) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  intro H G p
  obtain ⟨a,ea⟩ := p.1.1 e
  obtain ⟨b,eb⟩ := p.2.1.1 e
  have live := (p.2.2 ea eb).mp ee
  have dir := (p.1.2.2 ea e).mp (.inl am_refl)
  rcases (recovery_axis cells a).mp dir with z|⟨A,B,i,q,ei,ia⟩
  · exact (z b live).elim
  have s := reread_saturate sym q
  have twice := repeat_paired.mpr (sc_join (repeat_paired.mp s) (repeat_paired.mp s))
  have hit : ∃ t, (∃ u, A e u ∧ Contact.Row Q u t) ∧ (∃ v, A t v ∧ Contact.Row Q v a) :=
    ⟨i,⟨i,ei,am_refl⟩,a,ia,am_refl⟩
  have first := fun x u v h g => reread_pin (x:=x) (u:=u) (v:=v) total twice p hit ea am_refl h g
  have second := fun x u v h g => reread_second (x:=x) (u:=u) (v:=v) sym twice p first h g
  refine ⟨_,_,s,?_,?_,fun x y z u xy yz xu => first x z u ⟨y,xy,yz⟩ xu,
    fun x y z u xy yz xu => second x z u ⟨y,xy,yz⟩ xu⟩
  · intro x u xu
    obtain ⟨y,xy⟩ := q.1.1 x
    obtain ⟨z,yz⟩ := q.1.1 y
    exact ⟨y,⟨y,xy,am_refl⟩,z,yz,first x z u
      ⟨y,⟨y,xy,am_refl⟩,z,yz,am_refl⟩ xu⟩
  intro x u xu
  obtain ⟨y,xy⟩ := q.2.1.1 x
  obtain ⟨z,yz⟩ := q.2.1.1 y
  exact ⟨y,⟨y,xy,am_refl⟩,z,yz,second x z u
    ⟨y,⟨y,xy,am_refl⟩,z,yz,am_refl⟩ xu⟩

end

/-! ## RHRereadTranspose -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e a b c d i j p q r s t u v w x y z : X}
variable {h : X}
variable {A B H G : X → X → Prop}

/-- The first row determines a scalar x. Apply the change taking e
    to y to find the reading of the same row at y. -/
theorem reread_value (sym : ∀ x y, Q x y → Q y x)
    (ee : Q e e) (run : Contact.Reproduce Q e)
    (ax : RawRead Q e a e x) (p : Contact.Paired Q H G)
    (ey : H e y) (xz : H x z) : RawRead Q e a y z :=
  raw_of_match sym ee run ((p.1.2.2 xz e).mp ax.1)
    (raw_second ax.2.1 (rb_shift_back (sc_swap sym (repeat_paired.mp p))) ey xz)

theorem reread_rename (sym : ∀ x y, Q x y → Q y x)
    (ee : Q e e) (run : Contact.Reproduce Q e)
    (r : RawRead Q e a y z) (zw : Contact.Row Q z w) : RawRead Q e a y w :=
  raw_of_match sym ee run (frame_direction.mpr (am_along (frame_direction.mp r.1) zw))
    (fun H G p i j ai ej => (r.2.1 H G p i j ai ej).trans (rw_column sym zw))

theorem reread_null (sym : ∀ x y, Q x y → Q y x)
    (zy : Origin Q y) (zz : Origin Q z) : RawRead Q e a y z :=
  ⟨.inr (fun ⟨t,_,zt⟩ => zz t zt),fun _ _ _ i j _ _ =>
    ⟨fun h => (zy i (sym _ _ h)).elim,fun h => (zz j (sym _ _ h)).elim⟩,.inl zz⟩

theorem reread_switch (sym : ∀ x y, Q x y → Q y x)
    (ee : Q e e) (run : Contact.Reproduce Q e)
    (comm : hs_pair_order Q)
    (ax : RawRead Q e a e x) (by' : RawRead Q e b e y)
    (r : RawRead Q e a y z) : RawRead Q e b x z := by
  rcases contact_reach sym ee run (frame_direction.mp by'.1) with zy|⟨H,G,p,ey⟩
  · have zz : Origin Q z := by
      rcases r.2.2 with zero|⟨_,_,i,_,_,iy⟩
      · exact zero
      exact (zy i (sym _ _ iy)).elim
    rcases contact_reach sym ee run (frame_direction.mp ax.1) with zx|⟨_,_,q,ex⟩
    · exact reread_null sym zx zz
    obtain ⟨v,yv⟩ := q.1.1 y
    have zv := (sc_origin q yv).mp zy
    exact reread_rename sym ee run (reread_value sym ee run by' (repeat_paired.mpr q) ex yv)
      (fun t => ⟨fun vt => (zv t vt).elim,fun zt => (zz t zt).elim⟩)
  obtain ⟨v,xv⟩ := p.1.1 x
  have vz := raw_unique sym ee run (reread_value sym ee run ax (repeat_paired.mpr p) ey xv) r
  rcases contact_reach sym ee run (frame_direction.mp ax.1) with zx|⟨_,_,q,ex⟩
  · have zv := (sc_origin p xv).mp zx
    exact reread_null sym zx (fun t zt => zv t ((vz t).mpr zt))
  obtain ⟨u,yu⟩ := q.1.1 y
  have uv := comm p q ey yu ex xv
  exact reread_rename sym ee run (reread_value sym ee run by' (repeat_paired.mpr q) ex yu)
    (fun t => (uv t).trans (vz t))

/-- A comparison of four readings at one unit tests all paired
    actions simultaneously. No transformation is selected. -/
theorem reread_transpose (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ↔ hs_pair_order Q := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  constructor
  · intro cross H G A B x a b c d p q xa ab xc cd
    obtain ⟨u,eu⟩ := p.1.1 e
    obtain ⟨i,ei⟩ := q.1.1 e
    obtain ⟨v,uv⟩ := q.1.1 u
    obtain ⟨j,ij⟩ := p.1.1 i
    obtain ⟨s,_,su,_⟩ := raw_involution sym ee run
      (((repeat_paired.mpr p).1.2.2 eu e).mp (.inl am_refl))
    obtain ⟨t,_,ti,_⟩ := raw_involution sym ee run
      (((repeat_paired.mpr q).1.2.2 ei e).mp (.inl am_refl))
    have read := reread_value sym ee run su (repeat_paired.mpr q) ei uv
    have vj := raw_unique sym ee run ((cross s t u i v su ti).mp read)
      (reread_value sym ee run ti (repeat_paired.mpr p) eu ij)
    exact reread_pin total (repeat_paired.mpr (sc_join p q)) (repeat_paired.mpr (sc_join q p))
      ⟨u,eu,uv⟩ ⟨i,ei,ij⟩ vj ⟨a,xa,ab⟩ ⟨c,xc,cd⟩
  intro comm a b x y z ax by'
  exact ⟨reread_switch sym ee run comm ax by',reread_switch sym ee run comm by' ax⟩

end

/-! ## RHSharedTests -/
section
variable {X : Type}

/-- For two rows sharing t, their outputs share some s retaining
    each direction of t. The witness can depend on both rows and
    both outputs. No second path or simultaneous choice occurs. -/
def KeepsShared (Q : X → X → Prop) (e a : X) :=
  (∀ x, ∃ u, ContactPath Q e a x u) ∧
  ∀ x y t u v, Q x t → Q y t → ContactPath Q e a x u → ContactPath Q e a y v →
    ∃ s, (∀ k, Contact.A Q k t → Contact.A Q k s) ∧ Q u s ∧ Q v s

/-- Repeat one comparison. The input asks for no companion. -/
def SharedReturn (Q : X → X → Prop) (e x : X) :=
  (∀ t, ¬ Q x t) ∨
  ∃ a u, KeepsShared Q e a ∧ ContactPath Q e a x u ∧ ContactPath Q e a u e

end

/-! ## RHSharedPartner -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e a i k l p r s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- This is the candidate second slot, defined by the entire column.
    All names of a matching row are allowed. -/
def SharedColumn (Q : X → X → Prop) (e a t s : X) :=
  (∀ k, Contact.A Q k t → Contact.A Q k s) ∧
  (Origin Q t → Origin Q s) ∧
  ∀ x u, ContactPath Q e a x u → Q x t → Q u s

/-- Two replacements for a test that make even one common hit
    are the same row. Only (4) and symmetry enter this step. -/
theorem shared_pin (sym : ∀ x y, Q x y → Q y x)
    (hs : ∀ k, Contact.A Q k t → Contact.A Q k s)
    (hr : ∀ k, Contact.A Q k t → Contact.A Q k r)
    (us : Q u s) (ur : Q u r) : Contact.Row Q s r :=
  ge_touch (frame_direction.mp (hr s (local_incidence (hs t (.inl (fun _ => Iff.rfl))))))
    (sym _ _ us) (sym _ _ ur)

/-- Use a single incident row twice. Pair it in turn with each
    incident row. The first hit pins every resulting test to the
    same row. For a blank the original name itself suffices. -/
theorem shared_column (sym : ∀ x y, Q x y → Q y x) (h : KeepsShared Q e a) (t : X) :
    ∃ s, SharedColumn Q e a t s := by
  obtain ⟨_,_,p⟩ := h.1 t
  rcases p with ⟨zero,_⟩|⟨_,_,_,_,i,_,_,ti,_⟩
  · exact ⟨t,fun _ l => l,fun l => l,fun x _ _ xt => (zero x (sym _ _ xt)).elim⟩
  obtain ⟨u,iu⟩ := h.1 i
  have it := sym _ _ ti
  obtain ⟨s,hs,us,_⟩ := h.2 i i t u u it it iu iu
  refine ⟨s,hs,fun z => (z i ti).elim,?_⟩
  intro y v yv yt
  obtain ⟨r,hr,ur,vr⟩ := h.2 i y t u v it yt iu yv
  exact (rw_column sym (shared_pin sym hs hr us ur)).mpr vr

theorem shared_name (sym : ∀ x y, Q x y → Q y x)
    (ts : SharedColumn Q e a t s) (sr : Contact.Row Q s r) : SharedColumn Q e a t r :=
  ⟨fun k kt => frame_direction.mpr (am_along (frame_direction.mp (ts.1 k kt)) sr),
    fun z i ri => ts.2.1 z i ((sr i).mpr ri),
    fun x u xu xt => (rw_column sym sr).mp (ts.2.2 x u xu xt)⟩

theorem shared_send (sym : ∀ x y, Q x y → Q y x) (h : KeepsShared Q e a) :
    Transmits Q (ContactPath Q e a) (SharedColumn Q e a) :=
  ⟨h.1,shared_column sym h,fun p => ⟨fun k => (p.1 k).mp,inward_blank p⟩,
    fun p => ⟨p.1,p.2.1⟩,fun l r => r.2.2 _ _ l⟩

end

/-! ## RHNormalizePath -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b c i j k l m p r s t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Normalize a live point against a live reference in its direction.
    One path is requested. Its output is its own starting mark.
    The comparison stays in its own direction. Its target must
    contact k. Its membership in A_k follows later. -/
def Normalizes (Q : X → X → Prop) :=
  ∀ k x, Contact.A Q k x → (∃ t, Q k t) → (∃ t, Q x t) →
    ∃ a v, Contact.A Q a v ∧ Q k v ∧ KeepsShared Q a v ∧ ContactPath Q a v x a

/-- Propagate a known row across a single shared contact. Only
    forward transmission is used, including for the second slot. -/
theorem normalize_pin (sym : ∀ x y, Q x y → Q y x) (m : Transmits Q H G)
    (ei : H e i) (ia : Contact.Row Q i a) (xu : H x u)
    (h : SharedContact Q e a x v) : Contact.Row Q u v := by
  obtain ⟨xv,t,s,et,xt,ts,ha,hv⟩ := h
  obtain ⟨b,tb⟩ := m.2.1 t
  have sb := ge_touch (frame_direction.mp ((m.2.2.2.1 tb).1 s (local_incidence ts)))
    (sym _ _ ha) (sym _ _ ((ia b).mp (m.2.2.2.2 ei tb et)))
  have vu := (m.2.2.1 xu).1 v (local_incidence xv)
  exact ge_touch (frame_direction.mp (local_incidence vu))
    ((rw_column sym sb).mpr (m.2.2.2.2 xu tb xt)) hv

/-- Read the shared test from the other end. -/
theorem normalize_flip (h : SharedContact Q e a x v) (ea : Contact.A Q e a) :
    SharedContact Q x v e a := by
  obtain ⟨_,t,s,et,xt,ts,as',vs⟩ := h
  exact ⟨ea,t,s,xt,et,ts,vs,as'⟩

/-- The missing second use of the same comparison is forced.
    Read both shared contacts backwards from the specified output. -/
theorem normalize_second (sym : ∀ x y, Q x y → Q y x)
    (p : KeepsShared Q a v) (xa : ContactPath Q a v x a)
    (av : Contact.A Q a v) (xt : Q x t) : ContactPath Q a v a v := by
  have m := shared_send sym p
  obtain ⟨u,au⟩ := m.1 a
  rcases xa.2 with ⟨z,_⟩|⟨b,c,l,r⟩
  · exact (z t xt).elim
  obtain ⟨j,bj⟩ := m.1 b
  have jc := normalize_pin sym m xa (fun _ => Iff.rfl) bj (normalize_flip r l.1)
  exact inward_name au (normalize_pin sym m bj jc au (normalize_flip l av))

/-- If an input has a live endpoint on its own direction, any
    normalization there has that endpoint as the second output. -/
theorem normalize_loop (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (loop : Q e e) (ex : Contact.A Q e x) (xt : Q x t) :
    ∃ a v, Contact.Row Q v e ∧ KeepsShared Q a v ∧ ContactPath Q a v x a ∧ ContactPath Q a v a e := by
  obtain ⟨a,v,av,hit,h,xa⟩ := p e x ex ⟨e,loop⟩ ⟨t,xt⟩
  have step := normalize_second sym h xa av xt
  have ev := (step.1 e).mp ((xa.1 e).mp ex)
  have ve := ge_touch (frame_direction.mp (local_incidence ev)) (sym _ _ hit) loop
  exact ⟨a,v,ve,h,xa,inward_name step ve⟩

end

/-! ## RHNormalizeDirection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {a i k p r s t u v x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- Normalizing a live reference against itself gives an intrinsic
    contact on its own direction, unique as a row. -/
theorem normalize_target (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (kt : Q k t) : ∃ v, Q k v ∧ (∀ i, Contact.A Q i k ↔ Contact.A Q i v) ∧
    ∀ w, Contact.A Q k w → Q k w → Contact.Row Q v w := by
  obtain ⟨a,v,av,hit,h,ka⟩ := p k k (.inl (fun _ => Iff.rfl)) ⟨t,kt⟩ ⟨t,kt⟩
  have step := normalize_second sym h ka av kt
  have change (i : X) := (ka.1 i).trans (step.1 i)
  exact ⟨v,hit,change,fun w kw hw =>
    ge_touch (frame_direction.mp (local_incidence ((change w).mp (local_incidence kw))))
      (sym _ _ hit) (sym _ _ hw)⟩

/-- Apply the rule once on a live pair. The output is automatically
    normalized to the unique target, with identical direction tests
    on every point of the route. The converse reads the route back. -/
theorem normalize_direction (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (kt : Q k t) (xs : Q x s) :
    Contact.A Q k x ↔ ∃ a v, Contact.A Q k v ∧ Q k v ∧ KeepsShared Q a v ∧
      ContactPath Q a v x a ∧ ContactPath Q a v a v ∧
      ∀ i, Contact.A Q i k ↔ Contact.A Q i x := by
  constructor
  · intro kx
    obtain ⟨u,_,same,only⟩ := normalize_target sym p kt
    obtain ⟨a,v,av,hit,h,xa⟩ := p k x kx ⟨t,kt⟩ ⟨s,xs⟩
    have step := normalize_second sym h xa av xs
    have kv := (step.1 k).mp ((xa.1 k).mp kx)
    have row := only v kv hit
    have uv (i : X) : Contact.A Q i u ↔ Contact.A Q i v :=
      ⟨fun g => frame_direction.mpr (am_along (frame_direction.mp g) row),
       fun g => frame_direction.mpr (am_along (frame_direction.mp g) (am_rev row))⟩
    exact ⟨a,v,kv,hit,h,xa,step,fun i =>
      ((same i).trans (uv i)).trans ((xa.1 i).trans (step.1 i)).symm⟩
  rintro ⟨_,_,kv,_,_,xa,av,_⟩
  exact (xa.1 k).mpr ((av.1 k).mpr kv)

/-- The boxed point law follows for all names, including blanks.
    No choice of unit, second direction, step or turn is used. -/
theorem normalize_point (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  intro k x
  refine ⟨fun r => ⟨.inl r,fun t _ => r t⟩,?_⟩
  rintro ⟨row|apart,same⟩
  · exact row
  have z : Origin Q k := by
    intro t kt
    obtain ⟨v,kv,dir,_⟩ := normalize_target sym p kt
    have along := (dir k).mp (.inl (fun _ => Iff.rfl))
    exact apart ⟨v,kv,(same v along).mpr kv⟩
  exact fun t => same t (.inr (fun ⟨i,ki,_⟩ => z i ki))

end

/-! ## RHEchoPath -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j k p r s t u v w x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Change only the name of the reference image. -/
theorem echo_name (r : Contact.Row Q v w) :
    ContactPath Q a v x u → ContactPath Q a w x u := by
  rintro ⟨dirs,zero|⟨z,b,⟨zb,t,s,at',zt,ts,vs,bs⟩,next⟩⟩
  · exact ⟨dirs,.inl zero⟩
  exact ⟨dirs,.inr ⟨z,b,⟨zb,t,s,at',zt,ts,(r s).mp vs,bs⟩,next⟩⟩

theorem echo_change (r : Contact.Row Q v w) (p : KeepsShared Q a v) : KeepsShared Q a w := by
  have back : Contact.Row Q w v := fun i => (r i).symm
  exact ⟨fun x => (p.1 x).imp (fun _ h => echo_name r h),
    fun x y t u j xt yt xu yj => p.2 x y t u j xt yt (echo_name back xu) (echo_name back yj)⟩

/-- Return to any live reference. Use its intrinsic contact as
    the old reference so that the new target is the original row.
    This does not require a self-contact at either point. -/
theorem echo_path (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (ex : Contact.A Q e x) (xs : Q x s) :
    ∃ a, KeepsShared Q a e ∧ ContactPath Q a e x a ∧ ContactPath Q a e a e := by
  obtain ⟨k,ek,dirs,_⟩ := normalize_target sym p et
  have kx := local_incidence ((dirs x).mp (local_incidence ex))
  have ke := sym _ _ ek
  obtain ⟨a,v,av,kv,h,xa⟩ := p k x kx ⟨e,ke⟩ ⟨s,xs⟩
  have step := normalize_second sym h xa av xs
  have ev := (step.1 e).mp ((xa.1 e).mp ex)
  have ve : Contact.Row Q v e := ge_touch (frame_direction.mp (local_incidence ev)) (sym _ _ kv) ek
  exact ⟨a,echo_change ve h,echo_name ve xa,echo_name ve (inward_name step ve)⟩

end

/-! ## RHEchoContact -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {a k p r t v x y : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Re-read a contact in reverse order through a single representative v.
    It must represent the reading of x at k and accept the same
    comparison test from every live point of the direction. -/
def EchoContact (Q : X → X → Prop) (k x : X) :=
  ∃ v, Q v k ∧ Contact.Agree Q k x v ∧
    ∀ y, Contact.A Q k y → (∃ t, Q y t) →
      ∃ a, Contact.A Q a v ∧ KeepsShared Q a v ∧ ContactPath Q a v y a

/-- This implication needs no law on Q. -/
theorem echo_reverse (h : EchoContact Q k x) : Q x k := by
  obtain ⟨v,vk,read,_⟩ := h
  exact (read k (.inl (fun _ => Iff.rfl))).mpr vk

theorem echo_symmetry (r : ∀ k x, Q k x → EchoContact Q k x) :
    ∀ k x, Q k x → Q x k := fun k x hit => echo_reverse (r k x hit)

theorem echo_normal (r : ∀ k x, Q k x → EchoContact Q k x) : Normalizes Q := by
  rintro k y ky ⟨x,kx⟩ live
  obtain ⟨v,vk,_,gen⟩ := r k x kx
  obtain ⟨a,av,p,ya⟩ := gen y ky live
  exact ⟨a,v,av,echo_symmetry r v k vk,p,ya⟩

/-- The same representative works for the whole contact row.
    Its own direction is forced by the return and it is unique on rows. -/
theorem echo_row (sym : ∀ k x, Q k x → Q x k) (p : Normalizes Q) (kt : Q k t) :
    ∃ v, Q v k ∧ Contact.A Q k v ∧
      (∀ x, Q k x ↔ Contact.Agree Q k x v) ∧
      (∀ w, Contact.A Q k w → Q w k → Contact.Row Q v w) ∧
      ∀ y, Contact.A Q k y → (∃ t, Q y t) →
        ∃ a, Contact.A Q a v ∧ KeepsShared Q a v ∧ ContactPath Q a v y a := by
  obtain ⟨v,kv,dirs,only⟩ := normalize_target sym p kt
  have vk := sym _ _ kv
  refine ⟨v,vk,(dirs k).mp (.inl (fun _ => Iff.rfl)),?_,
    fun w kw wk => only w kw (sym _ _ wk),?_⟩
  · intro x
    exact ⟨fun kx => (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ kx) vk),
      fun h => sym _ _ ((h k (.inl (fun _ => Iff.rfl))).mpr vk)⟩
  rintro y ky ⟨t,yt⟩
  obtain ⟨a,h,ya,av⟩ := echo_path sym p vk (local_incidence ((dirs y).mp (local_incidence ky))) yt
  exact ⟨a,(av.1 a).mp (.inl (fun _ => Iff.rfl)),h,ya⟩

/-- Preserving each positive contact already recovers the full
    equality of the two contact tables. -/
theorem echo_contact :
    ((∀ x y, Q x y → Q y x) ∧ Normalizes Q) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) := by
  constructor
  · rintro ⟨sym,p⟩ k x
    refine ⟨fun kx => ?_,fun h => sym _ _ (echo_reverse h)⟩
    obtain ⟨v,vk,_,read,_,gen⟩ := echo_row sym p kx
    exact ⟨v,vk,(read x).mp kx,gen⟩
  intro h
  have r := fun k x => (h k x).mp
  exact ⟨echo_symmetry r,echo_normal r⟩

end

/-! ## RHExactCell -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {a k p r s t u v w x y z : X}
variable {A : X → X → Prop}

/-- Every point has an image. Each old test has a representative
    retaining its directions and the very same comparison readings. -/
def ExactChange (Q : X → X → Prop) (a v : X) :=
  (∀ x, ∃ u, ContactPath Q a v x u) ∧
  ∀ t, ∃ s, (∀ k, Contact.A Q k t → Contact.A Q k s) ∧
    ∀ x u, ContactPath Q a v x u → PathMatch Q a x t u s

/-- A representative reads the given cell in reverse and agrees
    on the whole direction. Unless blank, it is reached by a
    repeatable comparison from each live input of the direction.
    Only the first step y to a is requested. -/
def ReturnedCell (Q : X → X → Prop) (k x v : X) :=
  Contact.Agree Q k x v ∧ (Q k x ↔ Q v k) ∧
  ((∀ t, ¬ Q v t) ∨ ∀ y s, Contact.A Q k y → Q y s →
    ∃ a, Contact.A Q a v ∧ ContactPath Q a v y a ∧ ExactChange Q a v)

/-- Identity paths exist at the base of any total change. -/
theorem exact_identity (p : ExactChange Q a v) (x : X) : ContactPath Q a a x x := by
  obtain ⟨_,path⟩ := p.1 x
  exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl path

/-- Even before symmetry, exact comparison recovers ordinary contact. -/
theorem exact_shared (p : ExactChange Q a v) : KeepsShared Q a v := by
  refine ⟨p.1,?_⟩
  intro x y t u w xt yt xu yw
  obtain ⟨s,dirs,read⟩ := p.2 t
  have id := exact_identity p
  exact ⟨s,dirs,(read x u xu a x u (id a) (id x) (id u)).mp xt,
    (read y w yw a y w (id a) (id y) (id w)).mp yt⟩

/-- Returning only positive entries suffices for the original
    contact equation, including its reverse implication. -/
theorem exact_echo (r : ∀ k x, Q k x → ∃ v, ReturnedCell Q k x v) :
    ∀ k x, Q k x ↔ EchoContact Q k x := by
  have go (k x : X) (kx : Q k x) : EchoContact Q k x := by
    obtain ⟨v,agree,hit,out⟩ := r k x kx
    have vk := hit.mp kx
    have run := out.resolve_left (fun z => z k vk)
    refine ⟨v,vk,agree,?_⟩
    rintro y ky ⟨s,ys⟩
    obtain ⟨a,av,ya,p⟩ := run y s ky ys
    exact ⟨a,av,exact_shared p,ya⟩
  exact echo_contact.mp ⟨echo_symmetry go,echo_normal go⟩

end

/-! ## RHNormalizeRebase -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b c d i j l m p r s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- A path supplies the same route at its output end. -/
theorem normalize_route (h : ContactPath Q a b x y) (be : Contact.Row Q b e) :
    ContactPath Q e e y y := by
  refine ⟨fun _ => Iff.rfl,?_⟩
  rcases h.2 with ⟨_,z⟩|⟨_,c,⟨_,_,s,_,_,_,bs,cs⟩,_,_,t,_,_,_,ct,yt⟩
  · exact .inl ⟨z,z⟩
  have id (i : X) : Contact.A Q i i := .inl (fun _ => Iff.rfl)
  have es := (be s).mp bs
  exact .inr ⟨c,c,⟨id c,s,s,es,cs,id s,es,cs⟩,id y,t,t,ct,yt,id t,ct,yt⟩

/-- At a self-contact the first normalization exchanges the two
    marks. Its square fixes all rows, giving coverage from e. -/
theorem normalize_cover (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (loop : Q e e) (x : X) : ContactPath Q e e x x := by
  obtain ⟨a,v,ve,h,ea,ae⟩ := normalize_loop sym p loop (.inl (fun _ => Iff.rfl)) loop
  have m := shared_send sym h
  obtain ⟨u,xu⟩ := m.1 x
  obtain ⟨w,uw⟩ := m.1 u
  have xw := inward_fixed sym h.1 (inward_chain m m) ⟨e,ae,ea⟩
    (fun _ => Iff.rfl) (show ∃ i, ContactPath Q a v x i ∧ ContactPath Q a v i w from ⟨u,xu,uw⟩)
  exact normalize_route (inward_name uw (fun t => (xw t).symm)) ve

/-- Re-index a transmitting comparison at any covered point.
    No inverse, solution or global transformation is needed. -/
theorem normalize_rebase (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ContactPath Q e e x x)
    (p : KeepsShared Q a v) (ei : ContactPath Q a v e i) :
    ∀ x u, ContactPath Q e i x u ↔ ContactPath Q a v x u := by
  have m := shared_send sym p
  intro x u
  constructor
  · intro path
    obtain ⟨j,xj⟩ := m.1 x
    apply inward_name xj
    rcases path.2 with ⟨zx,zu⟩|⟨z,b,l,r⟩
    · have zj := inward_blank xj zx
      exact fun t => ⟨fun h => (zj t h).elim,fun h => (zu t h).elim⟩
    obtain ⟨c,zc⟩ := m.1 z
    exact normalize_pin sym m zc (normalize_pin sym m ei (fun _ => Iff.rfl) zc l) xj r
  intro xu
  refine ⟨xu.1,?_⟩
  rcases (cover x).2 with ⟨z,_⟩|⟨z,_,⟨_,t,_,et,zt,_⟩,_,s,_,zs,xs,_⟩
  · exact .inl ⟨z,inward_blank xu z⟩
  obtain ⟨b,zb⟩ := m.1 z
  obtain ⟨c,tc⟩ := m.2.1 t
  obtain ⟨d,sd⟩ := m.2.1 s
  have r (j : X) : Contact.A Q j j := .inl (fun _ => Iff.rfl)
  exact .inr ⟨z,b,⟨(zb.1 z).mp (r z),t,c,et,zt,(m.2.2.2.1 tc).1 t (r t),
    m.2.2.2.2 ei tc et,m.2.2.2.2 zb tc zt⟩,(xu.1 x).mp (r x),s,d,zs,xs,
    (m.2.2.2.1 sd).1 s (r s),m.2.2.2.2 zb sd zs,m.2.2.2.2 xu sd xs⟩

end

/-! ## RHEchoLive -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j m p s t u v x y z : X}
variable {h : X}
variable {H G : X → X → Prop}

/-- A single live reference suffices to classify every row. -/
theorem echo_cover (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (x : X) : ContactPath Q e e x x := by
  obtain ⟨a,h,ea,ae⟩ := echo_path sym p et (.inl (fun _ => Iff.rfl)) et
  have m := shared_send sym h
  obtain ⟨u,xu⟩ := m.1 x
  obtain ⟨v,uv⟩ := m.1 u
  have xv := inward_fixed sym h.1 (inward_chain m m) ⟨e,ae,ea⟩
    (fun _ => Iff.rfl) (show ∃ i, ContactPath Q a e x i ∧ ContactPath Q a e i v from ⟨u,xu,uv⟩)
  exact normalize_route (inward_name uv (fun i => (xv i).symm)) (fun _ => Iff.rfl)

theorem echo_cases (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (x : X) : Origin Q x ∨ ∃ u, Q x u := by
  rcases (echo_cover sym p et x).2 with ⟨z,_⟩|⟨_,_,_,_,s,_,_,xs,_⟩
  · exact .inl z
  exact .inr ⟨s,xs⟩

/-- Use the first slot at an actual contact of x to pin the second
    slot. No diagonal value of the reference is used. -/
theorem echo_fixed (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (m : Transmits Q H G) (ee : H e e) :
    (∀ {x u}, H x u → Contact.Row Q x u) ∧ (∀ {x u}, G x u → Contact.Row Q x u) := by
  have first {x u} (h : H x u) := inward_fixed sym (b:=e)
    (fun i => ⟨i,echo_cover sym p et i⟩) m ee (fun _ => Iff.rfl) h
  refine ⟨first,?_⟩
  intro x u xu
  rcases echo_cases sym p et x with z|⟨i,xi⟩
  · have zu := (m.2.2.2.1 xu).2 z
    exact fun j => ⟨fun h => (z j h).elim,fun h => (zu j h).elim⟩
  obtain ⟨j,ij⟩ := m.1 i
  have iu := (first ij u).mpr (m.2.2.2.2 ij xu (sym _ _ xi))
  exact ge_touch (frame_direction.mp ((m.2.2.2.1 xu).1 x (.inl (fun _ => Iff.rfl)))) xi (sym _ _ iu)

end

/-! ## RHEchoPair -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j k m n p q r s t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Run the inverse composite at the image i, which need only have
    a contact. Neither a preimage of e nor a diagonal is supplied. -/
theorem echo_pair (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (h : KeepsShared Q e a) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  have m := shared_send sym h
  obtain ⟨i,ei⟩ := h.1 e
  obtain ⟨s,_,is',_⟩ := h.2 e e t i i et et ei ei
  have ex := (ei.1 e).mp (.inl (fun _ => Iff.rfl))
  obtain ⟨j,q,ij,je⟩ := echo_path sym p et ex is'
  have n := inward_chain (shared_send sym q) (shared_send sym q)
  have back := echo_fixed sym p et (inward_chain m n) ⟨i,ei,j,ij,je⟩
  have forth := echo_fixed sym p is' (inward_chain n m) ⟨e,⟨j,ij,je⟩,ei⟩
  refine ⟨⟨m.1,?_,fun r => r.1⟩,⟨m.2.1,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨r,xr⟩ := n.1 x
    obtain ⟨s,rs⟩ := m.1 r
    exact ⟨r,inward_name rs (fun t => (forth.1 ⟨r,xr,rs⟩ t).symm)⟩
  · intro x
    obtain ⟨r,xr⟩ := n.2.1 x
    obtain ⟨s,rs⟩ := m.2.1 r
    exact ⟨r,shared_name sym rs (fun t => (forth.2 ⟨r,xr,rs⟩ t).symm)⟩
  · intro x y xy k
    refine ⟨xy.1 k,?_⟩
    intro ky
    obtain ⟨z,yz⟩ := n.2.1 y
    have kz := (n.2.2.2.1 yz).1 k ky
    exact frame_direction.mpr (am_along (frame_direction.mp kz)
      (am_rev (back.2 ⟨y,xy,yz⟩)))
  intro x y r s xr ys
  refine ⟨m.2.2.2.2 xr ys,?_⟩
  intro rs
  obtain ⟨u,ru⟩ := n.1 r
  obtain ⟨v,sv⟩ := n.2.1 s
  have xv := (back.1 ⟨r,xr,ru⟩ v).mpr (n.2.2.2.2 ru sv rs)
  exact sym _ _ ((back.2 ⟨s,ys,sv⟩ x).mpr (sym _ _ xv))

/-- A live direction consists exactly of the blanks and the points
    obtainable by two applications of the same comparison. -/
theorem echo_orbit (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (x : X) :
    Contact.A Q e x ↔ Origin Q x ∨
    ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i x := by
  constructor
  · intro ex
    rcases echo_cases sym p et x with z|⟨s,xs⟩
    · exact .inl z
    obtain ⟨a,h,xa,ae⟩ := echo_path sym p et ex xs
    obtain ⟨b,ab⟩ := h.1 a
    rcases ab.2 with ⟨z,_⟩|⟨_,_,⟨_,j,_,aj,_⟩,_⟩
    · exact (inward_blank ae z t et).elim
    have pair := repeat_paired.mp (echo_pair sym p aj h)
    exact .inr ⟨_,_,a,rb_shift_back pair,ae,xa⟩
  rintro (z|⟨_,_,a,q,ea,ax⟩)
  · exact .inr (fun ⟨u,_,xu⟩ => z u xu)
  exact frame_direction.mpr ((q.1.2.2 ax e).mp ((q.1.2.2 ea e).mp am_unit))

theorem echo_move (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (ex : Contact.A Q e x) (xs : Q x s) :
    ∃ H G, sc_pair Q H G ∧ H e x := by
  obtain ⟨_,_,i,q,ei,ix⟩ := ((echo_orbit sym p et x).mp ex).resolve_left (fun z => z s xs)
  exact ⟨_,_,sc_join q q,i,ei,ix⟩

end

/-! ## RHEchoAxes -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b d i p q s t u v x y : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Two live points on one direction have exactly the same
    directions. This includes repeated names. -/
theorem echo_line (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (ex : Contact.A Q e x) (xs : Q x s) :
    ∀ i, Contact.A Q e i ↔ Contact.A Q x i := by
  obtain ⟨_,_,_,_,_,_,_,d⟩ := (normalize_direction sym p et xs).mp ex
  exact fun i => ⟨fun h => local_incidence ((d i).mp (local_incidence h)),
    fun h => local_incidence ((d i).mpr (local_incidence h))⟩

/-- The one comparison at e forces every point on the first
    direction to be silent on the entire second direction. -/
theorem echo_quiet (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) : ¬ Q a b := by
  intro ab
  obtain ⟨_,_,q,h⟩ := echo_move sym p et ea ab
  obtain ⟨i,ib⟩ := q.2.1.2.1 b
  exact fe i (frame_direction.mpr ((q.2.1.2.2 ib f).mpr (frame_direction.mp fb))) ((q.2.2 h ib).mpr ab)

/-- A live point of one direction is outside the other. -/
theorem echo_off (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b)
    (as' : Q a s) (bu : Q b u) : ¬ Contact.A Q a b := by
  intro ab
  obtain ⟨v,av,dir,_⟩ := normalize_target sym p as'
  have bf := (echo_line sym p as' ab bu f).mpr (local_incidence fb)
  exact echo_quiet sym p et fe ea ((dir f).mp (local_incidence bf)) av

end

/-! ## RHEchoRead -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {o a i k p q s t v x y : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Agreement with any one live probe of the direction identifies
    the complete reading. -/
theorem echo_read (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ks : Q k s) (kt : Contact.A Q k t) (xt : Q x t) (yt : Q y t) :
    Contact.Agree Q k x y := by
  have same := (frame_directional sym).mpr (rb_shift_meet sym xt yt)
  exact fun i ki => same i ((echo_line sym p ks kt (sym _ _ xt) i).mp ki)

/-- Transport a contact at k to the probe which reads x.
    Every axis meeting k can serve as the target. -/
theorem echo_project (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (zero : Origin Q o) (ki : Q k i)
    (read : (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) :
    ∃ a, Contact.A Q i a ∧ Contact.Agree Q k x a := by
  rcases read with ⟨t,kt,xt⟩|miss
  · obtain ⟨_,_,q,h⟩ := echo_move sym p ki kt (sym _ _ xt)
    obtain ⟨a,ia⟩ := q.2.1.1 i
    exact ⟨a,frame_direction.mpr ((q.2.1.2.2 ia i).mp am_unit),
      echo_read sym p ki kt xt (sym _ _ ((q.2.2 h ia).mp ki))⟩
  exact ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),
    fun t kt => ⟨fun h => (miss t kt h).elim,fun h => (zero t h).elim⟩⟩

/-- No distinguished unit is needed for projection onto one's
    own direction. -/
theorem echo_self (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (zero : Origin Q o) (ks : Q k s)
    (read : (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) :
    ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a := by
  obtain ⟨v,kv,dir,_⟩ := normalize_target sym p ks
  obtain ⟨a,va,xa⟩ := echo_project sym p zero kv read
  exact ⟨a,local_incidence ((dir a).mpr (local_incidence va)),xa⟩

end

/-! ## RHEchoCross -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i k p r s t u x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Realize two readings at once. The result Z lets the same proof
    handle actual positive witnesses and double negation. -/
theorem echo_cross {Z : Prop} (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (((∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∀ t, Contact.A Q k t → ¬ Q x t) → Z) → Z)
    (join : ∀ a b, ¬ Contact.A Q a b → ((∃ t, Q a t ∧ Q b t) → Z) → Z)
    (x y : X) (next : (∃ z, Contact.Agree Q e x z ∧ Contact.Agree Q f y z) → Z) : Z := by
  apply probe e x
  intro first
  apply probe f y
  intro second
  rcases first with ⟨a,ea,xa⟩|miss
  · rcases second with ⟨b,fb,yb⟩|none
    · apply join a b (echo_off sym p et fe ea fb (sym _ _ xa) (sym _ _ yb))
      rintro ⟨z,az,bz⟩
      exact next ⟨z,echo_read sym p et ea xa (sym _ _ az),echo_read sym p fs fb yb (sym _ _ bz)⟩
    obtain ⟨z,ez,xz⟩ := echo_self sym p zero et (.inl ⟨a,ea,xa⟩)
    exact next ⟨z,xz,fun i fi => ⟨fun h => (none i fi h).elim,
      fun h => (echo_quiet sym p et fe ez fi h).elim⟩⟩
  obtain ⟨z,fz,yz⟩ := echo_self sym p zero fs second
  exact next ⟨z,fun i ei => ⟨fun h => (miss i ei h).elim,
    fun h => (echo_quiet sym p et fe ei fz (sym _ _ h)).elim⟩,yz⟩

/-- Build every vertex of the unit diagram using ordinary projection
    and joint readings. The two marks need only be live and orthogonal. -/
theorem echo_diagram {Z : Prop} (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (((∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∀ t, Contact.A Q k t → ¬ Q x t) → Z) → Z)
    (join : ∀ a b, ¬ Contact.A Q a b → ((∃ t, Q a t ∧ Q b t) → Z) → Z)
    (x : X) (next : (∃ u, LocalStep Q e f x u) → Z) : Z := by
  apply join e f (echo_off sym p et fe (.inl (fun _ => Iff.rfl)) (.inl (fun _ => Iff.rfl)) et fs)
  rintro ⟨d,ed,fd⟩
  have de := sym _ _ ed
  have df := sym _ _ fd
  apply probe e x
  intro first
  obtain ⟨a,ea,xa⟩ := echo_self sym p zero et first
  apply probe d a
  intro second
  obtain ⟨b,fb,ab⟩ := echo_project sym p zero df second
  apply echo_cross sym p zero et fs fe probe join d b
  rintro ⟨c,dc,bc⟩
  apply probe d c
  intro third
  obtain ⟨r,er,cr⟩ := echo_project sym p zero de third
  apply echo_cross sym p zero et fs fe probe join r x
  rintro ⟨u,ru,xu⟩
  exact next ⟨u,d,de,df,xu,a,b,c,r,ea,xa,fb,ab,
    (dc e (.inl (fun _ => Iff.rfl))).mp de,bc,er,fun i di => (cr i di).symm,
    fun i ei => (ru i ei).symm⟩

end

/-! ## RHEchoOff -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f b i j k p r s t x : X}
variable {h : X}
variable {A : X → X → Prop}

/-- A point silent along the first direction belongs to the second.
    The calculation uses no turn. -/
theorem echo_silent (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (miss : ∀ i, Contact.A Q e i → ¬ Q x i) : Contact.A Q f x := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨b,fb,xb⟩ := echo_self sym p zero fs (probe f x)
  have row := both x b (fun i ei => ⟨fun h => (miss i ei h).elim,
    fun h => (echo_quiet sym p et fe ei fb (sym _ _ h)).elim⟩) xb
  exact frame_direction.mpr (am_along (frame_direction.mp fb) (am_rev row))

end

/-! ## RHEchoSeparate -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b c d i j k l m p q r s t u v w x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- On a single direction any contact with the reference separates
    rows, including the case of a blank. -/
theorem echo_separate (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ik : Q i k) (ix : Contact.A Q i x) (iy : Contact.A Q i y)
    (same : Contact.Agree Q k x y) : Contact.Row Q x y := by
  have hit {a b s} (ia : Contact.A Q i a) (ib : Contact.A Q i b)
      (ab : Contact.Agree Q k a b) (as' : Q a s) : Contact.Row Q a b := by
    obtain ⟨_,_,q,h⟩ := echo_move sym p ik ia as'
    obtain ⟨t,kt⟩ := q.2.1.1 k
    have at' := (q.2.2 h kt).mp ik
    have bt := (ab t (frame_direction.mpr ((q.2.1.2.2 kt k).mp am_unit))).mp at'
    exact ge_touch (frame_direction.mp ((echo_line sym p ik ia as' b).mp ib)) at' bt
  intro s
  exact ⟨fun xs => (hit ix iy same xs s).mp xs,
    fun ys => (hit iy ix (fun i ki => (same i ki).symm) ys s).mp ys⟩

/-- Only the f reading on the unit contact is required to
    separate rows here. No global coordinate injectivity. -/
theorem echo_anchor (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (one : ∀ i j, Q i e → Q j e → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f) (exy : Contact.Agree Q e x y)
    (l : LocalAnchor Q e f d x u) (r : LocalAnchor Q e f d y v) :
    Contact.Agree Q e u v := by
  obtain ⟨_,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ := l
  obtain ⟨_,i,j,h,z,ei,yi,fj,ij,he,jh,ez,zh,vz⟩ := r
  have ai : Contact.Row Q a i := by
    have read : Contact.Agree Q e a i := fun t et =>
      (xa t et).symm.trans ((exy t et).trans (yi t et))
    obtain ⟨m,em,dirs,_⟩ := normalize_target sym p (sym _ _ de)
    exact echo_separate sym p em ea ei (fun t mt => read t
      (local_incidence ((dirs t).mpr (local_incidence mt))))
  have bj := echo_separate sym p (sym _ _ df) fb fj
    (fun t dt => (ab t dt).symm.trans ((ai t).trans (ij t dt)))
  have ch := one c h ce he (fun t ft => (bc t ft).symm.trans ((bj t).trans (jh t ft)))
  have wz := echo_separate sym p (sym _ _ de) ew ez
    (fun t dt => (wc t dt).trans ((ch t).trans (zh t dt).symm))
  exact fun t et => (uw t et).trans ((wz t).trans (vz t et).symm)

end

/-! ## RHDiagCross -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k r s t u x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- Read an intersection at k. The first reading is a. The
    second is represented on f by t, which reads b at k.
    All three reported values lie on the first direction. -/
def CrossReading (Q : X → X → Prop) (e f k a b c : X) :=
  Contact.A Q e a ∧ Contact.A Q e b ∧ Contact.A Q e c ∧
  ∃ t x, Contact.A Q f t ∧ Contact.Agree Q k t b ∧ Contact.Agree Q e x a ∧
    Contact.Agree Q f x t ∧ Contact.Agree Q k x c

/-- At d the geometry computes a value at every pair of arguments.
    No algebraic operations or motion tests are needed. -/
theorem diag_total (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) : ∃ c, CrossReading Q e f d a b c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨t,ft,bt⟩ := echo_project sym norm zero df (probe d b)
  have cross : ∃ x, Contact.Agree Q e a x ∧ Contact.Agree Q f t x :=
    echo_cross sym norm zero ee ff fe (fun k i go => go (probe k i))
      (fun i j off go => go (join i j off)) a t (fun h => h)
  obtain ⟨x,ax,tx⟩ := cross
  obtain ⟨c,ec,xc⟩ := echo_project sym norm zero de (probe d x)
  exact ⟨c,ea,eb,ec,t,x,ft,fun i di => (bt i di).symm,fun i ei => (ax i ei).symm,
    fun i fi => (tx i fi).symm,xc⟩

/-- An intersection with the prescribed readings has the
    same diagonal reading as the original intersection. -/
theorem diag_value (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (df : Q d f)
    (h : CrossReading Q e f d a b c) (xa : Contact.Agree Q e x a)
    (xt : Contact.Agree Q f x t) (ft : Contact.A Q f t) (tb : Contact.Agree Q d t b) :
    Contact.Agree Q d x c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨_,_,_,s,y,fs,sb,ya,ys,yc⟩ := h
  have ts := echo_separate sym norm (sym _ _ df) ft fs (fun i di => (tb i di).trans (sb i di).symm)
  have xy := both x y (fun i ei => (xa i ei).trans (ya i ei).symm)
    (fun i fi => (xt i fi).trans ((ts i).trans (ys i fi).symm))
  exact fun i di => (xy i).trans (yc i di)

theorem diag_unique (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (h : CrossReading Q e f d a b c) (g : CrossReading Q e f d a b z) : Contact.Row Q c z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨_,_,ez,t,x,ft,tb,xa,xt,xz⟩ := g
  have xc := diag_value r both df h xa xt ft tb
  exact echo_separate sym norm (sym _ _ de) h.2.2.1 ez (fun i di => (xc i di).symm.trans (xz i di))

/-- The special first input e gives precisely the original step
    on the first direction, even when representatives repeat. -/
theorem diag_one (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) :
    CrossReading Q e f d e a b ↔ LocalStep Q e f a b := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  constructor
  · rintro ⟨_,_,_,t,x,ft,ta,xe,xt,xb⟩
    exact ⟨d,de,df,fun i fi => ⟨fun h => (echo_quiet sym norm ee fe ea fi h).elim,
      fun h => (echo_quiet sym norm ee fe eb fi h).elim⟩,a,t,x,b,ea,fun _ _ => Iff.rfl,ft,
      fun i di => (ta i di).symm,(xe e (.inl (fun _ => Iff.rfl))).mpr ee,
      fun i fi => (xt i fi).symm,eb,fun i di => (xb i di).symm,fun _ _ => Iff.rfl⟩
  rintro ⟨k,ke,kf,anchor⟩
  obtain ⟨_,i,t,x,j,ei,ai,ft,it,xe,tx,ej,jx,bj⟩ :=
    local_rename (local_corner sym both ke kf de df) anchor
  have ia := echo_separate sym norm ee ea ei ai
  have jb := echo_separate sym norm ee eb ej bj
  exact ⟨.inl (fun _ => Iff.rfl),ea,eb,t,x,ft,fun u du => ((ia u).trans (it u du)).symm,
    (frame_directional sym).mpr (rb_shift_meet sym xe ee),fun u fu => (tx u fu).symm,
    fun u du => ((jb u).trans (jx u du)).symm⟩

end

/-! ## RHCornerProject -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k s t u v x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- A reading represented within its own direction answers the
    contact search. Orthogonal readings supply a blank row. -/
theorem corner_search (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) :
    (∃ o, Origin Q o) ∧
    ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t := by
  constructor
  · obtain ⟨o,fo,eo⟩ := project f e
    refine ⟨o,?_⟩
    intro t ot
    obtain ⟨v,ov,dir,_⟩ := normalize_target sym norm ot
    have fv := (dir f).mp fo
    exact fe v fv ((eo v fv).mpr ov)
  intro k x
  obtain ⟨a,ka,xa⟩ := project k x
  rcases echo_cases sym norm ee a with z|⟨s,as'⟩
  · exact .inr (fun t kt h => z t ((xa t kt).mp h))
  obtain ⟨t,at',dir,_⟩ := normalize_target sym norm as'
  have kt := (dir k).mp ka
  exact .inl ⟨t,kt,(xa t kt).mpr at'⟩

theorem corner_project (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) (k x : X) :
    ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a := by
  rcases echo_cases sym norm ee k with empty|⟨i,ki⟩
  · have kx : Contact.A Q k x := .inr (fun h => Exists.elim h (fun t g => empty t g.1))
    exact ⟨x,kx,fun _ _ => Iff.rfl⟩
  exact echo_self sym norm zero ki (probe k x)

/-- Joint contact is a derived row and either representative
    gives precisely the same reading relation. -/
theorem corner_joint (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) :
    ∃ d, Q d e ∧ Q d f := by
  obtain ⟨d,ed,fd⟩ := join e f (echo_off sym norm ee fe
    (.inl (fun _ => Iff.rfl)) (.inl (fun _ => Iff.rfl)) ee ff)
  exact ⟨d,sym _ _ ed,sym _ _ fd⟩

theorem corner_change (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f) (ke : Q k e) (kf : Q k f)
    (h : CrossReading Q e f d a b c) : CrossReading Q e f k a b c := by
  have dk := echo_line sym norm de (.inl (local_corner sym both ke kf de df)) ke
  obtain ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
  exact ⟨ea,eb,ec,t,x,ft,fun u ku => tb u ((dk u).mpr ku),xa,xt,
    fun u ku => xc u ((dk u).mpr ku)⟩

end

/-! ## RHDiagTransfer -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- A step from the first axis stays there. Its final first reading
    comes with an axial representative and the second reading is silent. -/
theorem diag_axis (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (ea : Contact.A Q e a) (av : LocalStep Q e f a v) : Contact.A Q e v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨_,_,_,same,_,_,_,w,_,_,_,_,_,_,ew,_,vw⟩ := av
  have row := both v w vw (fun i fi =>
    ⟨fun h => (echo_quiet sym p ee fe ea fi ((same i fi).mpr h)).elim,
      fun h => (echo_quiet sym p ee fe ew fi h).elim⟩)
  exact frame_direction.mpr (am_along (frame_direction.mp ew) (am_rev row))

/-- For an input on the second axis, prescribing the unchanged reading
    and a contact with e already realizes the entire step. -/
theorem diag_unit (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (we : Q w e) (wf : Q w f) (fb : Contact.A Q f b)
    (xe : Q x e) (xb : Contact.Agree Q f x b) : LocalStep Q e f b x := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  refine ⟨w,we,wf,fun t ft => (xb t ft).symm,o,o,e,e,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inr (fun ⟨t,_,ot⟩ => zero t ot),
    fun _ _ => Iff.rfl,ee,?_,.inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl,
    (frame_directional sym).mpr (rb_shift_meet sym xe ee)⟩
  · intro t et
    exact ⟨fun h => (echo_quiet sym p ee fe et fb (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  intro t ft
  exact ⟨fun h => (zero t h).elim,fun h => (fe t ft h).elim⟩

/-- If two readings have one axial representative they agree on which
    other points of the first axis can represent them. -/
theorem diag_common (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ke : Q k e) (de : Q d e) (ez : Contact.A Q e z) (ea : Contact.A Q e a)
    (xz : Contact.Agree Q k x z) (yz : Contact.Agree Q d y z) :
    Contact.Agree Q k x a ↔ Contact.Agree Q d y a := by
  constructor
  · intro h
    have row := echo_separate sym p (sym _ _ ke) ez ea
      (fun t kt => (xz t kt).symm.trans (h t kt))
    exact fun t dt => (yz t dt).trans (row t)
  intro h
  have row := echo_separate sym p (sym _ _ de) ez ea
    (fun t dt => (yz t dt).symm.trans (h t dt))
  exact fun t kt => (xz t kt).trans (row t)

/-- A paired comparison transports agreement while leaving its
    direction unchanged. -/
theorem diag_pair (sym : ∀ x y, Q x y → Q y x) (pair : sc_pair Q H G)
    (ix : H i x) (jb : H j b) :
    Contact.Agree Q k x b ↔ Contact.Agree Q k i j :=
  ⟨fun h => (frame_directional sym).mpr
    (hs_pair_same sym pair ix jb ((frame_directional sym).mp h)),
   fun h => (frame_directional sym).mpr
    (hs_pair_same sym (rb_shift_back pair) ix jb ((frame_directional sym).mp h))⟩

/-- Two tests through e can be compared on arbitrary inputs by checking
    steps from the second axis. The inputs have the same first reading.
    Their second readings b and c must agree after projection to the
    first axis along k and d respectively. -/
theorem diag_transfer (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (axis : ∀ k x a u v, Q k e → Contact.A Q f x → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (ke : Q k e) (de : Q d e) (fb : Contact.A Q f b) (fc : Contact.A Q f c)
    (ez : Contact.A Q e z) (ea : Contact.A Q e a) (xy : Contact.Agree Q e x y)
    (xb : Contact.Agree Q f x b) (yc : Contact.Agree Q f y c)
    (bz : Contact.Agree Q k b z) (cz : Contact.Agree Q d c z) :
    Contact.Agree Q k x a ↔ Contact.Agree Q d y a := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  rcases probe e x with ⟨t,et,xt⟩|miss
  · obtain ⟨_,_,q,move⟩ := echo_move sym p ee et (sym _ _ xt)
    have pair := sc_swap sym q
    obtain ⟨i,ix⟩ := pair.1.2.1 x
    obtain ⟨j,jy⟩ := pair.1.2.1 y
    obtain ⟨l,lb⟩ := pair.1.2.1 b
    obtain ⟨m,mc⟩ := pair.1.2.1 c
    obtain ⟨n,nz⟩ := pair.1.2.1 z
    obtain ⟨s,sa⟩ := pair.1.2.1 a
    have en := frame_direction.mpr ((pair.1.2.2 nz e).mpr (frame_direction.mp ez))
    have es := frame_direction.mpr ((pair.1.2.2 sa e).mpr (frame_direction.mp ea))
    have fl := frame_direction.mpr ((pair.1.2.2 lb f).mpr (frame_direction.mp fb))
    have fm := frame_direction.mpr ((pair.1.2.2 mc f).mpr (frame_direction.mp fc))
    obtain ⟨u,nu⟩ := total n
    have eu := diag_axis r ee fe both en nu
    obtain ⟨w,we,wf,step⟩ := nu
    have li := diag_unit r zero ee fe we wf fl ((pair.2.2 ix move).mpr xt)
      ((diag_pair sym pair ix lb).mp xb)
    have mj := diag_unit r zero ee fe we wf fm ((pair.2.2 jy move).mpr ((xy t et).mp xt))
      ((diag_pair sym pair jy mc).mp yc)
    have iu := axis k l n i u ke fl en ((diag_pair sym pair lb nz).mp bz) li
      ⟨w,we,wf,step⟩
    have ju := axis d m n j u de fm en ((diag_pair sym pair mc nz).mp cz) mj
      ⟨w,we,wf,step⟩
    exact (diag_pair sym pair ix sa).trans
      ((diag_common sym p ke de eu es iu ju).trans (diag_pair sym pair jy sa).symm)
  have xr := both x b (fun t et => ⟨fun h => (miss t et h).elim,
    fun h => (echo_quiet sym p ee fe et fb (sym _ _ h)).elim⟩) xb
  have yr := both y c (fun t et => ⟨fun h => (miss t et ((xy t et).mpr h)).elim,
    fun h => (echo_quiet sym p ee fe et fc (sym _ _ h)).elim⟩) yc
  exact diag_common sym p ke de ez ea
    (fun t kt => (xr t).trans (bz t kt)) (fun t dt => (yr t).trans (cz t dt))

end

/-! ## RHCornerTransport -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b c d i j k l m n r s t u v w x y : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- A paired change acts on the three values at once, keeping the
    direction of the reading fixed. -/
theorem corner_pair (sym : ∀ x y, Q x y → Q y x)
    (pair : sc_pair Q H G) (ai : H a i) (bj : H b j) (cu : H c u)
    (h : CrossReading Q e f k a b c) : CrossReading Q e f k i j u := by
  obtain ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
  obtain ⟨s,ts⟩ := pair.1.1 t
  obtain ⟨y,xy⟩ := pair.1.1 x
  have move {v w l} (vw : H v w) (lv : Contact.A Q l v) : Contact.A Q l w :=
    frame_direction.mpr ((pair.1.2.2 vw l).mp (frame_direction.mp lv))
  exact ⟨move ai ea,move bj eb,move cu ec,s,y,move ts ft,
    (diag_pair sym pair ts bj).mpr tb,(diag_pair sym pair xy ai).mpr xa,
    (diag_pair sym pair xy ts).mpr xt,(diag_pair sym pair xy cu).mpr xc⟩

theorem corner_name (h : CrossReading Q e f k a b c)
    (ai : Contact.Row Q a i) (bj : Contact.Row Q b j) (cu : Contact.Row Q c u) :
    CrossReading Q e f k i j u := by
  obtain ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
  exact ⟨frame_direction.mpr (am_along (frame_direction.mp ea) ai),
    frame_direction.mpr (am_along (frame_direction.mp eb) bj),
    frame_direction.mpr (am_along (frame_direction.mp ec) cu),t,x,ft,
    fun l kl => (tb l kl).trans (bj l),fun l el => (xa l el).trans (ai l),xt,
    fun l kl => (xc l kl).trans (cu l)⟩

/-- Association at the unit extends to each live first argument. -/
theorem corner_assoc (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (xs : Q x s) (ab : CrossReading Q e f d a b c) (xa : CrossReading Q e f d x a u)
    (xc : CrossReading Q e f d x c v) : CrossReading Q e f d u b v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨_,_,pair,ex⟩ := echo_move sym norm ee xa.1 xs
  obtain ⟨i,ia⟩ := pair.1.2.1 a
  obtain ⟨j,jb⟩ := pair.1.2.1 b
  obtain ⟨l,lc⟩ := pair.1.2.1 c
  obtain ⟨m,mu⟩ := pair.1.2.1 u
  obtain ⟨n,nv⟩ := pair.1.2.1 v
  have back := rb_shift_back pair
  exact corner_pair sym pair mu jb nv (assoc i j l m n
    (corner_pair sym back ia jb lc ab) (corner_pair sym back ex ia mu xa)
    (corner_pair sym back ex lc nv xc))

/-- A live first-axis value can be read by a positive test in
    every direction meeting the unit. -/
theorem corner_hit (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q) (ke : Q k e)
    (ea : Contact.A Q e a) (as' : Q a s) : ∃ t, Contact.A Q k t ∧ Q a t := by
  obtain ⟨_,_,pair,h⟩ := echo_move sym norm (sym _ _ ke) ea as'
  obtain ⟨t,kt⟩ := pair.2.1.1 k
  exact ⟨t,frame_direction.mpr ((pair.2.1.2.2 kt k).mp am_unit),
    (pair.2.2 h kt).mp (sym _ _ ke)⟩

end

/-! ## RHCornerSolve -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l r s t u x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Independent directions can realize any two live readings.
    Only positive contacts are needed for the two prescribed values. -/
theorem corner_join (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (ks : Q k s) (dl : Q d l) (off : ¬ Contact.A Q k d)
    (i : ∃ t, Contact.A Q k t ∧ Q a t) (j : ∃ t, Contact.A Q d t ∧ Q z t) :
    ∃ x, Contact.Agree Q k x a ∧ Contact.Agree Q d x z := by
  obtain ⟨t,kt,at'⟩ := i
  obtain ⟨u,du,zu⟩ := j
  have tu : ¬ Contact.A Q t u := by
    intro h
    have ku := (echo_line sym norm ks kt (sym _ _ at') u).mpr h
    exact off (local_incidence ((echo_line sym norm dl du (sym _ _ zu) k).mpr
      (local_incidence ku)))
  obtain ⟨x,tx,ux⟩ := join t u tu
  exact ⟨x,echo_read sym norm ks kt (sym _ _ tx) at',echo_read sym norm dl du (sym _ _ ux) zu⟩

/-- Solve a ⊕ b = z for b whenever a and z are live.
    The missing input may be blank. -/
theorem corner_right (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (ea : Contact.A Q e a) (as' : Q a s) (ez : Contact.A Q e z) (zl : Q z l) :
    ∃ b, CrossReading Q e f d a b z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have off : ¬ Contact.A Q e d := fun h =>
    echo_quiet sym norm ee fe h (.inl (fun _ => Iff.rfl)) df
  obtain ⟨x,xa,xz⟩ := corner_join sym norm join ee de off
    (corner_hit sym norm ee ea as') (corner_hit sym norm de ez zl)
  obtain ⟨t,ft,xt⟩ := echo_self sym norm zero ff (probe f x)
  obtain ⟨b,eb,tb⟩ := echo_project sym norm zero de (probe d t)
  exact ⟨b,ea,eb,ez,t,x,ft,tb,xa,xt,xz⟩

/-- Solve a ⊕ e = z for a whenever z is live. -/
theorem corner_left (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (ez : Contact.A Q e z) (zl : Q z l) : ∃ a, CrossReading Q e f d a e z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have off : ¬ Contact.A Q f d := fun h => fe d h (sym _ _ de)
  have fdir : Contact.A Q f f := .inl (fun _ => Iff.rfl)
  obtain ⟨x,xf,xz⟩ := corner_join sym norm join ff de off
    ⟨f,fdir,ff⟩ (corner_hit sym norm de ez zl)
  obtain ⟨a,ea,xa⟩ := echo_self sym norm zero ee (probe e x)
  exact ⟨a,ea,.inl (fun _ => Iff.rfl),ez,f,x,fdir,
    (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de)),xa,xf,xz⟩

end

/-! ## RHCornerUnit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l r s t u v x z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- At a blank first argument the unit in the second slot is unchanged. -/
theorem corner_zero (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (de : Q d e) (df : Q d f) :
    CrossReading Q e f d o e e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have ff : Contact.A Q f f := .inl (fun _ => Iff.rfl)
  have u : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have same := (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de))
  refine ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),u,u,f,f,ff,same,?_,fun _ _ => Iff.rfl,same⟩
  exact fun t et => ⟨fun h => (echo_quiet sym norm ee fe et ff (sym _ _ h)).elim,
    fun h => (zero t h).elim⟩

theorem corner_one (zero : Origin Q o)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b) :
    CrossReading Q e f d e o e := by
  have u : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have silent (k : X) : Contact.A Q k o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  exact ⟨u,silent e,u,o,e,silent f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
    fun t ft => ⟨fun h => (fe t ft h).elim,fun h => (zero t h).elim⟩,fun _ _ => Iff.rfl⟩

/-- The joint contact is self-contacting exactly when the diagonal
    reading is idempotent at the first unit. -/
theorem corner_cell (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (ff : Q f f)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f) :
    Q d d ↔ CrossReading Q e f d e e e := by
  obtain ⟨sym,_⟩ := echo_contact.mpr r
  have u : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have v : Contact.A Q f f := .inl (fun _ => Iff.rfl)
  have fe := (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de))
  have first := (frame_directional sym).mpr (rb_shift_meet sym de ee)
  have second := (frame_directional sym).mpr (rb_shift_meet sym df ff)
  exact ⟨fun h => ⟨u,u,u,f,d,v,fe,first,second,
    (frame_directional sym).mpr (rb_shift_meet sym h (sym _ _ de))⟩,
    fun h => (diag_value r both df h first second v fe d (.inl (fun _ => Iff.rfl))).mpr
      (sym _ _ de)⟩

/-- A live value z absorbed on the right by e forces z ⊕ z = z.
    Transporting that equality to the unit forces diagonal self-contact. -/
theorem corner_absorb (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (zl : Q z l) (absorb : CrossReading Q e f d e z e) : Q d d := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have ez := absorb.2.1
  obtain ⟨x,xe⟩ := corner_left r zero ee ff fe probe join de df ez zl
  have zz : CrossReading Q e f d z z z := by
    rcases echo_cases sym norm ee x with empty|⟨s,xs⟩
    · have ze := diag_unique r both de df xe (corner_zero r empty ee fe de df)
      exact corner_name absorb (am_rev ze) am_refl (am_rev ze)
    exact corner_assoc r ee assoc xs absorb xe xe
  obtain ⟨_,_,pair,move⟩ := echo_move sym norm ee ez zl
  exact (corner_cell r ee ff both de df).mpr
    (corner_pair sym (rb_shift_back pair) move move move zz)

end

/-! ## RHCornerSplit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l r s t u v x z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- A silent sum with first input e supplies the perpendicular
    incidence itself, by retaining the intersection which gave the sum. -/
theorem corner_silent (ee : Q e e) (blank : Origin Q z)
    (h : CrossReading Q e f d e a z) :
    ∃ c, Q c e ∧ ∀ t, Contact.A Q d t → ¬ Q c t := by
  obtain ⟨_,_,_,_,c,_,_,ce,_,cz⟩ := h
  exact ⟨c,(ce e (.inl (fun _ => Iff.rfl))).mpr ee,fun t dt ct => blank t ((cz t dt).mp ct)⟩

/-- No decidability assumption on Q. Compute e ⊕ e, solve
    (e ⊕ e) ⊕ b = e, and inspect e ⊕ b. -/
theorem corner_split (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    Q d d ∨ ∃ c, Q c e ∧ ∀ t, Contact.A Q d t → ¬ Q c t := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have u : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have total {i} (ei : Contact.A Q e i) := diag_total r zero ee ff fe probe join de df u ei
  obtain ⟨a,dbl⟩ := total u
  rcases echo_cases sym norm ee a with empty|⟨s,as'⟩
  · exact .inr (corner_silent ee empty dbl)
  obtain ⟨b,ab⟩ := corner_right r zero ee ff fe probe join de df dbl.2.2.1 as' u ee
  obtain ⟨z,eb⟩ := total ab.2.1
  rcases echo_cases sym norm ee z with blank|⟨l,zl⟩
  · exact .inr (corner_silent ee blank eb)
  obtain ⟨v,ez⟩ := total eb.2.2.1
  have ve := diag_unique r both de df (assoc e b z a v eb dbl ez) ab
  exact .inl (corner_absorb r zero ee ff fe probe join both de df assoc zl
    (corner_name ez am_refl am_refl ve))

/-- The two outcomes are incompatible. This uses only association
    at e and the two projections of c. -/
theorem corner_exclusive (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t) :
    ¬ Q d d := by
  intro dd
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨t,ft,ct⟩ := echo_self sym norm zero ff (probe f c)
  obtain ⟨b,eb,tb⟩ := echo_project sym norm zero de (probe d t)
  have co : CrossReading Q e f d e b o :=
    ⟨.inl (fun _ => Iff.rfl),eb,.inr (fun ⟨s,_,os⟩ => zero s os),t,c,ft,tb,
      (frame_directional sym).mpr (rb_shift_meet sym ce ee),ct,
      fun s ds => ⟨fun h => (dc s ds h).elim,fun h => (zero s h).elim⟩⟩
  have dbl := (corner_cell r ee ff both de df).mp dd
  have other := assoc e b o e e co dbl (corner_one zero fe)
  exact zero e ((diag_unique r both de df other co e).mp ee)

theorem corner_iff (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    (∃ c, Q c e ∧ ∀ t, Contact.A Q d t → ¬ Q c t) ↔ ¬ Q d d :=
  ⟨fun ⟨_,ce,dc⟩ => corner_exclusive r zero ee ff fe probe both de df assoc ce dc,
   fun miss => (corner_split r zero ee ff fe probe join both de df assoc).resolve_left miss⟩

end

/-! ## RHEchoAgreement -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f c d i j k l p r t u v x y : X}
variable {h : X}

/-- Every step preserves the second reading in both directions.
    On the first direction only separation at the unit is needed. -/
theorem echo_agree (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (one : ∀ i j, Q i e → Q j e → Contact.Agree Q f i j → Contact.Row Q i j)
    (xu : LocalStep Q e f x u) (yv : LocalStep Q e f y v) :
    (Contact.Agree Q e x y → Contact.Agree Q e u v) ∧
    (Contact.Agree Q f x y ↔ Contact.Agree Q f u v) := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨d,de,df,l⟩ := xu
  obtain ⟨c,ce,cf,h⟩ := yv
  have cd := one c d ce de ((frame_directional sym).mpr (rb_shift_meet sym cf df))
  exact ⟨fun same => echo_anchor sym p one de df same l (local_rename cd h),
    ⟨fun eq t ft => (l.1 t ft).symm.trans ((eq t ft).trans (h.1 t ft)),
      fun eq t ft => (l.1 t ft).trans ((eq t ft).trans (h.1 t ft).symm)⟩⟩

/-- Input pairs repeating the same two readings have the same
    two output readings, independently of all intermediate names. -/
theorem echo_unique (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (xu : LocalStep Q e f x u) (xv : LocalStep Q e f x v) : Contact.Row Q u v := by
  have sym := (echo_contact.mpr r).1
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  have h := echo_agree r one xu xv
  exact both u v (h.1 (fun _ _ => Iff.rfl)) (h.2.mp (fun _ _ => Iff.rfl))

end

/-! ## RHEchoStep -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b k p r s t u x y : X}
variable {A : X → X → Prop}

/-- These two questions concern a single line and a single pair.
    No turn, agreement preservation, diagonal or field is assumed. -/
theorem echo_step (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (x : X) : ∃ u, LocalStep Q e f x u := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  exact echo_diagram sym p zero et fs fe (fun k y go => go (probe k y))
    (fun a b off go => go (join a b off)) x (fun u => u)

end

/-! ## RHDiagAgreement -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k p r t u v w x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- On the diagonal d use every input. At any other test through
    the unit, only inputs on the second axis are needed. -/
theorem diag_agreement (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (test : ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have total := echo_step r zero ee ff fe probe join
  have axis := fun k x a u v (ke : Q k e) (fx : Contact.A Q f x) =>
    test k x a u v ke (.inr fx)
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  intro k x a u v ke ea same xu av
  obtain ⟨b,fb,xb⟩ := echo_self sym p zero ff (probe f x)
  obtain ⟨z,ez,bz⟩ := echo_project sym p zero ke (probe k b)
  obtain ⟨c,fc,zc⟩ := echo_project sym p zero df (probe d z)
  have cz : Contact.Agree Q d c z := fun t dt => (zc t dt).symm
  have cross : ∃ y, Contact.Agree Q e x y ∧ Contact.Agree Q f c y :=
    echo_cross sym p zero ee ff fe (fun k i go => go (probe k i))
      (fun i j off go => go (join i j off)) x c (fun h => h)
  obtain ⟨y,xy,cy⟩ := cross
  have yc : Contact.Agree Q f y c := fun t ft => (cy t ft).symm
  have ya := (diag_transfer r zero ee fe probe both total axis ke de fb fc ez ea
    xy xb yc bz cz).mp same
  obtain ⟨w,yw⟩ := total y
  have wv := test d y a w v de (.inl rfl) ea ya yw av
  have uw := (echo_agree r one xu yw).1 xy
  have ub : Contact.Agree Q f u b := fun t ft =>
    (xu.elim fun _ h => (h.2.2.1 t ft).symm.trans (xb t ft))
  have wc : Contact.Agree Q f w c := fun t ft =>
    (yw.elim fun _ h => (h.2.2.1 t ft).symm.trans (yc t ft))
  exact (diag_transfer r zero ee fe probe both total axis ke de fb fc ez
    (diag_axis r ee fe both ea av) uw ub wc bz cz).mpr wv

end

/-! ## RHDiagLaws -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l r t u v w x y : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Constancy of the reading with first input e and association
    with e as first summand give the two restricted tests. -/
theorem diag_tests (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  have total := echo_step r zero ee ff fe probe join
  intro k x a u v ke which ea xa xu av
  have ev := diag_axis r ee fe both ea av
  have av' := (diag_one r ee fe both de df ea ev).mpr av
  have ux : Contact.Agree Q f u x := fun i fi => xu.elim fun _ h => (h.2.2.1 i fi).symm
  rcases which with rfl|fx
  · obtain ⟨l,el,xl⟩ := echo_self sym norm zero ee (probe e x)
    obtain ⟨t,ft,xt⟩ := echo_self sym norm zero ff (probe f x)
    obtain ⟨b,eb,tb⟩ := echo_project sym norm zero ke (probe _ t)
    obtain ⟨w,lw⟩ := total l
    have ew := diag_axis r ee fe both el lw
    have up := (echo_agree r one xu lw).1 xl
    have sum := assoc l b a w v ⟨el,eb,ea,t,x,ft,tb,xl,xt,xa⟩
      ((diag_one r ee fe both ke df el ew).mpr lw) av'
    exact diag_value r both df sum up (fun i fi => (ux i fi).trans (xt i fi)) ft tb
  have oe := step_unit ee zero sym total ((spin_quiet sym).mpr fe)
  have ue := (echo_agree r one xu oe).1 (fun i ei =>
    ⟨fun h => (echo_quiet sym norm ee fe ei fx (sym _ _ h)).elim,fun h => (zero i h).elim⟩)
  obtain ⟨b,eb,ub⟩ := echo_project sym norm zero ke (probe k u)
  have bval := unit k a b ke ⟨.inl (fun _ => Iff.rfl),ea,eb,x,u,fx,xa,ue,ux,ub⟩
  have bv := diag_unique r both de df bval av'
  exact fun i ki => (ub i ki).trans (bv i)

/-- Conversely, each geometric law is recovered from precisely
    its corresponding restricted test. No selected kernel is used. -/
theorem diag_laws (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (test : ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  constructor
  · rintro k a b ke ⟨_,ea,eb,t,x,ft,ta,xe,xt,xb⟩
    have tx := diag_unit r zero ee fe de df ft ((xe e (.inl (fun _ => Iff.rfl))).mpr ee) xt
    obtain ⟨v,av⟩ := total a
    have xv := test k t a x v ke (.inr ft) ea ta tx av
    have ev := diag_axis r ee fe both ea av
    have vb := echo_separate sym norm (sym _ _ ke) ev eb
      (fun i ki => (xv i ki).symm.trans (xb i ki))
    exact (diag_one r ee fe both de df ea eb).mpr (step_output av vb)
  rintro a b c u v ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ au cv
  have first := (diag_one r ee fe both de df ea au.2.2.1).mp au
  have last := (diag_one r ee fe both de df ec cv.2.2.1).mp cv
  obtain ⟨y,xy⟩ := total x
  have yu := (echo_agree r one xy first).1 xa
  have yv := test d x c y v de (.inl rfl) ec xc xy last
  exact ⟨au.2.2.1,eb,cv.2.2.1,t,y,ft,tb,yu,
    fun i fi => xy.elim fun _ h => (h.2.2.1 i fi).symm.trans (xt i fi),yv⟩

end

/-! ## RHExactAgreement -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k l p r s t u v x y z : X}
variable {A : X → X → Prop}

/-- Two independent readings separate rows as soon as every pair
    of distinct rows has just one direction of agreement. -/
theorem exact_two (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (et : Q e t) (off : ¬ Contact.A Q e f)
    (ex : Contact.Agree Q e x y) (fy : Contact.Agree Q f x y) : Contact.Row Q x y := by
  obtain ⟨k,u,ku,_,only⟩ := equalize x y
  rcases only e ex with row|ke
  · exact row
  exact (only f fy).resolve_right (fun kf => off ((echo_line sym p ku ke et f).mp kf))

/-- A missing contact gives two distinct representatives on one
    direction. Their common reading must be blank. -/
theorem exact_blank (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ij : Q i j) (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (miss : ¬ Q x y) : ∃ o, Origin Q o := by
  rcases echo_cases sym p ij x with z|⟨t,xt⟩
  · exact ⟨x,z⟩
  obtain ⟨v,xv,dirs,_⟩ := normalize_target sym p xt
  obtain ⟨a,xa,ya⟩ := project x y
  have va := local_incidence ((dirs a).mp (local_incidence xa))
  have diff (row : Contact.Row Q v a) := miss (sym _ _ ((ya x (.inl am_refl)).mpr
    ((row x).mp (sym _ _ xv))))
  obtain ⟨k,s,ks,same,_⟩ := equalize v a
  obtain ⟨o,ko,vo⟩ := project k v
  refine ⟨o,?_⟩
  intro b ob
  obtain ⟨l,ol,dir,_⟩ := normalize_target sym p ob
  have kl := (dir k).mp ko
  have vl := (vo l kl).mpr ol
  exact diff (ge_touch (frame_direction.mp va) vl ((same l kl).mp vl))

/-- Compare a live row with the blank. The equalizing direction
    is precisely its perpendicular, and conversely. -/
theorem exact_perp (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (zero : Origin Q o) (et : Q e t) :
    ∃ f s, Q f s ∧ ∀ x, Contact.A Q f x ↔ ∀ b, Contact.A Q e b → ¬ Q x b := by
  obtain ⟨f,s,fs,same,only⟩ := equalize e o
  have fe (x : X) (fx : Contact.A Q f x) (ex : Q e x) := zero x ((same x fx).mp ex)
  refine ⟨f,s,fs,fun x => ⟨fun fx b eb xb => echo_quiet sym p et fe eb fx (sym _ _ xb),?_⟩⟩
  intro quiet
  rcases echo_cases sym p et x with z|⟨r,xr⟩
  · exact .inr (fun ⟨l,_,xl⟩ => z l xl)
  have xo : Contact.Agree Q x e o := by
    intro l xl
    exact ⟨fun el => (echo_quiet sym p xr quiet xl (.inl am_refl) (sym _ _ el)).elim,fun ol => (zero l ol).elim⟩
  exact (only x xo).resolve_left (fun row => zero t ((row t).mp et))

end

/-! ## RHExactIncidence -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i k l p s t u v x y z : X}
variable {g : X}
variable {A : X → X → Prop}

/-- Every live direction has a reciprocal perpendicular. Its
    representative need not be a unit. -/
theorem exact_polar (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (zero : Origin Q o) (et : Q e t) :
    ∃ f s, Q f s ∧ ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) := by
  obtain ⟨f,s,fs,left⟩ := exact_perp sym p equalize zero et
  obtain ⟨g,u,gu,right⟩ := exact_perp sym p equalize zero fs
  have ge := (right e).mpr (fun i fi ei => (left i).mp fi e (.inl am_refl) (sym _ _ ei))
  exact ⟨f,s,fs,fun x => ⟨(echo_line sym p gu ge et x).symm.trans (right x),left x⟩⟩

/-- Either the common reading has a contact, or both inputs are
    on the perpendicular. The latter is excluded off a direction. -/
theorem exact_join (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (zero : Origin Q o) (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (a b : X) (off : ¬ Contact.A Q a b) : ∃ t, Q a t ∧ Q b t := by
  obtain ⟨k,s,ks,same,_⟩ := equalize a b
  obtain ⟨v,kv,av⟩ := project k a
  rcases echo_cases sym p ks v with z|⟨l,vl⟩
  · obtain ⟨f,t,ft,line⟩ := exact_perp sym p equalize zero ks
    have fa := (line a).mpr (fun i ki ai => z i ((av i ki).mp ai))
    have fb := (line b).mpr (fun i ki bi => z i ((av i ki).mp ((same i ki).mpr bi)))
    rcases echo_cases sym p ks a with blank|⟨u,au⟩
    · exact (off (.inr (fun ⟨i,ai,_⟩ => blank i ai))).elim
    exact (off ((echo_line sym p ft fa au b).mp fb)).elim
  obtain ⟨t,vt,dir,_⟩ := normalize_target sym p vl
  have kt := (dir k).mp kv
  have at' := (av t kt).mpr vt
  exact ⟨t,at',(same t kt).mp at'⟩

/-- Two distinct rows sharing a contact cannot both contact
    themselves. Otherwise the rows agree in both directions. -/
theorem exact_exception (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (ee : Q e e) (de : Q d e) (df : Q d f) (miss : ¬ Q e f) : ¬ Q d d := by
  intro dd
  have off (ed : Contact.A Q e d) := miss ((ge_touch (frame_direction.mp ed) ee de f).mpr df)
  have row := exact_two sym p equalize ee off
    ((frame_directional sym).mpr (rb_shift_meet sym ee de))
    ((frame_directional sym).mpr (rb_shift_meet sym (sym _ _ de) dd))
  exact miss ((row f).mpr df)

end

/-! ## RHSampleMove -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {a c i j k m s t v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- If an input and its image share a contact, their rows coincide.
    Follow the two shared tests backwards to fix the base row too. -/
theorem sample_moves (sym : ∀ x y, Q x y → Q y x) (h : KeepsShared Q a v)
    (av : ContactPath Q a v a v) (neq : ¬ Contact.Row Q a v)
    (kt : Q k t) (ky : ContactPath Q a v k y) : ¬ Q y t := by
  intro yt
  have same := ge_touch (frame_direction.mp ((ky.1 k).mp (.inl am_refl))) kt yt
  have m := shared_send sym h
  rcases ky.2 with ⟨blank,_⟩|⟨z,_,⟨_,i,_,ai,zi,_⟩,_,j,_,zj,kj,_⟩
  · exact blank t kt
  obtain ⟨c,zc⟩ := h.1 z
  have fix := inward_across sym m ky same zc kj zj
  exact neq (inward_across sym m zc fix av zi ai)

/-- A single change moving its base gives a live reference in
    the same direction that misses any specified positive entry. -/
theorem sample_move (sym : ∀ x y, Q x y → Q y x) (h : KeepsShared Q a v)
    (av : ContactPath Q a v a v) (neq : ¬ Contact.Row Q a v)
    (kt : Q k t) : ∃ y s, Contact.A Q k y ∧ Q y s ∧ ¬ Q y t := by
  have m := shared_send sym h
  obtain ⟨y,ky⟩ := h.1 k
  obtain ⟨s,ts⟩ := m.2.1 t
  exact ⟨y,s,(ky.1 k).mp (.inl am_refl),m.2.2.2.2 ky ts kt,sample_moves sym h av neq kt ky⟩

end

/-! ## RHSampleGap -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {a i j k s t v x y : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Read each contact backwards through its reported value. -/
theorem sample_symmetric (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) :
    ∀ x y, Q x y → Q y x := by
  intro x y xy
  obtain ⟨v,_,same,back⟩ := read x y y xy
  exact (same x (.inl am_refl)).mpr (back xy)

/-- The report at a contact supplies an internal contact. -/
theorem sample_target (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) (kt : Q k t) :
    ∃ v, Contact.A Q k v ∧ Q k v := by
  obtain ⟨v,kv,_,back⟩ := read k t t kt
  exact ⟨v,kv,sample_symmetric read _ _ (back kt)⟩

/-- Only ask for the first step, on two live rows with no common
    contact. The very same comparison takes the next step. -/
theorem sample_twice (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k)
    (kt : Q k t) (ys : Q y s) (off : ¬ ∃ i, Q k i ∧ Q y i) :
    ∃ a, ContactPath Q a k y a ∧ ContactPath Q a k a k ∧ KeepsShared Q a k := by
  obtain ⟨a,ya,h⟩ := gap k y t s kt ys off
  have ak := local_incidence ((ya.1 k).mp (.inr off))
  exact ⟨a,ya,normalize_second sym h ya ak ys,h⟩

/-- One missing diagonal gives a comparison moving every live
    row. Hence every live reference has a disjoint live partner. -/
theorem sample_partner (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x)
    (kt : Q k t) : ∃ y s, Q y s ∧ ¬ ∃ j, Q k j ∧ Q y j := by
  have sym := sample_symmetric read
  obtain ⟨v,xv,hit⟩ := sample_target read xi
  rcases xv with same|off
  · exact (miss ((same x).mp (sym _ _ hit))).elim
  obtain ⟨a,va,ax,h⟩ := sample_twice sym gap xi (sym _ _ hit) off
  have neq : ¬ Contact.Row Q a x := by
    intro same
    have fixed := inward_fixed sym h.1 (shared_send sym h) ax same va
    exact miss ((same x).mp ((fixed x).mp (sym _ _ hit)))
  obtain ⟨y,s,ky,ys,no⟩ := sample_move sym h ax neq kt
  refine ⟨y,s,ys,?_⟩
  rintro ⟨j,kj,yj⟩
  exact no ((ge_touch (frame_direction.mp ky) kj yj t).mp kt)

end

/-! ## RHReportDirection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {a i j k s t v x y : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Disjoint comparison already identifies the live directions.
    Neither representation nor normalization occurs here. -/
theorem report_direction (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k)
    (kt : Q k t) (ks : Contact.A Q k s) (si : Q s i) (j : X) :
    Contact.A Q k j ↔ Contact.A Q s j := by
  rcases ks with same|off
  · exact ⟨fun kj => local_incidence (frame_direction.mpr
        (am_along (frame_direction.mp (local_incidence kj)) (am_rev same))),
      fun sj => local_incidence (frame_direction.mpr
        (am_along (frame_direction.mp (local_incidence sj)) same))⟩
  obtain ⟨a,sa,ak,_⟩ := sample_twice sym gap kt si off
  have h := (sa.1 j).trans (ak.1 j)
  exact ⟨fun kj => local_incidence (h.mpr (local_incidence kj)),
    fun sj => local_incidence (h.mp (local_incidence sj))⟩

/-- Once two rows meet at a test, that test decides their entire
    reading along its direction. -/
theorem report_agree (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (kt : Q k t) (ks : Contact.A Q k s)
    (xs : Q x s) (vs : Q v s) : Contact.Agree Q k x v := by
  have h := (frame_directional sym).mpr (rb_shift_meet sym xs vs)
  exact fun i ki => h i ((report_direction sym gap kt ks (sym _ _ xs) i).mp ki)

/-- The previous reporting rule already implies point recognition.
    No gap or unit assumption is needed in this direction. -/
theorem report_recognize (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  intro k x
  refine ⟨fun row => ⟨.inl row,fun i _ => row i⟩,?_⟩
  rintro ⟨row|off,same⟩
  · exact row
  have blank (j : X) (kj : Q k j) : False := by
    obtain ⟨v,kv,hit⟩ := sample_target read kj
    exact off ⟨v,hit,(same v kv).mpr hit⟩
  exact fun i => same i (.inr (fun ⟨j,kj,_⟩ => blank j kj))

end

/-! ## RHReportSilent -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {o a i k s t v x y : X}
variable {h : X}
variable {A : X → X → Prop}

/-- If the direction has a contact with x, it suffices to
    find one internal contact of that test to report x. -/
theorem report_hit (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (kt : Q k t)
    (ks : Contact.A Q k s) (xs : Q x s) (sv : Contact.A Q s v) (hit : Q s v) :
    Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k) := by
  have same := report_agree sym gap kt ks xs (sym _ _ hit)
  exact ⟨(report_direction sym gap kt ks (sym _ _ xs) v).mpr sv,same,
    fun kx => (same k (.inl am_refl)).mp (sym _ _ kx)⟩

/-- Under point recognition, a direction silent on itself is blank.
    No reciprocity or path assumption is needed. -/
theorem report_silent (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (zero : ∀ t, ¬ Q o t) (none : ∀ i, Contact.A Q k i → ¬ Q k i) :
    ∀ t, ¬ Q k t := by
  have eq : Contact.Agree Q k o k :=
    fun i ki => ⟨fun h => (zero i h).elim,fun h => (none i ki h).elim⟩
  have ok := (point k o).mpr ⟨.inr (fun ⟨i,_,oi⟩ => zero i oi),eq⟩
  exact fun t kt => zero t ((ok t).mpr kt)

end

/-! ## RHReachReading -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k p s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Resolving one direction decides the individual contact. -/
theorem reach_contact (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (k x : X) : Q x k ∨ ¬ Q x k := by
  rcases resolve k x with ⟨i,h,xi⟩|⟨o,z,p⟩
  · rcases h with row|off
    · exact .inl ((rw_column sym row).mp xi)
    exact .inr (fun xk => off ⟨x,sym _ _ xk,sym _ _ xi⟩)
  exact .inr (fun xk => z k ((p k (.inl am_refl)).mp xk))

theorem reach_stable (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (nn : ¬ ¬ Contact.Row Q x y) :
    Contact.Row Q x y := by
  have go {a b : X} (h : ¬ ¬ Contact.Row Q a b) (i : X) (ai : Q a i) : Q b i := by
    rcases reach_contact sym resolve i b with bi|miss
    · exact bi
    exact (h (fun row => miss ((row i).mp ai))).elim
  exact fun i => ⟨go nn i,go (fun no => nn (fun row => no (am_rev row))) i⟩

theorem reach_cases (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) : ∀ x, Origin Q x ∨ ∃ t, Q x t := by
  intro x
  rcases resolve x x with ⟨i,_,xi⟩|⟨o,z,h⟩
  · exact .inr ⟨i,xi⟩
  exact .inl (report_silent point z (fun i xi a => z i ((h i xi).mp a)))

theorem reach_read (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (ks : Q k s) (kt : Contact.A Q k t) (xt : Q x t) (yt : Q y t) :
    Contact.Agree Q k x y := by
  have same := (frame_directional sym).mpr (rb_shift_meet sym xt yt)
  exact fun i ki => same i ((flat _ _ _ _ ks (sym _ _ xt) kt i).mp ki)

/-- Reproduce a reading along any direction meeting its reference.
    This uses only the contact transfer between live rows. -/
theorem reach_project (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (ki : Q k i) (x : X) :
    ∃ a, Contact.A Q i a ∧ Contact.Agree Q k x a := by
  rcases resolve k x with ⟨t,kt,xt⟩|⟨o,z,h⟩
  · obtain ⟨a,ia,ta⟩ := reg _ _ _ _ ki (sym _ _ xt) kt
    exact ⟨a,ia,reach_read sym flat ki kt xt (sym _ _ ta)⟩
  exact ⟨o,.inr (fun ⟨j,_,oj⟩ => z j oj),h⟩

theorem reach_self (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v) (ks : Q k s) (x : X) :
    ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a := by
  obtain ⟨v,kv,hit⟩ := target _ _ ks
  obtain ⟨a,va,xa⟩ := reach_project sym flat reg resolve hit x
  exact ⟨a,(flat _ _ _ _ ks (sym _ _ hit) kv a).mpr va,xa⟩

theorem reach_quiet (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (et : Q e t)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) : ¬ Q a b := by
  intro ab
  obtain ⟨i,bi,ei⟩ := reg _ _ _ _ ab et (local_incidence ea)
  have fi := local_incidence ((flat _ _ _ _ (sym _ _ ab) (sym _ _ ei) bi f).mp
    (local_incidence fb))
  exact fe i fi ei

theorem reach_off (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v) (et : Q e t)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b)
    (as' : Q a s) (bu : Q b u) : ¬ Contact.A Q a b := by
  intro ab
  obtain ⟨v,av,hit⟩ := target _ _ as'
  have af := (flat _ _ _ _ as' bu ab f).mpr (local_incidence fb)
  have fv := (flat _ _ _ _ as' (sym _ _ hit) av f).mp af
  exact reach_quiet sym flat reg et fe ea (local_incidence fv) hit

end

/-! ## RHFinishCross -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k l s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- A common reading of two live axis points must be positive.
    Otherwise its reference would be invisible to both axes. -/
theorem finish_joint (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (ee : Q e e) (fs : Q f s)
    (visible : ∀ x t, Q x t → (∀ b, Contact.A Q f b → ¬ Q x b) →
      (∀ b, Contact.A Q e b → ¬ Q x b) → False)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) (ai : Q a i) (bj : Q b j) :
    ∃ l, Q a l ∧ Q b l := by
  obtain ⟨k,t,kt,same⟩ := eq a b
  rcases resolve k a with ⟨l,kl,al⟩|⟨o,z,h⟩
  · exact ⟨l,al,(same l kl).mp al⟩
  have ak (u : X) (ku : Contact.A Q k u) (au : Q a u) := z u ((h u ku).mp au)
  have bk (u : X) (ku : Contact.A Q k u) (bu : Q b u) := ak u ku ((same u ku).mpr bu)
  exact (visible k t kt
    (fun u fu ku => reach_quiet sym flat reg bj bk ((flat _ _ _ _ fs bj fb u).mp fu)
      (.inl am_refl) (sym _ _ ku))
    (fun u eu ku => reach_quiet sym flat reg ai ak ((flat _ _ _ _ ee ai ea u).mp eu)
      (.inl am_refl) (sym _ _ ku))).elim

/-- Realize two specified readings without assuming the existence
    of a step. Blank inputs are handled on their own axes. -/
theorem finish_cross (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (ee : Q e e) (fs : Q f s)
    (visible : ∀ x t, Q x t → (∀ b, Contact.A Q f b → ¬ Q x b) →
      (∀ b, Contact.A Q e b → ¬ Q x b) → False)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) :
    ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b := by
  rcases cases a with za|⟨i,ai⟩
  · exact ⟨b,fun u eu => ⟨fun bu => (reach_quiet sym flat reg fs quiet fb eu bu).elim,
      fun au => (za u au).elim⟩,fun _ _ => Iff.rfl⟩
  rcases cases b with zb|⟨j,bj⟩
  · exact ⟨a,fun _ _ => Iff.rfl,fun u fu =>
      ⟨fun au => (reach_quiet sym flat reg fs quiet fu ea (sym _ _ au)).elim,
       fun bu => (zb u bu).elim⟩⟩
  obtain ⟨u,au,hit⟩ := target a i ai
  obtain ⟨v,bv,seen⟩ := target b j bj
  have eu := (flat _ _ _ _ ee ai ea u).mpr au
  have fv := (flat _ _ _ _ fs bj fb v).mpr bv
  obtain ⟨x,ux,vx⟩ := finish_joint sym flat reg resolve eq ee fs visible eu fv
    (sym _ _ hit) (sym _ _ seen)
  exact ⟨x,reach_read sym flat ee eu (sym _ _ ux) hit,
    reach_read sym flat fs fv (sym _ _ vx) seen⟩

end

/-! ## RHFinishOutput -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k q s t u v w x y z : X}
variable {A : X → X → Prop}

/-- Construct the final reading on the left using the original
    second coordinate. There is no need to find another one. -/
theorem finish_left (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cross : ∀ a b, Contact.A Q e a → Contact.A Q f b →
      ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b)
    (ke : Q k e) (eu : Contact.A Q e u) (read : CrossReading Q e f k a b z) :
    ∃ v, CrossReading Q e f k u b v := by
  obtain ⟨_,eb,_,t,_,ft,tb,_⟩ := read
  obtain ⟨y,yu,yt⟩ := cross u t eu ft
  obtain ⟨v,ev,yv⟩ := reach_project sym flat reg resolve ke y
  exact ⟨v,eu,eb,ev,t,y,ft,tb,yu,yt,yv⟩

/-- The right side always evaluates at a joint contact. -/
theorem finish_right (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cross : ∀ a b, Contact.A Q e a → Contact.A Q f b →
      ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b)
    (de : Q d e) (df : Q d f) (ea : Contact.A Q e a) :
    ∃ w, CrossReading Q e f d e a w := by
  obtain ⟨t,ft,at'⟩ := reach_project sym flat reg resolve df a
  obtain ⟨q,qe,qt⟩ := cross e t (.inl am_refl) ft
  obtain ⟨w,ew,qw⟩ := reach_project sym flat reg resolve de q
  exact ⟨w,.inl am_refl,ea,ew,t,q,ft,fun i di => (at' i di).symm,qe,qt,qw⟩

/-- Direct construction of the displacement at every joint contact.
    Neither evaluation order nor a selected solution is used here. -/
theorem finish_anchor (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cross : ∀ a b, Contact.A Q e a → Contact.A Q f b →
      ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b)
    (ee : Q e e) (de : Q d e) (df : Q d f) (x : X) :
    ∃ y, LocalAnchor Q e f d x y := by
  obtain ⟨a,ea,xa⟩ := reach_project sym flat reg resolve ee x
  obtain ⟨b,fb,xb⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
  obtain ⟨u,_,_,eu,t,c,ft,ta,ce,ct,cu⟩ := finish_right sym flat reg resolve cross de df ea
  obtain ⟨y,yu,yb⟩ := cross u b eu fb
  exact ⟨y,fun i fi => (xb i fi).trans (yb i fi).symm,a,t,c,u,ea,xa,ft,
    fun i di => (ta i di).symm,(ce e (.inl am_refl)).mpr ee,fun i fi => (ct i fi).symm,
    eu,fun i di => (cu i di).symm,yu⟩

/-- Completed agreement now implies equality of the two sets
    of possible answers, including all names of every answer. -/
theorem finish_complete (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cross : ∀ a b, Contact.A Q e a → Contact.A Q f b →
      ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b)
    (de : Q d e) (df : Q d f)
    (rule : ∀ k a b z u v w, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v →
      CrossReading Q e f d e z w → Contact.Row Q v w) :
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  intro k a b z u v ke az au
  obtain ⟨i,hi⟩ := finish_left sym flat reg resolve cross ke au.2.2.1 az
  obtain ⟨j,hj⟩ := finish_right sym flat reg resolve cross de df az.2.2.1
  exact ⟨fun hv => corner_name hj am_refl am_refl (am_rev (rule k a b z u v j ke az au hv hj)),
    fun hv => corner_name hi am_refl am_refl (rule k a b z u i v ke az au hi hv)⟩

end

/-! ## RHReachPin -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l p q s t u v x y z : X}
variable {A : X → X → Prop}

/-- If a direction has only one live row, so does each direction
    having a contact with it. -/
theorem reach_thin (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (thin : ∀ b j, Contact.A Q a b → Q b j → Contact.Row Q b a) (ab : Q a b) :
    ∀ c l, Contact.A Q b c → Q c l → Contact.Row Q c b := by
  intro c l bc cl
  obtain ⟨u,au,cu⟩ := reg _ _ _ _ (sym _ _ ab) cl bc
  have ua := thin _ _ au (sym _ _ cu)
  have ca := (rw_column sym ua).mp cu
  exact am_rev (ge_touch (frame_direction.mp bc) (sym _ _ ab) ca)

/-- One live point missing its diagonal excludes any such direction.
    A putative singleton would propagate across a common hit. If
    there were no hit the two directions would already coincide. -/
theorem reach_rich (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (thin : ∀ b j, Contact.A Q a b → Q b j → Contact.Row Q b a) : False := by
  obtain ⟨x,j,xj,no⟩ := bad
  obtain ⟨v,xv,hit⟩ := target _ _ xj
  have nope (only : ∀ b l, Contact.A Q x b → Q b l → Contact.Row Q b x) : False :=
    no ((only v x xv (sym _ _ hit) x).mp (sym _ _ hit))
  have ax : Contact.A Q a x := by
    right
    rintro ⟨t,at',xt⟩
    exact nope (reach_thin sym reg (reach_thin sym reg thin at') (sym _ _ xt))
  have xa := thin _ _ ax xj
  exact nope (fun b l xb bl => am_trans (thin b l
    (local_incidence (frame_direction.mpr (am_along (frame_direction.mp (local_incidence xb)) xa))) bl)
    (am_rev xa))

/-- A live row containing all contacts of a self-contacting mark
    must agree with the mark on the whole table. -/
theorem reach_pin (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (ee : Q e e)
    (xe : Q x e) (keep : ∀ k, Q k e → Q k x) : Contact.Row Q x e := by
  apply reach_stable sym resolve
  intro no
  apply reach_rich (a:=x) sym reg target bad
  intro b j xb bj
  rcases xb with same|off
  · exact same
  have eb : Contact.A Q e b := .inr (fun ⟨t,et,bt⟩ =>
    off ⟨t,sym _ _ (keep t (sym _ _ et)),bt⟩)
  have ex := (flat _ _ _ _ ee bj eb x).mpr (local_incidence (.inr off))
  exact (no (am_rev (ge_touch (frame_direction.mp ex) ee xe))).elim

theorem reach_unique (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v) (zero : Origin Q o) (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (rule : ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (a u v : X) (au : CrossReading Q e f d e a u)
    (av : CrossReading Q e f d e a v) : Contact.Row Q u v := by
  have ea := au.2.1
  have blank (k : X) : Contact.A Q k o := .inr (fun ⟨i,_,oi⟩ => zero i oi)
  have ao : CrossReading Q e f e a o a :=
    ⟨ea,blank e,ea,o,a,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun t ft => ⟨fun hit => (reach_quiet sym flat reg ee fe ea ft hit).elim,fun hit => (zero t hit).elim⟩,
      fun _ _ => Iff.rfl⟩
  obtain ⟨eu,_,ev,_,_,_,_,xu,_,xv⟩ := (rule e a o a u v ee ao au).mpr av
  have go {p q j : X} (ep : Contact.A Q e p) (eq' : Contact.A Q e q)
      (same : Contact.Agree Q e p q) (pj : Q p j) : Contact.Row Q p q := by
    obtain ⟨i,pi',hit⟩ := target _ _ pj
    have line := flat _ _ _ _ ee pj ep
    exact ge_touch (frame_direction.mp ((line q).mp eq')) hit ((same i ((line i).mpr pi')).mp hit)
  have same : Contact.Agree Q e u v := fun t et => (xu t et).symm.trans (xv t et)
  exact fun j => ⟨fun uj => (go eu ev same uj j).mp uj,
    fun vj => (go ev eu (fun t et => (same t et).symm) vj j).mp vj⟩

end

/-! ## RHFinishBack -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l p q r s t u v w x y z : X}
variable {A : X → X → Prop}

/-- Recover the cell comparison directly from the old set equality.
    No witnesses for the missing sides are assumed here. -/
theorem finish_back (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (zero : Origin Q o) (ee : Q e e) (whole : WholeReading Q e)
    (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q := by
  intro f d quiet de df k x y p q t s ke pe qe ft fs xy pt qs dt dp ds
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,xa⟩ := total e x
  obtain ⟨l,fl,xl⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
  obtain ⟨b,rb⟩ := total k l
  obtain ⟨z,xz⟩ := total k x
  obtain ⟨u,yu⟩ := total e y
  obtain ⟨v,yv⟩ := total k y
  obtain ⟨w,qw⟩ := total d q
  have r := law f d quiet de df
  have fe (i : X) (fi : Contact.A Q f i) (ei : Q e i) :=
    reach_quiet sym flat reg (sym _ _ df) quiet fi (.inl am_refl) (sym _ _ ei)
  have az : CrossReading Q e f k a b z :=
    ⟨xa.1,rb.1,xz.1,l,x,fl,((tag k l b ke).mp rb).2,((tag e x a ee).mp xa).2,xl,
      ((tag k x z ke).mp xz).2⟩
  have au : CrossReading Q e f d e a u :=
    ⟨.inl am_refl,xa.1,yu.1,t,p,ft,
      ((tag d t a de).mp (raw_of_match sym ee run xa.1 (raw_chain dt xa.2.1))).2,
      reach_read sym flat ee (.inl am_refl) pe ee,pt,
      ((tag d p u de).mp (raw_of_match sym ee run yu.1 (raw_chain dp yu.2.1))).2⟩
  have uv : CrossReading Q e f k u b v :=
    ⟨yu.1,rb.1,yv.1,l,y,fl,((tag k l b ke).mp rb).2,((tag e y u ee).mp yu).2,
      fun i fi => (xy i fi).symm.trans (xl i fi),((tag k y v ke).mp yv).2⟩
  have zw : CrossReading Q e f d e z w :=
    ⟨.inl am_refl,xz.1,qw.1,s,q,fs,
      ((tag d s z de).mp (raw_of_match sym ee run xz.1 (raw_chain ds xz.2.1))).2,
      reach_read sym flat ee (.inl am_refl) qe ee,qs,((tag d q w de).mp qw).2⟩
  have vw := reach_unique sym flat reg target zero ee fe r z v w ((r k a b z u v ke az au).mp uv) zw
  exact raw_chain (reread_rename sym ee run yv vw).2.1 (raw_flip qw.2.1)

end

/-! ## RHReachUnit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k n s t u v x y z : X}
variable {A : X → X → Prop}

/-- A silent reading at f and a contact with e force the entire
    row of e. Use both orders only at the blank input. -/
theorem reach_fix (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xe : Q x e)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) : Contact.Row Q x e := by
  apply reach_pin sym flat reg target bad resolve ee xe
  intro k ke
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  have blank (i : X) : Contact.A Q i o := .inr (fun ⟨j,_,oj⟩ => zero j oj)
  obtain ⟨v,ev,xv⟩ := reach_project sym flat reg resolve ke x
  have read : CrossReading Q e f k e o v :=
    ⟨.inl am_refl,blank e,ev,o,x,blank f,fun _ _ => Iff.rfl,
      reach_read sym flat ee (.inl am_refl) xe ee,
      fun i fi => ⟨fun xi => (silent i fi xi).elim,fun oi => (zero i oi).elim⟩,xv⟩
  have ve : Contact.Row Q v e := by
    apply reach_stable sym resolve
    intro no
    apply reach_off sym flat reg target ee fe (.inl am_refl) (.inl am_refl) ee fs
    right
    rintro ⟨d,ed,fd⟩
    have rule := law f d quiet (sym _ _ ed) (sym _ _ fd)
    have empty : CrossReading Q e f k o o o :=
      ⟨blank e,blank e,blank e,o,o,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
        fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    have one : CrossReading Q e f d e o e := corner_one zero fe
    exact no (reach_unique sym flat reg target zero ee fe rule o v e
      ((rule k o o o e v ke empty one).mp read) one)
  exact sym _ _ ((xv k (.inl am_refl)).mpr ((ve k).mpr (sym _ _ ke)))

/-- In a direction silent on the first unit, the points having
    no contact with that direction either miss the first direction
    entirely or belong to it. -/
theorem reach_axis (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (silent : ∀ b, Contact.A Q f b → ¬ Q x b)
    (ea : Contact.A Q e a) (xa : Q x a) : Contact.A Q e x := by
  obtain ⟨y,xy,ey⟩ := reg _ _ _ _ (sym _ _ xa) ee (local_incidence ea)
  have ye := sym _ _ ey
  have row := reach_fix sym flat reg target bad resolve zero ee law quiet fs ye
    (fun _ fb => reach_quiet sym flat reg xa silent xy fb)
  exact local_incidence (frame_direction.mpr (am_along (frame_direction.mp xy) row))

/-- Equalize d with the blank. Its silent reference must see the
    unit, otherwise d is the unit but also meets a silent point.
    The resulting witness is the only inverse needed here. -/
theorem reach_inverse (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (de : Q d e) (df : Q d f) :
    ∃ n, CrossReading Q e f d e n o := by
  obtain ⟨k,t,kt,same⟩ := eq d o
  have silent (b : X) (kb : Contact.A Q k b) (db : Q d b) := zero b ((same b kb).mp db)
  rcases resolve e k with ⟨i,ei,ki⟩|⟨a,z,ka⟩
  · obtain ⟨x,kx,ex⟩ := reg _ _ _ _ (sym _ _ ki) ee (local_incidence ei)
    have xo : Contact.Agree Q d x o := fun b db =>
      ⟨fun xb => (reach_quiet sym flat reg de silent db kx (sym _ _ xb)).elim,fun ob => (zero b ob).elim⟩
    obtain ⟨u,fu,xu⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
    obtain ⟨n,en,un⟩ := reach_project sym flat reg resolve de u
    exact ⟨n,.inl am_refl,en,.inr (fun ⟨j,_,oj⟩ => zero j oj),u,x,fu,un,
        reach_read sym flat ee (.inl am_refl) (sym _ _ ex) ee,xu,xo⟩
  have row := reach_fix sym flat reg target bad resolve zero ee law
    (fun b eb kb => z b ((ka b eb).mp kb)) kt de silent
  exact (quiet e (.inl am_refl) (sym _ _ ((row f).mp df))).elim

end

/-! ## RHReachSilence -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k n s t u v x y z : X}
variable {A : X → X → Prop}

/-- A live point cannot be silent at both e and a live f silent
    there. A hypothetical common hit with e would realize the
    reading (blank, blank, unit). Composing at the inverse makes
    blank and unit the same row. Both auxiliary hits enter only
    inside a proof of False. -/
theorem reach_double (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xt : Q x t)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) (miss : ∀ b, Contact.A Q e b → ¬ Q x b) : False := by
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  apply reach_off sym flat reg target fs quiet (.inl am_refl) (.inl am_refl) fs ee
  right
  rintro ⟨d,fd,ed⟩
  have de := sym _ _ ed
  have df := sym _ _ fd
  obtain ⟨n,inv⟩ := reach_inverse sym flat reg target bad resolve zero ee law eq quiet de df
  have rule := law f d quiet de df
  apply reach_off sym flat reg target xt miss (.inl am_refl) (.inl am_refl) xt ee
  right
  rintro ⟨k,xk,ek⟩
  have ke := sym _ _ ek
  have blank (i : X) : Contact.A Q i o := .inr (fun ⟨j,_,oj⟩ => zero j oj)
  have id : CrossReading Q e f k n o n :=
    ⟨inv.2.1,blank e,inv.2.1,o,n,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun i fi => ⟨fun ni => (reach_quiet sym flat reg ee fe inv.2.1 fi ni).elim,
        fun oi => (zero i oi).elim⟩,fun _ _ => Iff.rfl⟩
  have flip : CrossReading Q e f k o o e :=
    ⟨blank e,blank e,.inl am_refl,o,x,blank f,fun _ _ => Iff.rfl,
      fun i ei => ⟨fun xi => (miss i ei xi).elim,fun oi => (zero i oi).elim⟩,
      fun i fi => ⟨fun xi => (silent i fi xi).elim,fun oi => (zero i oi).elim⟩,
      reach_read sym flat ke (.inl am_refl) xk ek⟩
  have oe := reach_unique sym flat reg target zero ee fe rule n o e inv
    ((rule k n o n o e ke id inv).mp flip)
  exact zero e ((oe e).mpr ee)

/-- The live points silent at a live silent reference f are
    exactly those on the marked direction. -/
theorem reach_polar (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xt : Q x t) :
    Contact.A Q e x ↔ ∀ b, Contact.A Q f b → ¬ Q x b := by
  constructor
  · exact fun ex b fb xb => reach_quiet sym flat reg fs quiet fb ex (sym _ _ xb)
  intro silent
  rcases resolve e x with ⟨a,ea,xa⟩|⟨u,z,xu⟩
  · exact reach_axis sym flat reg target bad resolve zero ee law quiet fs silent ea xa
  exact (reach_double sym flat reg target bad resolve zero ee law eq quiet fs xt silent
    (fun b eb xb => z b ((xu b eb).mp xb))).elim

/-- Resolve a common reading with any live point on the marked
    direction. Silence forces both points onto that direction. -/
theorem reach_fork (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) (ea : Contact.A Q e a) (ai : Q a i) (xt : Q x t) :
    (∃ j, Q a j ∧ Q x j) ∨ Contact.A Q e x := by
  obtain ⟨f,s,fs,same⟩ := eq a x
  rcases resolve f a with ⟨b,fb,ab⟩|⟨u,z,au⟩
  · exact .inl ⟨b,ab,(same b fb).mp ab⟩
  have quiet (b : X) (fb : Contact.A Q f b) (ab : Q a b) := z b ((au b fb).mp ab)
  have miss (b : X) (eb : Contact.A Q e b) (hit : Q f b) :=
    reach_quiet sym flat reg ai quiet ((flat _ _ _ _ ee ai ea b).mp eb)
      (.inl am_refl) (sym _ _ hit)
  exact .inr ((reach_polar sym flat reg target bad resolve zero ee law eq miss fs xt).mpr
    (fun b fb xb => quiet b fb ((same b fb).mpr xb)))

end

/-! ## RHSampleCycle -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {a b i j k l m r s t u v x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- A path in each direction closes a four-step circuit at a.
    The last step reaches every row, giving routes from k even
    though no comparison at equal rows was requested. -/
theorem sample_cycle (sym : ∀ x y, Q x y → Q y x)
    (h : KeepsShared Q a k) (ya : ContactPath Q a k y a) (ak : ContactPath Q a k a k)
    (g : KeepsShared Q b y) (kb : ContactPath Q b y k b) (by' : ContactPath Q b y b y)
    (x : X) : ContactPath Q k k x x := by
  have l := shared_send sym h
  have r := shared_send sym g
  have m := inward_chain (inward_chain l (inward_chain r r)) l
  obtain ⟨u,xu⟩ := h.1 x
  obtain ⟨i,ui⟩ := g.1 u
  obtain ⟨j,ij⟩ := g.1 i
  obtain ⟨v,jv⟩ := h.1 j
  have same := inward_fixed sym h.1 m (a:=a) ⟨y,⟨k,ak,b,kb,by'⟩,ya⟩ am_refl
    (x:=x) (u:=v) ⟨j,⟨u,xu,i,ui,ij⟩,jv⟩
  exact normalize_route (inward_name jv (am_rev same)) am_refl

/-- Construct coverage at each live reference from disjoint pairs. -/
theorem sample_cover (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x)
    (kt : Q k t) : ∀ z, ContactPath Q k k z z := by
  have sym := sample_symmetric read
  obtain ⟨y,s,ys,off⟩ := sample_partner read gap xi miss kt
  obtain ⟨a,ya,ak,h⟩ := sample_twice sym gap kt ys off
  obtain ⟨b,kb,by',g⟩ := sample_twice sym gap ys kt
    (fun ⟨j,yj,kj⟩ => off ⟨j,kj,yj⟩)
  exact sample_cycle sym h ya ak g kb by'

/-- A path based at an unchanged reference is the identity on rows. -/
theorem sample_identity (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ z, ContactPath Q k k z z) : KeepsShared Q k k := by
  refine ⟨fun z => ⟨z,cover z⟩,?_⟩
  intro x y t u v xt yt xu yv
  have id := repeat_paired.mpr (sc_refl Q)
  exact ⟨t,fun _ kt => kt,(incidence_unique sym id rfl rfl xu t).mp xt,
    (incidence_unique sym id rfl rfl yv t).mp yt⟩

/-- Complete the comparison on all live aligned pairs, including
    repeated names. The endpoint belongs to its initial direction. -/
theorem sample_complete (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x)
    (kt : Q k t) (ys : Q y s) (ky : Contact.A Q k y) :
    ∃ a, ContactPath Q a k y a ∧ ContactPath Q a k a k ∧ KeepsShared Q a k := by
  have sym := sample_symmetric read
  rcases ky with same|off
  · have cover := sample_cover read gap xi miss kt
    exact ⟨k,inward_name (cover y) same,cover k,sample_identity sym cover⟩
  exact sample_twice sym gap kt ys off

/-- Transfer a live pair to the internal contact and normalize. -/
theorem sample_normal (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x) : Normalizes Q := by
  rintro k y ky ⟨t,kt⟩ ⟨s,ys⟩
  obtain ⟨v,kv,hit⟩ := sample_target read kt
  have vk := sample_symmetric read _ _ hit
  obtain ⟨a,va,ak,_⟩ := sample_complete read gap xi miss kt vk kv
  have vy := local_incidence ((va.1 y).mpr ((ak.1 y).mpr (local_incidence ky)))
  obtain ⟨b,yb,bv,g⟩ := sample_complete read gap xi miss vk ys vy
  exact ⟨b,v,(bv.1 b).mp (.inl am_refl),hit,g,yb⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
