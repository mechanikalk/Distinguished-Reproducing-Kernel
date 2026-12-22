import InternalFoundation

set_option autoImplicit false
set_option genInjectivity false

-- Directions
namespace Contact
variable {X : Type} (Q : X → X → Prop)

/-- Two names have the same row. -/
def Row (x y : X) := ∀ t, Q x t ↔ Q y t


/-- (4) The direction determined by k. -/
def A (k x : X) := Row Q x k ∨ ¬ ∃ t, Q k t ∧ Q x t


/-- (5) Agreement in that direction. -/
def Agree (k x y : X) := ∀ t, A Q k t → (Q x t ↔ Q y t)


/-- All directional readings together recover exactly the original row agreement. -/
theorem whole (x y : X) : Row Q x y ↔ ∀ k, Agree Q k x y := by
  constructor
  · exact fun r _ t _ => r t
  · exact fun readings t => readings t t (.inl (fun _ => Iff.rfl))

end Contact

-- RHRepeatReading
namespace Contact
variable {X : Type} (Q : X → X → Prop)

/-- Move the names in each direction onto themselves. -/
def Motion (H : X → X → Prop) :=
  (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧
    ∀ {x u}, H x u → ∀ k, A Q k x ↔ A Q k u


/-- Change both inputs while retaining the whole contact table. -/
def Paired (H G : X → X → Prop) :=
  Motion Q H ∧ Motion Q G ∧ ∀ {x y u v}, H x u → G y v → (Q x y ↔ Q u v)


/-- Compare two cells by applying the same tests to their first inputs. -/
def Match (x y u v : X) :=
  ∀ H G, Paired Q H G → ∀ i j, H x i → H u j → (Q i y ↔ Q j v)


/-- Every live reference comparison is itself the comparison
    of what a detectable cell reports in opposite orders.
    The two readings and the new cell are all internal to Q. -/
def Reproduce (e : X) :=
  ∀ a, A Q e a → (∀ t, ¬ Q a t) ∨
    ∃ x y u v, A Q e u ∧ A Q e v ∧
      Match Q x y e u ∧ Match Q y x e v ∧ Match Q e a v u ∧
      ∃ H G i, Paired Q H G ∧ H y i ∧ Q i x

end Contact

-- RHViews
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
variable {X : Type}

/-- Complete rows visible in direction k, computed in the table itself. -/
def VisibleRows (Q : X → X → Prop) (k : X) (p : X → Prop) : Prop :=
  ∃ x, Contact.A Q k x ∧ ∀ t, Q x t ↔ p t


/-- The sets of row and column readings agree in every direction. -/
def SameViews (Q R : X → X → Prop) : Prop :=
  (∀ k p, VisibleRows Q k p ↔ VisibleRows R k p) ∧
  (∀ k p, VisibleRows (fun a b => Q b a) k p ↔ VisibleRows (fun a b => R b a) k p)


/-- Joint projection uses a direction on which f is silent and k is not.
    There is no prescribed positive entry for the reading by k. -/
def ActiveLink (Q : X → X → Prop) (x y u v : X) : Prop :=
  ∀ B : X → X → Prop,
    (∀ e, Q e e → ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
      ∀ k r s a b, ¬ (∀ t, Contact.A Q e t → ¬ Q k t) → Contact.Agree Q f r s →
        Contact.A Q e a → Contact.A Q e b →
        Contact.Agree Q k r a → Contact.Agree Q k s b → (B r s ↔ B a b)) →
    (B x y ↔ B u v)


/-- Read R at x and look up the same complete row of Q in S.
    The match may have many names. The resulting entry is unambiguous. -/
def ReadThrough (Q R S : X → X → Prop) (x y : X) : Prop :=
  ∃ i, (∀ a, R x a ↔ Q i a) ∧ S i y

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReadingFamily
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f : X}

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

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBareInput
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile (IntrinsicSum)
open Concise.NativeIncidencePlane (Origin)
variable {X : Type}

/-- The response to p is read by moving a single comparison.
    The same change sends u to x and p to v. Only the two contacts
    u with y and v with the test point are inspected. -/
def ContactProduct (Q : X → X → Prop) (x y p z : X) :=
  ∀ t, Q z t ↔ ∃ H G u v, Contact.Paired Q H G ∧
    H u x ∧ H p v ∧ Q u y ∧ Q v t


/-- Apply the two contact products and add each response once.
    This construction has no mark, frame or signed coordinate. -/
def ContactColumn (Q : X → X → Prop) (x y u v : X) :=
  ∃ a b c, ContactProduct Q u y x a ∧ IntrinsicSum Q u a b ∧
    ContactProduct Q x y b c ∧ IntrinsicSum Q b c v


/-- Apply the two crossed products to a point and compare their
    outputs by addition. All four points are arbitrary. -/
def ContactMinor (Q : X → X → Prop) (u v k l p z : X) :=
  ∃ r s t h, ContactProduct Q v l p r ∧ ContactProduct Q u k r s ∧
    ContactProduct Q v k p t ∧ ContactProduct Q u l t h ∧ IntrinsicSum Q h z s


/-- Only contact products, addition and a witnessed contact are
    needed to compare the incoming and outgoing oriented areas. -/
def ContactArea (Q : X → X → Prop) (x y p z : X) :=
  ∃ u v k l i j r s, ContactColumn Q x y u i ∧ ContactColumn Q x y v j ∧
    ContactMinor Q u v k l r s ∧ (∃ a, Q s a) ∧
    ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFrameShift
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- Transpose the probe itself to swap the two inputs exactly. -/
theorem frame_swap (h : IntrinsicSum Q x y z) : IntrinsicSum Q y x z := by
  obtain ⟨T,p,xyz⟩ := h
  refine ⟨fun a b => T b a,⟨fun a b => p.total b a,?_,?_⟩,xyz⟩
  · intro o zero a
    exact ⟨(p.zero zero a).2,(p.zero zero a).1⟩
  intro k a b c d i j nk ab cd ca db
  exact p.compatible nk cd ab ca db

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFrameDirection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- The direction in (4) includes every name of a point. -/
theorem frame_direction : Contact.A Q k x ↔ Aligned Q k x := by
  constructor
  · rintro (same|apart)
    · exact ⟨k,.inl rfl,fun t => (same t).symm⟩
    exact ⟨x,.inr apart,fun _ => Iff.rfl⟩
  rintro ⟨z,rfl|apart,row⟩
  · exact .inl (fun t => (row t).symm)
  exact .inr (fun ⟨t,kt,xt⟩ => apart ⟨t,kt,(row t).mpr xt⟩)


/-- Symmetry lets a repeated name be substituted in the second slot. -/
theorem frame_directional (sym : ∀ a b, Q a b → Q b a) :
    Contact.Agree Q k x y ↔ Same Q k x y := by
  constructor
  · exact fun h t r => h t (frame_direction.mpr ⟨t,r,fun _ => Iff.rfl⟩)
  intro h t a
  obtain ⟨z,r,row⟩ := frame_direction.mp a
  have eq (b : X) : Q b z ↔ Q b t :=
    ⟨fun bz => sym t b ((row b).mp (sym b z bz)),fun bt => sym z b ((row b).mpr (sym b t bt))⟩
  exact (eq x).symm.trans ((h z r).trans (eq y))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRepeatTest
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem repeat_motion : Contact.Motion Q H ↔ LineMotion Q H := by
  constructor
  · exact fun m => ⟨m.1,m.2.1,fun h k =>
      frame_direction.symm.trans ((m.2.2 h k).trans frame_direction)⟩
  exact fun m => ⟨m.1,m.2.1,fun h k =>
    frame_direction.trans ((m.2.2 h k).trans frame_direction.symm)⟩


theorem repeat_paired : Contact.Paired Q H G ↔ sc_pair Q H G :=
  ⟨fun p => ⟨repeat_motion.mp p.1,repeat_motion.mp p.2.1,p.2.2⟩,
    fun p => ⟨repeat_motion.mpr p.1,repeat_motion.mpr p.2.1,p.2.2⟩⟩


/-- For the two readings taken at e, the cell in the opposite order
    has the same value as the original forward reading. -/
theorem repeat_opposite (comm : hs_pair_order Q)
    (pair : sc_pair Q H G) (eu : H e u) (ve : G v e) :
    Contact.Match Q u e e v := by
  intro A B p i j ui ej
  have move := repeat_paired.mp p
  obtain ⟨b,jb⟩ := pair.1.1 j
  have row := comm pair move eu ui ej jb
  exact (row e).trans (pair.2.2 jb ve).symm


/-- Comparing backwards and forwards recovers the reading at the
    endpoint. Only commutation of the paired actions on rows is used. -/
theorem repeat_read (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (pair : sc_pair Q H G) (ve : G v e) (ua : H u a) :
    Contact.Match Q e a v u := by
  intro A B p i j ei vj
  obtain ⟨b,jb⟩ := pair.2.1.1 j
  have row := comm (sc_swap sym pair) (repeat_paired.mp p) ve ei vj jb
  exact (row a).trans ((sc_swap sym pair).2.2 jb ua).symm

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRepeatReverse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A positive test in one order supplies a test in the other
    order by transporting contact across its partner. -/
theorem repeat_reverse (sym : ∀ x y, Q x y → Q y x)
    (pair : sc_pair Q H G) (yi : H y i) (ix : Q i x)
    (read : Contact.Match Q x y e u) (ub : H u b) : Q b e := by
  obtain ⟨j,jx⟩ := pair.2.1.2.1 x
  obtain ⟨k,ke⟩ := pair.2.1.2.1 e
  have inv := repeat_paired.mpr (rb_shift_back (sc_swap sym pair))
  have jy := sym _ _ ((pair.2.2 yi jx).mpr ix)
  have ku := (read _ _ inv j k jx ke).mp jy
  exact (pair.2.2 ub ke).mp (sym _ _ ku)


/-- No action on u or v is specified by the return rule. Recover
    both actions by matching contacts on the line through e. -/
theorem repeat_legs (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (eu : Contact.A Q e u) (ev : Contact.A Q e v)
    (left : Contact.Match Q x y e u) (right : Contact.Match Q y x e v)
    (hit : ∃ H G i, Contact.Paired Q H G ∧ H y i ∧ Q i x) :
    ∃ H G, sc_pair Q H G ∧ H e u ∧ G v e := by
  obtain ⟨H,G,i,p,yi,ix⟩ := hit
  have pair := repeat_paired.mp p
  obtain ⟨b,ub⟩ := pair.1.1 u
  obtain ⟨c,ec⟩ := pair.2.1.1 e
  obtain ⟨d,ed⟩ := pair.1.1 e
  have be := repeat_reverse sym pair yi ix left ub
  have dv := (right _ _ p i d yi ed).mp ix
  have dc := (pair.2.2 ed ec).mp loop
  have eb := (pair.1.2.2 ub e).mp (frame_direction.mp eu)
  have vc := (pair.2.1.2.2 ec v).mp (total_aligned_flip (frame_direction.mp ev))
  have bRow := ge_touch (total_aligned_flip eb) be loop
  have cRow := ge_touch (total_aligned_flip vc) (sym _ _ dc) (sym _ _ dv)
  obtain ⟨U,p',us⟩ := ge_saturate pair
  obtain ⟨V,p'',vs⟩ := ge_saturate (sc_swap sym p')
  exact ⟨_,_,rb_shift_back (sc_swap sym p''),us _ _ _ ub bRow,vs _ _ _ ec cRow⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRepeatForce
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Return alone supplies a contact common to a and a second image
    of e. This proof needs just one implication at one paired test. -/
theorem repeat_cell (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (pair : sc_pair Q H G) (eu : H e u) (ve : G v e)
    (read : Contact.Match Q e a v u) (ub : H u b) : ∃ t, Q a t ∧ Q b t := by
  obtain ⟨z,ez⟩ := pair.2.1.1 e
  obtain ⟨t,zt⟩ := pair.2.1.1 z
  have g := sc_swap sym pair
  have test := read _ _ (repeat_paired.mpr (sc_join g g)) t z ⟨z,ez,zt⟩ ⟨e,ve,ez⟩
  have uz := (pair.2.2 eu ez).mp loop
  exact ⟨t,sym _ _ (test.mpr (sym _ _ uz)),(pair.2.2 ub zt).mp uz⟩


/-- The common contact forces agreement on the entire row.
    Repeated motion and even its endpoint are conclusions. -/
theorem repeat_twice (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (ea : Aligned Q e a) (pair : sc_pair Q H G) (eu : H e u) (ve : G v e)
    (read : Contact.Match Q e a v u) (ub : H u b) : SameRow Q b a := by
  obtain ⟨t,at',bt⟩ := repeat_cell sym loop pair eu ve read ub
  have ae := total_aligned_flip ea
  have ab := (pair.1.2.2 ub a).mp ((pair.1.2.2 eu a).mp ae)
  exact ge_touch (total_aligned_flip ab) bt at'


/-- No frame, arithmetic, root, prescribed origin or decidability. -/
theorem repeat_witness (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H G u v, sc_pair Q H G ∧ H e u ∧ G v e ∧ H u a ∧ Contact.Match Q e a v u := by
  intro a ea
  rcases run a (frame_direction.mpr ea) with zero|⟨x,y,u,v,au,av,xy,yx,read,hit⟩
  · exact .inl zero
  obtain ⟨H,G,pair,eu,ve⟩ := repeat_legs sym loop au av xy yx hit
  obtain ⟨b,ub⟩ := pair.1.1 u
  have row := repeat_twice sym loop ea pair eu ve read ub
  obtain ⟨U,q,sat⟩ := ge_saturate pair
  exact .inr ⟨U,G,u,v,q,sat _ _ _ eu am_refl,ve,sat _ _ _ ub row,read⟩


theorem repeat_roots (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G u, sc_pair Q H G ∧ H e u ∧ H u a := by
  intro a ea
  rcases repeat_witness sym loop run a ea with z|⟨H,G,u,_,p,eu,_,ua,_⟩
  · exact .inl z
  exact .inr ⟨H,G,u,p,eu,ua⟩


theorem repeat_closure (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) : hs_axis_closure Q e :=
  hs_roots_close sym (repeat_roots sym loop run)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRepeatSupply
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Reproduce a live comparison by a cell in the reference row.
    The inverse motion explicitly detects the reversed reading. -/
theorem repeat_supply (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (comm : hs_pair_order Q)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G u, sc_pair Q H G ∧ H e u ∧ H u a) :
    Contact.Reproduce Q e := by
  intro a ea
  rcases roots a (frame_direction.mp ea) with z|⟨H,G,u,p,eu,ua⟩
  · exact .inl z
  obtain ⟨v,ve⟩ := p.2.1.2.1 e
  have ru := (p.1.2.2 eu e).mp am_unit
  have rv := (p.2.1.2.2 ve e).mpr am_unit
  have first : Contact.Match Q e u e u := fun _ _ q _ _ h j =>
    sc_row (repeat_paired.mp q) h j u
  exact .inr ⟨e,u,u,v,frame_direction.mpr ru,frame_direction.mpr rv,
    first,repeat_opposite comm p eu ve,repeat_read sym comm p ve ua,
    _,_,e,repeat_paired.mpr (rb_shift_back p),eu,loop⟩


/-- In the presence of a perpendicular motion and a slide, crossing
    closure recovers the return law. Its converse uses neither. -/
theorem repeat_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e) :
    Contact.Reproduce Q e ↔ hs_axis_closure Q e := by
  refine ⟨repeat_closure sym loop,?_⟩
  intro closed
  have ne : ¬ Origin Q e := fun z => z e loop
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have quiet : sx_quiet Q e f := fun t et => hs_perp_line rot fe (rw_align et)
  have off := ge_off sym nf quiet
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_closure_axes zero sym closed al
  have comm : hs_pair_order Q :=
    fun p q h i j k => hs_pencil_commute sym rot fe zero slide oe axes off p q h i j k
  exact repeat_supply sym loop comm (hs_closure_roots sym rot fe zero slide oe off ne closed)


/-- On the face where the unit contacts itself the only remaining
    condition here is the separately displayed geometric base. -/
theorem repeat_support (loop : Q e e) :
    (∃ K L, rax_solution Q e K L) ↔
    Contact.Reproduce Q e ∧ ∃ o f R N, hs_frame_base Q e o f R N := by
  apply Iff.trans hs_frame_support.symm
  constructor
  · rintro ⟨o,f,R,N,base,closed⟩
    have copy := base
    obtain ⟨sym,z,_,rot,fe,slide,oe,_⟩ := copy
    exact ⟨(repeat_iff sym loop rot fe z slide oe).mpr closed,o,f,R,N,base⟩
  rintro ⟨run,o,f,R,N,base⟩
  exact ⟨o,f,R,N,base,repeat_closure base.1 loop run⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactRadial
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The reference direction is reached by a paired change for each
    live value. This only uses the motion obtained from a comparison. -/
theorem contact_reach (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Aligned Q e a) :
    Origin Q a ∨ ∃ H G, sc_pair Q H G ∧ H e a := by
  rcases repeat_roots sym loop run a ea with z|⟨H,G,u,h,eu,ua⟩
  · exact .inl z
  exact .inr ⟨_,_,sc_join h h,u,eu,ua⟩


/-- Extend placement at a contact of the mark to any row,
    by first carrying a transverse contact to the reference axis.
    This is the argument of SignedShiftPlane with the new axis proof. -/
theorem contact_every (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (x : X) : ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  rcases cover x with ⟨t,ft,xt⟩|ex
  · obtain ⟨y,xy⟩ := rot.1.left x
    obtain ⟨u,tu,_,eu⟩ := rot.1.ray fe ft
    have yu := (rot.1.edge xy tu).mp xt
    obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align eu)).resolve_left
      (fun z => z y (sym _ _ yu))
    have localTurn : ∀ t, Q t e →
        ∃ a V, Bridge Q Q V ∧ V t a ∧ ∃ A B, sc_pair Q A B ∧ A e a := by
      intro t te
      obtain ⟨a,V,g,ta,ea⟩ := turn t te
      exact ⟨a,V,g,ta,(contact_reach sym loop run ea).resolve_left
        (fun z => (g.origin ta).mpr z e te)⟩
    obtain ⟨b,D,d,yb,eb⟩ := lc_touch sym localTurn p h yu
    exact ⟨b,_,bridge_chain rot.1 d,⟨y,xy,yb⟩,eb⟩
  have id : Bridge Q Q Eq := ⟨fun a => ⟨a,rfl⟩,fun a => ⟨a,rfl⟩,
    by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  exact ⟨x,Eq,id,rfl,ex⟩


/-- A test that preserves agreement with the blank in every
    nonblank direction can only move x along its own direction. -/
theorem contact_radial (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (lift : ∀ k, ¬ Origin Q k → Same Q k x o → Same Q k y o) :
    Aligned Q x y := by
  obtain ⟨a,V,d,xa,ea⟩ := contact_every sym loop rot fe run cover turn x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have nk : ¬ Origin Q k := fun z => nf ((d.origin kf).mp z)
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have quiet := hs_axis_quiet sym rot fe zero
    (fun h => hs_closure_axes zero sym (repeat_closure sym loop run) h) off ea
  have kx := rr_quiet d.flip kf xa quiet
  have ky : sx_quiet Q k y := by
    have sm := lift k nk (fun t rt =>
      ⟨fun h => (kx t rt h).elim,fun h => (zero t h).elim⟩)
    exact fun t rt yt => zero t ((sm t rt).mp yt)
  have fb := rr_quiet d kf yb ky
  have eb := (cover b).resolve_left (fun ⟨t,ft,bt⟩ => fb t ft bt)
  apply (ir_aligned d xa yb).mpr
  rcases contact_reach sym loop run ea with z|⟨_,_,p,pa⟩
  · exact rw_align (.inr (fun ⟨t,at',_⟩ => z t at'))
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactRigid
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Preserving agreements forward and fixing the blank and one
    transverse reading is enough. No surjectivity is assumed. -/
theorem contact_rigid (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (total : ∀ x, ∃ y, M x y)
    (keep : ∀ {k a b c d}, ¬ Origin Q k → M a c → M b d → Same Q k a b → Same Q k c d)
    (oo : M o o) (along : ∀ {a b}, M a b → Same Q f a b)
    (xy : M x y) : SameRow Q x y := by
  have radial {a b : X} (h : M a b) : Aligned Q a b :=
    contact_radial sym loop zero rot fe run cover turn (fun _ nk => keep nk h oo)
  have fixed {a b : X} (h : M a b) (hit : ∃ t, Radial Q f t ∧ Q a t) : SameRow Q a b := by
    obtain ⟨t,ft,at'⟩ := hit
    exact ge_touch (radial h) at' ((along h t ft).mp at')
  rcases cover x with hit|ex
  · exact fixed xy hit
  rcases contact_reach sym loop run ex with blank|⟨_,_,p,px⟩
  · intro t
    have nt : Q y t → ¬ Origin Q t := fun h z => z y (sym _ _ h)
    have silent : Same Q t x o := fun i _ =>
      ⟨fun h => (blank i h).elim,fun h => (zero i h).elim⟩
    exact ⟨fun h => (blank t h).elim,fun h =>
      (zero t ((keep (nt h) xy oo silent t (.inl rfl)).mp h)).elim⟩
  obtain ⟨v,fv⟩ := total f
  have ff := (rot.1.edge fe fe).mpr loop
  have row := fixed fv ⟨f,.inl rfl,ff⟩
  rcases rw_line.mpr (radial xy) with same|apart
  · exact same
  have fx : Aligned Q f x := by
    apply rw_align
    right
    rintro ⟨t,ft,xt⟩
    have nt : ¬ Origin Q t := fun z => z x (sym _ _ xt)
    have same := keep nt fv xy (rb_shift_meet sym ft xt)
    exact apart ⟨t,xt,(same t (.inl rfl)).mp ((row t).mp ft)⟩
  exact False.elim (rot.2 f e fe e
    (total_aligned_flip ((p.1.2.2 px f).mpr fx)) loop)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactForward
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A total change preserves forward agreement and leaves one
    reading unchanged. No preimages or backward implications. -/
def ContactForward (Q : X → X → Prop) (f : X) (M : X → X → Prop) :=
  (∀ x, ∃ u, M x u) ∧
  (∀ {k x y u v}, ¬ Origin Q k → M x u → M y v → Same Q k x y → Same Q k u v) ∧
  ∀ {x y}, M x y → Same Q f x y


theorem contact_saturate (m : ContactForward Q f M) :
    ContactForward Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨u,h⟩ := m.1 x
    exact ⟨u,u,h,am_refl⟩
  · rintro k x y u v nk ⟨a,xa,au⟩ ⟨b,yb,bv⟩ h t kt
    exact (au t).symm.trans ((m.2.1 nk xa yb h t kt).trans (bv t))
  rintro x y ⟨z,xz,zy⟩ t ft
  exact (m.2.2 xz t ft).trans (zy t)


/-- Read a forward change in the coordinates of a paired motion.
    Surjectivity of the new change is conditional here. -/
theorem contact_conjugate (sym : ∀ x y, Q x y → Q y x)
    (m : ContactForward Q f M) (p : sc_pair Q H G) :
    let N := fun x y => ∃ a b, H a x ∧ M a b ∧ H b y
    ContactForward Q f N ∧ ((∀ y, ∃ x, M x y) → ∀ y, ∃ x, N x y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨a,ax⟩ := p.1.2.1 x
    obtain ⟨b,ab⟩ := m.1 a
    obtain ⟨y,by'⟩ := p.1.1 b
    exact ⟨y,a,b,ax,ab,by'⟩
  · rintro k x y u v nk ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ h
    exact hs_pair_same sym (rb_shift_back p) bu dv
      (m.2.1 nk ab cd (hs_pair_same sym p ax cy h))
  · rintro x y ⟨a,b,ax,ab,by'⟩
    exact hs_pair_same sym (rb_shift_back p) ax by' (m.2.2 ab)
  intro onto y
  obtain ⟨b,by'⟩ := p.1.2.1 y
  obtain ⟨a,ab⟩ := onto b
  obtain ⟨x,ax⟩ := p.1.1 a
  exact ⟨x,a,b,ax,ab,by'⟩


/-- The incoming point n is geometric. Evaluating it gives a blank
    for every such forward change, before the proof of surjectivity. -/
theorem contact_predecessor (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (nf : R n f) (m : ContactForward Q f M) (oe : M o e) (nz : M n z) :
    Origin Q z := by
  obtain ⟨y,fy⟩ := m.1 f
  obtain ⟨x,xy⟩ := rot.1.right y
  have ff := (rot.1.edge fe fe).mpr loop
  have ne : ¬ Origin Q e := fun h => h e loop
  have fo : Same Q e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have ye := (m.2.1 ne fy oe fo e (.inl rfl)).mpr loop
  have yf := (m.2.2 fy f (.inl rfl)).mp ff
  have xf := (rot.1.edge xy fe).mpr ye
  have xn := (rot.1.edge xy nf).mpr yf
  have nx : ¬ Origin Q x := fun h => h f xf
  have zy := m.2.1 nx nz fy (rb_shift_meet sym (sym _ _ xn) (sym _ _ xf))
  have silent : sx_quiet Q x z := fun t xt zt =>
    rot.2 x y xy t (total_aligned_flip (rw_align xt)) (sym _ _ ((zy t xt).mp zt))
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have ez := (cover z).resolve_left
    (fun ⟨t,ft,zt⟩ => hs_perp_line rot nf (rw_align ft) ((m.2.2 nz t ft).mpr zt))
  obtain ⟨_,_,p,ep⟩ := (contact_reach sym loop run en).resolve_left (fun h => h x (sym _ _ xn))
  rcases contact_reach sym loop run ez with blank|⟨_,_,q,eq⟩
  · exact blank
  have pair := sc_join (rb_shift_back p) q
  obtain ⟨v,xv⟩ := pair.2.1.1 x
  have zv := (pair.2.2 ⟨e,ep,eq⟩ xv).mp (sym _ _ xn)
  obtain ⟨t,xt,zt⟩ := rw_hit sym (rw_line.mpr ((pair.2.1.2.2 xv x).mp am_unit)) zv
  exact (silent t xt zt).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCalibrationAlgebra
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- The blank names and row equivalence use directions and their
    comparisons alone. -/
def CalBlank (A : X → X → Prop) (x : X) := ∀ t, A x t


def CalRow (E : X → X → X → Prop) (x y : X) := ∀ k, E k x y


/-- Read addition through every total table with a neutral blank and
    compatible comparisons in each nonblank direction. -/
def CalProbe (A : X → X → Prop) (E T : X → X → X → Prop) :=
  (∀ x y, ∃ z, T x y z) ∧
  (∀ {o}, CalBlank A o → ∀ x, T o x x ∧ T x o x) ∧
  ∀ {k x u y v z t}, ¬ CalBlank A k → E k x u → E k y v →
    T x y z → T u v t → E k z t


def CalAdd (A : X → X → Prop) (E : X → X → X → Prop) (x y z : X) :=
  ∃ T, CalProbe A E T ∧ T x y z


/-- A total action fixing the blank and sending the unit to a
    determines the product by a. -/
def CalMul (A : X → X → Prop) (E : X → X → X → Prop) (e o a x y : X) :=
  ∃ N : X → X → Prop, (∀ p, ∃ q, N p q) ∧
    (∀ {k p q r s}, ¬ CalBlank A k → N p r → N q s → E k p q → E k r s) ∧
    N o o ∧ N e a ∧ N x y


theorem calibration_blank (w : rw_marked Q e o f M D P) :
    (∀ t, Contact.A Q x t) ↔ Origin Q x := by
  constructor
  · intro all i xi
    obtain ⟨l,nl,_,quiet⟩ := af_partner w (show ¬ Origin Q x from fun h => h i xi)
    have same : Same Q x l o := fun t rt =>
      ⟨fun lt => (quiet t rt lt).elim,fun ot => (ra_origin w t ot).elim⟩
    have eq := (frame_directional w.1).mpr same
    exact nl (fun t lt => ra_origin w t ((eq t (all t)).mp lt))
  exact fun blank _ => .inr (fun ⟨i,xi,_⟩ => blank i xi)


theorem calibration_row :
    CalRow (Contact.Agree Q) x y ↔ SameRow Q x y := (Contact.whole Q x y).symm

variable {A : X → X → Prop} {E T : X → X → X → Prop}

theorem calibration_probe (blank : ∀ x, CalBlank A x ↔ Origin Q x)
    (read : ∀ k x y, E k x y ↔ Same Q k x y) :
    CalProbe A E T ↔ ProbeSum Q T := by
  constructor
  · rintro ⟨total,zero,pass⟩
    refine ⟨total,fun {o} h => zero ((blank o).mpr h),?_⟩
    intro k x u y v z t nk xu yv xyz uvt
    exact (read k z t).mp (pass (fun h => nk ((blank k).mp h))
      ((read k x u).mpr xu) ((read k y v).mpr yv) xyz uvt)
  intro g
  refine ⟨g.total,fun {o} h => g.zero ((blank o).mp h),?_⟩
  intro k x u y v z t nk xu yv xyz uvt
  exact (read k z t).mpr (g.compatible (fun h => nk ((blank k).mpr h))
    ((read k x u).mp xu) ((read k y v).mp yv) xyz uvt)


theorem calibration_add_of (blank : ∀ x, CalBlank A x ↔ Origin Q x)
    (read : ∀ k x y, E k x y ↔ Same Q k x y) :
    CalAdd A E x y z ↔ IntrinsicSum Q x y z :=
  ⟨fun ⟨T,p,h⟩ => ⟨T,(calibration_probe blank read).mp p,h⟩,
   fun ⟨T,p,h⟩ => ⟨T,(calibration_probe blank read).mpr p,h⟩⟩


theorem calibration_mul_of (w : rw_marked Q e o f M D P)
    (blank : ∀ x, CalBlank A x ↔ Origin Q x) (read : ∀ k x y, E k x y ↔ Same Q k x y) :
    CalMul A E e o a x y ↔ am_mul Q e o a x y := by
  apply Iff.trans _ (ad_iff w (an_group w)).symm
  constructor
  · rintro ⟨N,total,pass,oo,ea,xy⟩
    refine ⟨N,total,?_,oo,ea,xy⟩
    intro k p q r s nk pr qs pq
    exact (read k r s).mp (pass (fun h => nk ((blank k).mp h)) pr qs ((read k p q).mpr pq))
  rintro ⟨N,total,pass,oo,ea,xy⟩
  refine ⟨N,total,?_,oo,ea,xy⟩
  intro k p q r s nk pr qs pq
  exact (read k r s).mpr (pass (fun h => nk ((blank k).mpr h)) pr qs ((read k p q).mp pq))


theorem calibration_add (w : rw_marked Q e o f M D P) :
    CalAdd (Contact.A Q) (Contact.Agree Q) x y z ↔ IntrinsicSum Q x y z :=
  calibration_add_of (fun _ => calibration_blank w) (fun _ _ _ => frame_directional w.1)


theorem calibration_mul (w : rw_marked Q e o f M D P) :
    CalMul (Contact.A Q) (Contact.Agree Q) e o a x y ↔ am_mul Q e o a x y :=
  calibration_mul_of w (fun _ => calibration_blank w) (fun _ _ _ => frame_directional w.1)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCalibrationMove
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- With a nonblank argument fixed, the other argument may move
    within its reading. A blank argument imposes no restriction. -/
def CalMove (E : X → X → X → Prop) (o k x y : X) :=
  ¬ CalRow E k o → E k x y


theorem calibration_move (w : rw_marked Q e o f M D P) :
    CalMove (Contact.Agree Q) o k x y ↔ (¬ Origin Q k → Same Q k x y) := by
  constructor
  · exact fun h nk => (frame_directional w.1).mp
      (h (fun r => nk ((am_is_zero w).mpr (calibration_row.mp r))))
  exact fun h nk => (frame_directional w.1).mpr
    (h (fun r => nk (calibration_row.mpr ((am_is_zero w).mp r))))


theorem calibration_left (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o x k a) :
    CalMove (Contact.Agree Q) o k x y ↔ ap_value Q e o y k a := by
  constructor
  · intro h
    rcases ag_classify w k with zero|⟨t,kt⟩
    · exact ap_compat w (ap_null w zero y) am_refl am_refl
        (ap_unique w (ap_null w zero x) p)
    have s := (calibration_move w).mp h (fun z => z t kt)
    exact ap_change w p (fun i ri => (s i ri).symm)
  exact fun r => (calibration_move w).mpr (fun nk => ap_equal w nk p r)


theorem calibration_right (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o k x a) :
    CalMove (Contact.Agree Q) o k x y ↔ ap_value Q e o k y a := by
  obtain ⟨b,_,ab,ba,_⟩ := am_star_total w p.1
  have step := calibration_left (y:=y) w (ap_swap w p ab)
  exact ⟨fun h => ap_swap w (step.mp h) ba,fun r => step.mpr (ap_swap w r ab)⟩


/-- Change the first argument by a multiple of a specified vector
    until the prescribed pairing value is reached. -/
theorem calibration_adjust (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (h : ap_value Q e o v y b) (nz : ¬ SameRow Q b o) (x : X) :
    ∃ t u z, am_mul Q e o t v u ∧ IntrinsicSum Q x u z ∧ ap_value Q e o z y a := by
  obtain ⟨c,xc,_⟩ := ap_total w x y
  obtain ⟨d,cd⟩ := (an_group w).reversible.onto c a
  obtain ⟨t,tb⟩ := ap_divide w h.1 (az_diff_axis w xc.1 ra cd) nz
  obtain ⟨u,tv,_⟩ := am_total w (ad_axis w tb) v
  obtain ⟨z,xu⟩ := (an_group w).reversible.toProbeSum.total x u
  exact ⟨t,u,z,tv,xu,ap_add w xc (ap_linear w h tv tb) xu cd⟩


/-- If both basis readings vanish, the second argument is blank. -/
theorem calibration_zero (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o e y a) (q : ap_value Q e o f y b)
    (za : Origin Q a) (zb : Origin Q b) : Origin Q y := by
  have silent (t : X) (p : ap_value Q e o t y o) (live : ¬ Origin Q t) : Same Q t y o := by
    have move := (calibration_right (y:=o) w p).mpr (ap_null w (ra_origin w) t)
    exact (calibration_move w).mp move live
  have ne : ¬ Origin Q e := fun z => am_one_live w ((am_is_zero w).mp z)
  exact (am_is_zero w).mpr (av_separate w
    (silent e (ap_compat w p am_refl am_refl ((am_is_zero w).mp za)) ne)
    (silent f (ap_compat w q am_refl am_refl ((am_is_zero w).mp zb)) (af_live w)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCalibrationPairing
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Read a cell by comparing it with (a,e), changing one slot at
    a time. The witnesses are intermediate names, never a supplied
    scalar operation, conjugation, basis complement or pairing. -/
def CalValue (A : X → X → Prop) (E : X → X → X → Prop) (e o x y a : X) :=
  A e a ∧ ∃ q t p,
    CalMove E o e a q ∧ CalMove E o q e t ∧ CalMove E o t q p ∧
    CalMove E o p t y ∧ CalMove E o y p x


theorem calibration_path (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x y a) :
    ∃ q t p, ap_value Q e o q e a ∧ ap_value Q e o q t a ∧
      ap_value Q e o p t a ∧ ap_value Q e o p y a := by
  have ref := ap_scalar w h.1
  obtain ⟨b,fy,_⟩ := ap_total w f y
  rcases ag_classify w b with zb|⟨k,bk⟩
  · obtain ⟨c,ey,_⟩ := ap_total w e y
    rcases ag_classify w c with zc|⟨j,cj⟩
    · have zero := calibration_zero w ey fy zc zb
      have za := ap_unique w (ap_null w zero x) h
      have ae := ap_compat w (ap_zero w e) am_refl am_refl za
      exact ⟨o,e,o,ae,ae,ae,ap_compat w (ap_zero w y) am_refl am_refl za⟩
    obtain ⟨u,au,_⟩ := am_total w h.1 f
    obtain ⟨q,aq⟩ := (an_group w).reversible.toProbeSum.total a u
    obtain ⟨qe,qf⟩ := ap_coordinates w aq au h.1
    have nz := fun (z : SameRow Q c o) => (am_is_zero w).mpr z j cj
    obtain ⟨t,v,p,tv,uv,py⟩ := calibration_adjust w h.1 ey nz u
    have rv := am_closed w tv am_unit
    exact ⟨q,f,p,qe,qf,(ap_coordinates w (frame_swap uv) au rv).2,py⟩
  have nz := fun (z : SameRow Q b o) => (am_is_zero w).mpr z k bk
  obtain ⟨t,_,p,tv,uv,py⟩ := calibration_adjust w h.1 fy nz a
  exact ⟨a,e,p,ref,ref,(ap_coordinates w uv tv h.1).1,py⟩


theorem calibration_value (w : rw_marked Q e o f M D P) :
    CalValue (Contact.A Q) (Contact.Agree Q) e o x y a ↔ ap_value Q e o x y a := by
  constructor
  · rintro ⟨axis,q,t,p,aq,et,qp,ty,px⟩
    have qe := (calibration_left w (ap_scalar w (frame_direction.mp axis))).mp aq
    have qt := (calibration_right w qe).mp et
    have pt := (calibration_left w qt).mp qp
    have py := (calibration_right w pt).mp ty
    exact (calibration_left w py).mp px
  intro h
  obtain ⟨q,t,p,qe,qt,pt,py⟩ := calibration_path w h
  exact ⟨frame_direction.mpr h.1,q,t,p,(calibration_left w (ap_scalar w h.1)).mpr qe,
    (calibration_right w qe).mpr qt,(calibration_left w qt).mpr pt,
    (calibration_right w pt).mpr py,(calibration_left w py).mpr h⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCalibrationTables
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- Form the cube of the unit translated by a scalar reading. -/
def CalShift (A : X → X → Prop) (E : X → X → X → Prop) (e o a z : X) :=
  ∃ b c, CalAdd A E e a b ∧ CalMul A E e o b b c ∧ CalMul A E e o b c z


/-- Reciprocal on nonzero rows, extended by zero at the pole. -/
def CalRecip (A : X → X → Prop) (E : X → X → X → Prop) (e o a z : X) :=
  (CalRow E a o ∧ CalRow E z o) ∨ CalMul A E e o a z e


/-- The two tables use the same directions, comparisons and marks. -/
def CalCompact (A : X → X → Prop) (E : X → X → X → Prop) (e o x y z : X) :=
  ∃ a, CalValue A E e o x y a ∧ CalShift A E e o a z


def CalPartner (A : X → X → Prop) (E : X → X → X → Prop) (e o x y z : X) :=
  ∃ a b c, CalValue A E e o x y a ∧ CalAdd A E a b o ∧
    CalShift A E e o b c ∧ CalRecip A E e o c z


theorem calibration_shift (w : rw_marked Q e o f M D P) :
    CalShift (Contact.A Q) (Contact.Agree Q) e o a z ↔ ac_shift Q e o a z :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr (calibration_add w) (and_congr (calibration_mul w) (calibration_mul w))


theorem calibration_recip (w : rw_marked Q e o f M D P) :
    CalRecip (Contact.A Q) (Contact.Agree Q) e o a z ↔ ac_recip Q e o a z :=
  or_congr (and_congr calibration_row calibration_row) (calibration_mul w)


theorem calibration_compact (w : rw_marked Q e o f M D P) :
    CalCompact (Contact.A Q) (Contact.Agree Q) e o x y z ↔ ac_compact Q e o x y z :=
  exists_congr fun _ => and_congr (calibration_value w) (calibration_shift w)


theorem calibration_partner (w : rw_marked Q e o f M D P) :
    CalPartner (Contact.A Q) (Contact.Agree Q) e o x y z ↔ ac_partner Q e o x y z :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (calibration_value w) (and_congr (calibration_add w)
      (and_congr (calibration_shift w) (calibration_recip w)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCalibrationDirection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k x : X}

/-- Agreement at x detects every distinction visible in any direction. -/
def CalFull (E : X → X → X → Prop) (x : X) :=
  ∀ u v, E x u v → ∀ k, E k u v


/-- Recover the axis using only inclusion between agreement relations. -/
def CalAxis (E : X → X → X → Prop) (k x : X) :=
  CalFull E x ∨ ∀ u v, E k u v → E x u v


theorem calibration_full (w : rw_marked Q e o f M D P) :
    CalFull (Contact.Agree Q) x ↔ Origin Q x := by
  constructor
  · intro full t xt
    have nx : ¬ Origin Q x := fun z => z t xt
    obtain ⟨l,nl,_,quiet⟩ := af_partner w nx
    have zero := ra_origin w
    have agree : Same Q x o l := fun a ra =>
      ⟨fun oa => (zero a oa).elim,fun la => (quiet a ra la).elim⟩
    have row := (Contact.whole Q o l).mpr (full o l ((frame_directional w.1).mpr agree))
    exact nl fun a la => zero a ((row a).mpr la)
  intro zero u v h
  exact (Contact.whole Q u v).mp (fun t => h t (.inr fun ⟨a,xa,_⟩ => zero a xa))


theorem calibration_axis (w : rw_marked Q e o f M D P) :
    CalAxis (Contact.Agree Q) k x ↔ Contact.A Q k x := by
  constructor
  · rintro (full|incl)
    · exact .inr fun ⟨t,_,xt⟩ => (calibration_full w).mp full t xt
    rcases ag_classify w k with blank|⟨a,ka⟩
    · exact .inr fun ⟨t,kt,_⟩ => blank t kt
    have nk : ¬ Origin Q k := fun z => z a ka
    obtain ⟨l,nl,_,kl⟩ := af_partner w nk
    have zero := ra_origin w
    have agree : Same Q k o l := fun t rt =>
      ⟨fun ot => (zero t ot).elim,fun lt => (kl t rt lt).elim⟩
    have xl : Same Q x o l :=
      (frame_directional w.1).mp (incl o l ((frame_directional w.1).mpr agree))
    have quiet : sx_quiet Q x l := fun t rt lt => zero t ((xl t rt).mpr lt)
    exact frame_direction.mpr (af_shorten w nk nl (af_back w nl kl) (af_back w nl quiet))
  intro axis
  rcases ag_classify w x with blank|⟨a,xa⟩
  · exact .inl ((calibration_full w).mpr blank)
  right
  intro u v h
  rcases ag_classify w k with blank|⟨b,kb⟩
  · exact (calibration_full w).mpr blank u v h x
  have nx : ¬ Origin Q x := fun z => z a xa
  have nk : ¬ Origin Q k := fun z => z b kb
  exact (frame_directional w.1).mpr
    ((af_change w nk nx (frame_direction.mp axis) u v).mpr ((frame_directional w.1).mp h))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCalibrationTransfer
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {R : X → X → Prop} {E F U V : X → X → X → Prop}

/-- The comparison predicate may be given in a different presentation.
    Substitution is pointwise throughout. -/
theorem calibration_full_of (read : ∀ k x y, E k x y ↔ F k x y) :
    CalFull E x ↔ CalFull F x :=
  ⟨fun p u v h k => (read _ _ _).mp (p u v ((read _ _ _).mpr h) k),
   fun p u v h k => (read _ _ _).mpr (p u v ((read _ _ _).mp h) k)⟩


theorem calibration_axis_of (w : rw_marked Q e o f M D P)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y) :
    CalAxis E k x ↔ Contact.A Q k x := by
  apply Iff.trans _ (calibration_axis w)
  exact or_congr (calibration_full_of read)
    ⟨fun p u v h => (read _ _ _).mp (p u v ((read _ _ _).mpr h)),
     fun p u v h => (read _ _ _).mpr (p u v ((read _ _ _).mp h))⟩


theorem calibration_move_of (read : ∀ k x y, E k x y ↔ F k x y) :
    CalMove E o k x y ↔ CalMove F o k x y :=
  ⟨fun h n => (read _ _ _).mp (h (fun r => n (fun i => (read _ _ _).mp (r i)))),
   fun h n => (read _ _ _).mpr (h (fun r => n (fun i => (read _ _ _).mpr (r i))))⟩


/-- Reconstruct addition, multiplication and the pairing from the
    same ternary relation. Neither of the two contact tables is an
    argument of the three constructions on the left. -/
theorem calibration_terms (w : rw_marked Q e o f M D P)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y) :
    (∀ x y z, CalAdd (CalAxis E) E x y z ↔ IntrinsicSum Q x y z) ∧
    (∀ a x y, CalMul (CalAxis E) E e o a x y ↔ am_mul Q e o a x y) ∧
    (∀ x y a, CalValue (CalAxis E) E e o x y a ↔ ap_value Q e o x y a) := by
  have blank (i : X) : CalBlank (CalAxis E) i ↔ Origin Q i :=
    (show (∀ t, CalAxis E i t) ↔ ∀ t, Contact.A Q i t from
      ⟨fun h t => (calibration_axis_of w read).mp (h t),
       fun h t => (calibration_axis_of w read).mpr (h t)⟩).trans (calibration_blank w)
  have same := fun i u v => (read i u v).trans (frame_directional w.1)
  refine ⟨fun _ _ _ => calibration_add_of blank same,
    fun _ _ _ => calibration_mul_of w blank same,?_⟩
  intro x y a
  apply Iff.trans _ (calibration_value w)
  exact and_congr (calibration_axis_of w read) (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr (calibration_move_of read)
      (and_congr (calibration_move_of read) (and_congr (calibration_move_of read)
        (and_congr (calibration_move_of read) (calibration_move_of read)))))


theorem calibration_tables_of (w : rw_marked Q e o f M D P)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y) :
    (∀ x y z, CalCompact (CalAxis E) E e o x y z ↔ ac_compact Q e o x y z) ∧
    (∀ x y z, CalPartner (CalAxis E) E e o x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨add,mul,value⟩ := calibration_terms w read
  have plus (x y z : X) := (add x y z).trans (calibration_add w).symm
  have times (x y z : X) := (mul x y z).trans (calibration_mul w).symm
  have pair (x y z : X) := (value x y z).trans (calibration_value w).symm
  have shift (a z : X) :
      CalShift (CalAxis E) E e o a z ↔ CalShift (Contact.A Q) (Contact.Agree Q) e o a z :=
    exists_congr fun _ => exists_congr fun _ =>
      and_congr (plus _ _ _) (and_congr (times _ _ _) (times _ _ _))
  have row (x y : X) : CalRow E x y ↔ CalRow (Contact.Agree Q) x y :=
    ⟨fun p i => (read _ _ _).mp (p i),fun p i => (read _ _ _).mpr (p i)⟩
  constructor
  · intro x y z
    apply Iff.trans _ (calibration_compact w)
    exact exists_congr fun _ => and_congr (pair _ _ _) (shift _ _)
  intro x y z
  apply Iff.trans _ (calibration_partner w)
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (pair _ _ _) (and_congr (plus _ _ _)
      (and_congr (shift _ _) (or_congr (and_congr (row _ _) (row _ _)) (times _ _ _))))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCalibrationFaces
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}

/-- Reversing the contact polarity leaves every directional comparison
    unchanged. The unit still distinguishes the two contact relations. -/
theorem calibration_faces (s : rax_solution Q e K L) :
    (∀ k x, Contact.A (Links K) k x ↔ Contact.A (Links L) k x) ∧
    (∀ k x y, Contact.Agree (Links K) k x y ↔ Contact.Agree (Links L) k x y) ∧
    ¬ Links K e e ∧ Links L e e := by
  have t := (hs_both_inputs s).1
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp t)
  obtain ⟨off,onL⟩ := hs_face_order s
  have links : Equivalent (po_flip (Links K) o) (Links L) := by
    rcases au_pair w k l with h|h
    · exact h.2
    exact (off ((h.1 e e).mpr onL)).elim
  have neg := (an_map w).1
  refine ⟨?_,?_,off,onL⟩
  · intro i x
    calc
      Contact.A (Links K) i x ↔ Aligned (Links K) i x := frame_direction
      _ ↔ Aligned (po_flip (Links K) o) i x := (mi_align w.1 neg).symm
      _ ↔ Aligned (Links L) i x := aligned_change links i x
      _ ↔ Contact.A (Links L) i x := frame_direction.symm
  intro i x y
  calc
    Contact.Agree (Links K) i x y ↔ Same (Links K) i x y := frame_directional w.1
    _ ↔ Same (po_flip (Links K) o) i x y := (mi_parallel w.1 neg).symm
    _ ↔ Same (Links L) i x y := links.same i x y
    _ ↔ Contact.Agree (Links L) i x y := (frame_directional (fun _ _ => links_swap)).symm


/-- Reading the input through the compact table gives its original
    directions and agreements, whichever face supplied the contacts. -/
theorem calibration_inputs (s : rax_solution Q e K L) :
    (∀ k x, Contact.A Q k x ↔ Contact.A (Links K) k x) ∧
    (∀ k x y, Contact.Agree Q k x y ↔ Contact.Agree (Links K) k x y) := by
  have read {U : X → X → X → Prop} (d : Equivalent Q (Links U)) :
      (∀ k x, Contact.A Q k x ↔ Contact.A (Links U) k x) ∧
      (∀ k x y, Contact.Agree Q k x y ↔ Contact.Agree (Links U) k x y) := by
    have sym : ∀ a b, Q a b → Q b a :=
      fun a b h => (d b a).mpr (links_swap ((d a b).mp h))
    exact ⟨fun k x => frame_direction.trans ((aligned_change d k x).trans frame_direction.symm),
      fun k x y => (frame_directional sym).trans
        ((d.same k x y).trans (frame_directional (fun _ _ => links_swap)).symm)⟩
  rcases (hs_input_faces s).mp s with d|d
  · exact read d
  obtain ⟨a,b⟩ := read d
  obtain ⟨axis,agree,_⟩ := calibration_faces s
  exact ⟨fun k x => (a k x).trans (axis k x).symm,
    fun k x y => (b k x y).trans (agree k x y).symm⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCalibrationReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {R : X → X → Prop} {E F U V : X → X → X → Prop}

/-- The two response tables are evaluated from a single ternary
    agreement predicate and a unit name. All blank names participate. -/
def CalFirst (E : X → X → X → Prop) (e x y z : X) :=
  ∃ o, CalFull E o ∧ CalCompact (CalAxis E) E e o x y z


def CalSecond (E : X → X → X → Prop) (e x y z : X) :=
  ∃ o, CalFull E o ∧ CalPartner (CalAxis E) E e o x y z


/-- Any recovered blank gives the same answers to both evaluations.
    A unit name may likewise be replaced by any name of its row. -/
theorem calibration_at (s : rax_solution Q e K L)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y)
    (unit : CalRow E e i) (zero : CalFull E a) :
    (∀ x y z, CalCompact (CalAxis E) E i a x y z ↔ K x y z) ∧
    (∀ x y z, CalPartner (CalAxis E) E i a x y z ↔ L x y z) := by
  have ei := calibration_row.mp (show CalRow (Contact.Agree Q) e i from
    fun k => (read k e i).mp (unit k))
  have sol := hs_rebase_solution s ei
  obtain ⟨o,f,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have oa := am_rev ((am_is_zero w).mp
    ((calibration_full w).mp ((calibration_full_of read).mp zero)))
  have p := rw_across (dc_rows w.1) (show SameRow Q i i from am_refl) oa
    (show SameRow Q f f from am_refl) w
  have ref : rax_solution Q i (ac_compact Q i a) (ac_partner Q i a) :=
    rax_solution_iff.mpr (au_build p)
  obtain ⟨k,l⟩ := rax_same_mark ref sol
  obtain ⟨first,second⟩ := calibration_tables_of p read
  exact ⟨fun x y z => (first x y z).trans (k x y z),
    fun x y z => (second x y z).trans (l x y z)⟩


theorem calibration_return (s : rax_solution Q e K L)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y) (unit : CalRow E e i) :
    (∀ x y z, CalFirst E i x y z ↔ K x y z) ∧
    (∀ x y z, CalSecond E i x y z ↔ L x y z) := by
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := (calibration_full_of read).mpr ((calibration_full w).mpr (ra_origin w))
  obtain ⟨first,second⟩ := calibration_at s read unit zero
  exact ⟨fun x y z => ⟨fun ⟨_,h,r⟩ => ((calibration_at s read unit h).1 x y z).mp r,
      fun k => ⟨o,zero,(first x y z).mpr k⟩⟩,
    fun x y z => ⟨fun ⟨_,h,r⟩ => ((calibration_at s read unit h).2 x y z).mp r,
      fun l => ⟨o,zero,(second x y z).mpr l⟩⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactUnit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem contact_both (sym : ∀ x y, Q x y → Q y x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (read : Contact.Agree Q e x y) (fx : sx_quiet Q f x) (fy : sx_quiet Q f y) :
    SameRow Q x y :=
  both x y read ((frame_directional sym).mpr (fun t ft =>
    ⟨fun h => (fx t ft h).elim,fun h => (fy t ft h).elim⟩))


theorem contact_equal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (quiet : sx_quiet Q f a) (hit : Q a e) : SameRow Q a e :=
  contact_both sym both ((frame_directional sym).mpr (rb_shift_meet sym hit loop)) quiet
    (fun t ft et => rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReadingSmall
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q R : X → X → Prop}
variable {e f t x y z : X}

/-- If the two contacts at the marks already determine every row,
    a point missing both marks and the predecessor of the corner is blank.
    The proof only excludes possible contacts. It never decides a bit. -/
theorem reading_small (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (xy : R x y) (ye : Q y e) (yf : Q y f)
    (bits : ∀ a b, (Q a e ↔ Q b e) → (Q a f ↔ Q b f) → SameRow Q a b)
    (ze : ¬ Q z e) (zf : ¬ Q z f) (zx : ¬ Q z x) : Origin Q z := by
  have pos {P S : Prop} (p : P) (s : S) : P ↔ S := ⟨fun _ => s,fun _ => p⟩
  have neg {P S : Prop} (p : ¬ P) (s : ¬ S) : P ↔ S :=
    ⟨fun h => (p h).elim,fun h => (s h).elim⟩
  have ff := (rot.1.edge fe fe).mpr loop
  have off := rot.2 f e fe f am_unit
  obtain ⟨v,zv⟩ := rot.1.left z
  have ve : ¬ Q v e := fun h => zf ((rot.1.edge zv fe).mpr h)
  have vf : ¬ Q v f := by
    intro h
    have same := bits v f (neg ve off) (pos h ff)
    exact zx ((rot.1.edge zv xy).mpr ((same y).mpr (sym _ _ yf)))
  have zz := rot.2 z v zv z am_unit
  have nz : ¬ Q z z := fun h =>
    zz ((rw_column sym (bits z v (neg ze ve) (neg zf vf))).mp h)
  -- A contact of z cannot be e, f or z. It must therefore agree with y
  -- whenever excluding that agreement suffices for a contradiction.
  have touch (u : X) (zu : Q z u) (no : SameRow Q u y → False) : False := by
    have ue : ¬ Q u e := by
      intro h
      have uf : ¬ Q u f := fun k => no (bits u y (pos h ye) (pos k yf))
      exact ze ((rw_column sym (bits u e (pos h loop) (neg uf (fun k => off (sym _ _ k))))).mp zu)
    have uf : ¬ Q u f := fun k =>
      zf ((rw_column sym (bits u f (neg ue off) (pos k ff))).mp zu)
    exact nz ((rw_column sym (bits u z (neg ue ze) (neg uf zf))).mp zu)
  have along : Aligned Q z x := by
    apply rw_align
    right
    rintro ⟨u,zu,xu⟩
    exact touch u zu (fun uy => rot.2 x y xy x am_unit ((rw_column sym uy).mp xu))
  intro u zu
  exact touch u zu (fun uy => rot.2 x y xy z along ((rw_column sym uy).mp zu))


/-- A live point missed by both directions would be fixed by every
    paired change. Such a point forces each directional reading to
    reduce to the single contact at its mark. -/
theorem reading_bits (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ez : sx_quiet Q e z) (fz : sx_quiet Q f z) (zt : Q z t) :
    ∀ a b, (Q a e ↔ Q b e) → (Q a f ↔ Q b f) → SameRow Q a b := by
  have outside : ¬ Aligned Q e z := by
    intro along
    obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run along).resolve_left (fun b => b t zt)
    obtain ⟨v,ev⟩ := p.2.1.1 e
    obtain ⟨u,eu,zu⟩ := rw_hit sym (rw_line.mpr ((p.2.1.2.2 ev e).mp am_unit))
      ((p.2.2 h ev).mp loop)
    exact ez u eu zu
  have axis (u : X) (eu : Aligned Q e u) : Origin Q u ∨ SameRow Q e u := by
    rcases contact_reach sym loop run eu with blank|⟨_,_,p,h⟩
    · exact .inl blank
    obtain ⟨v,zv⟩ := p.1.1 z
    have ev := oc_quiet sym p zv ez
    have same := contact_both sym both ((frame_directional sym).mpr
      (fun i ei => ⟨fun k => (ez i ei k).elim,fun k => (ev i ei k).elim⟩))
      fz (oc_quiet sym p zv fz)
    rcases pmv_spread sym (pmv_of p) h with fixed|apart
    · exact .inr fixed
    exact (outside (total_aligned_flip (rw_align (apart z v zv same)))).elim
  intro a b ae af
  refine both a b ?_ ?_
  · intro u eu
    rcases axis u (frame_direction.mp eu) with blank|same
    · exact ⟨fun h => (blank a (sym _ _ h)).elim,fun h => (blank b (sym _ _ h)).elim⟩
    exact (rw_column sym same).symm.trans (ae.trans (rw_column sym same))
  intro u fu
  obtain ⟨v,uv⟩ := rot.1.left u
  rcases axis v ((ir_aligned rot.1 fe uv).mp (frame_direction.mp fu)) with blank|same
  · have zero := (rot.1.origin uv).mpr blank
    exact ⟨fun h => (zero a (sym _ _ h)).elim,fun h => (zero b (sym _ _ h)).elim⟩
  have row : SameRow Q f u := by
    intro i
    obtain ⟨j,ij⟩ := rot.1.left i
    exact (rot.1.edge fe ij).trans ((same j).trans (rot.1.edge uv ij).symm)
  exact (rw_column sym row).symm.trans (af.trans (rw_column sym row))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReadingBlank
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q R M : X → X → Prop}
variable {e f t x y z : X}

/-- One contact in the marked direction supplies the entire reading.
    Carry the mark with the other member of the reproducing pair. -/
theorem reading_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (et : Contact.A Q e t) (xt : Q x t) :
    ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun blank => blank x (sym _ _ xt))
  obtain ⟨a,ea⟩ := p.2.1.1 e
  have at' := sym _ _ ((p.2.2 h ea).mp loop)
  exact ⟨a,frame_direction.mpr ((p.2.1.2.2 ea e).mp am_unit),
    (frame_directional sym).mpr (rsl_read sym (rb_shift_back p) h (rb_shift_meet sym xt at'))⟩


/-- A point missed by the transverse direction and a second,
    distinguishable point on the same contact of f must also be
    missed by the marked direction. -/
theorem reading_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (xf : Q x f) (diff : ¬ SameRow Q x f) (fz : sx_quiet Q f z) (xz : sx_quiet Q x z) :
    sx_quiet Q e z := by
  intro t et zt
  obtain ⟨a,ea,za⟩ := reading_hit sym loop run (frame_direction.mpr (rw_align et)) zt
  have fa : sx_quiet Q f a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with zero|⟨_,_,p,h⟩
    · exact fun u _ => zero u
    exact oc_quiet sym p h (fun u fu eu =>
      rot.2 f e fe u (total_aligned_flip (rw_align fu)) (sym _ _ eu))
  have along := am_along (frame_direction.mp ea) (am_rev (contact_both sym both za fz fa))
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run along).resolve_left (fun blank => blank t zt)
  have xe := oc_quiet sym (rb_shift_back p) h xz
  apply diff
  refine both x f ?_ ((frame_directional sym).mpr (rb_shift_meet sym xf ((rot.1.edge fe fe).mpr loop)))
  intro u eu
  have xu : sx_quiet Q x u := by
    rcases contact_reach sym loop run (frame_direction.mp eu) with zero|⟨_,_,q,k⟩
    · exact fun i _ => zero i
    exact oc_quiet sym q k xe
  exact ⟨fun h => (xu x (.inl rfl) (sym _ _ h)).elim,
    fun h => (hs_perp_line rot fe (frame_direction.mp eu) h).elim⟩


/-- The incoming point of the transverse mark gives a blank under
    the forward change. No projection, prior blank, cover or placement
    is needed to construct it. -/
theorem reading_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) : ∃ o, Origin Q o := by
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨z,nz⟩ := m.1 n
  obtain ⟨x,xy⟩ := rot.1.right y
  have yf := (m.2.2 fy f (.inl rfl)).mp ((rot.1.edge fe fe).mpr loop)
  have xf := (rot.1.edge xy fe).mpr ye
  have xn := (rot.1.edge xy nf).mpr yf
  have diff : ¬ SameRow Q x f := fun h => rot.2 n f nf n am_unit (sym _ _ ((h n).mp xn))
  have fz : sx_quiet Q f z := fun t ft zt =>
    hs_perp_line rot nf (rw_align ft) ((m.2.2 nz t ft).mpr zt)
  have live : ¬ Origin Q x := fun b => b f xf
  have zy := m.2.1 live nz fy (rb_shift_meet sym (sym _ _ xn) (sym _ _ xf))
  have xz : sx_quiet Q x z := fun t xt zt =>
    rot.2 x y xy t (total_aligned_flip (rw_align xt)) (sym _ _ ((zy t xt).mp zt))
  have ez := reading_silent sym loop rot fe run both xf diff fz xz
  refine ⟨z,?_⟩
  intro t zt
  have bits := reading_bits sym loop rot fe run both ez fz zt
  exact reading_small sym loop rot fe xy ye yf bits
    (ez e (.inl rfl)) (fz f (.inl rfl)) (xz x (.inl rfl)) t zt

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyRigid
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- On the reference axis, the transverse reading is silent. A
    forward change fixing the blank fixes the transverse mark. Its
    contacts therefore distinguish any two different axial rows. -/
theorem early_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (oo : M o o)
    (ex : Aligned Q e x) (live : ¬ Origin Q x) (xy : M x y) : SameRow Q x y := by
  obtain ⟨v,fv⟩ := m.1 f
  have ne : ¬ Origin Q e := fun z => z e loop
  have fo : Same Q e f o := fun t et =>
    ⟨fun q => (hs_perp_line rot fe (rw_align et) q).elim,fun q => (zero t q).elim⟩
  have vo := m.2.1 ne fv oo fo
  have row := both f v ((frame_directional sym).mpr (fun t et =>
    (fo t et).trans (vo t et).symm)) ((frame_directional sym).mpr (m.2.2 fv))
  obtain ⟨_,_,p,px⟩ := (contact_reach sym loop run ex).resolve_left live
  have fx : sx_quiet Q f x := oc_quiet sym p px (fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))
  have ey := (cover y).resolve_left
    (fun ⟨t,ft,yt⟩ => fx t ft ((m.2.2 xy t ft).mpr yt))
  have ax := total_aligned_flip ((p.1.2.2 px y).mp (total_aligned_flip ey))
  rcases rw_line.mpr ax with same|apart
  · exact same
  have along : Aligned Q f x := by
    apply rw_align
    right
    rintro ⟨t,ft,xt⟩
    have nt : ¬ Origin Q t := fun z => z x (sym _ _ xt)
    have test := m.2.1 nt fv xy (rb_shift_meet sym ft xt)
    exact apart ⟨t,xt,(test t (.inl rfl)).mp ((row t).mp ft)⟩
  exact (rot.2 f e fe e (total_aligned_flip ((p.1.2.2 px f).mpr along)) loop).elim


/-- An axial hit supplies the one representative needed to compare
    the input to its image. Silence instead passes through the blank.
    Joint separation then fixes the entire row. -/
theorem early_rigid (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (oo : M o o) (xy : M x y) : SameRow Q x y := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have ne : ¬ Origin Q e := fun z => z e loop
  refine both x y ((frame_directional sym).mpr ?_) ((frame_directional sym).mpr (m.2.2 xy))
  rcases hs_axis_split sym rot fe zero (hs_closure_axes zero sym (repeat_closure sym loop run))
    off cover x with ⟨t,et,xt⟩|silent
  · obtain ⟨a,ea,xa⟩ := reading_hit sym loop run (frame_direction.mpr (rw_align et)) xt
    obtain ⟨b,ab⟩ := m.1 a
    have read := (frame_directional sym).mp xa
    have live : ¬ Origin Q a := fun z => z t ((read t et).mp xt)
    have row := early_axis sym loop zero rot fe run cover both m oo (frame_direction.mp ea) live ab
    have yb := m.2.1 ne xy ab read
    exact fun u eu => (read u eu).trans ((row u).trans (yb u eu).symm)
  have xo : Same Q e x o := fun t et =>
    ⟨fun q => (silent t et q).elim,fun q => (zero t q).elim⟩
  have yo := m.2.1 ne xy oo xo
  exact fun t et => (xo t et).trans (yo t et).symm


/-- If two forward changes carry the blank around a cycle, their
    composite fixes each row. No placement of the inputs is needed. -/
theorem early_cancel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (n : ContactForward Q f N)
    (oa : M o a) (ao : N a o) (xy : M x y) (yz : N y z) : SameRow Q x z := by
  refine early_rigid (M:=Chain M N) sym loop zero rot fe run cover both
    ⟨?_,?_,?_⟩ ⟨a,oa,ao⟩ ⟨y,xy,yz⟩
  · intro u
    obtain ⟨v,uv⟩ := m.1 u
    obtain ⟨w,vw⟩ := n.1 v
    exact ⟨w,v,uv,vw⟩
  · rintro _ _ _ _ _ nk ⟨_,p,q⟩ ⟨_,r,s⟩ same
    exact n.2.1 nk q s (m.2.1 nk p r same)
  rintro x y ⟨_,p,q⟩ t ft
  exact (m.2.2 p t ft).trans (n.2.2 q t ft)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlySlide
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Preimages and reflection of every reading follow before any
    placement test. Saturation adds only names of existing rows. -/
theorem early_slide (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (oe : M o e) :
    Slide Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  let A := fun x y => ∃ z, M x z ∧ SameRow Q z y
  have p : ContactForward Q f A := contact_saturate m
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,pair,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨H,q,sat⟩ := ge_saturate pair
  obtain ⟨r,orr⟩ := pair.1.1 o
  have zr := (sc_origin pair orr).mp zero
  have oo := sat o r o orr (fun t => ⟨fun h => (zr t h).elim,fun h => (zero t h).elim⟩)
  let N := fun x y => ∃ a b, H a x ∧ A a b ∧ H b y
  obtain ⟨b,surj⟩ := contact_conjugate sym p q
  have on' : N o n := ⟨o,e,oo,⟨e,oe,am_refl⟩,sat _ _ _ h am_refl⟩
  obtain ⟨z,nz⟩ := m.1 n
  have blank := contact_predecessor sym loop zero rot fe run cover nf m oe nz
  have no : A n o := ⟨z,nz,fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩⟩
  have id {x y z} (xy : N x y) (yz : A y z) : SameRow Q x z :=
    early_cancel sym loop zero rot fe run cover both b p on' no xy yz
  have onto : ∀ y, ∃ x, A x y := by
    intro y
    obtain ⟨x,yx⟩ := b.1 y
    obtain ⟨u,xu⟩ := m.1 x
    exact ⟨x,u,xu,am_rev (id yx ⟨u,xu,am_refl⟩)⟩
  refine ⟨⟨p.1,onto,?_⟩,p.2.2⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.1 nk xu yv,?_⟩
  intro same
  obtain ⟨i,ix⟩ := surj onto x
  obtain ⟨j,jy⟩ := surj onto y
  exact b.2.1 nk ix jy (fun t kt =>
    (id ix xu t).trans ((same t kt).trans (id jy yv t).symm))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactInverse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Two changes preserving the transverse reading and carrying the
    blank around a cycle compose to the identity on every row. -/
theorem contact_cancel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (ma : ∀ x, ∃ y, M x y) (na : ∀ x, ∃ y, N x y)
    (mp : ∀ {k x y u v}, ¬ Origin Q k → M x u → M y v → Same Q k x y → Same Q k u v)
    (np : ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v)
    (mf : ∀ {x y}, M x y → Same Q f x y) (nf : ∀ {x y}, N x y → Same Q f x y)
    (oa : M o a) (ao : N a o) (xy : M x y) (yz : N y z) : SameRow Q x z := by
  refine contact_rigid (M:=Chain M N) sym loop zero rot fe run cover turn ?_ ?_
    ⟨a,oa,ao⟩ ?_ ⟨y,xy,yz⟩
  · intro u
    obtain ⟨v,uv⟩ := ma u
    obtain ⟨w,vw⟩ := na v
    exact ⟨w,v,uv,vw⟩
  · rintro _ _ _ _ _ nk ⟨_,p,q⟩ ⟨_,r,s⟩ same
    exact np nk q s (mp nk p r same)
  rintro x y ⟨_,p,q⟩ t ft
  exact (mf p t ft).trans (nf q t ft)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactReverse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Preimages and reflection of every reading are forced. Only
    names of the same row are added to the output relation. -/
theorem contact_reverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (m : ContactForward Q f M) (oe : M o e) :
    Slide Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  let A := fun x y => ∃ z, M x z ∧ SameRow Q z y
  have p : ContactForward Q f A := contact_saturate m
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,pair,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨H,q,sat⟩ := ge_saturate pair
  obtain ⟨r,orr⟩ := pair.1.1 o
  have zr := (sc_origin pair orr).mp zero
  have oo := sat o r o orr (fun t => ⟨fun h => (zr t h).elim,fun h => (zero t h).elim⟩)
  let N := fun x y => ∃ a b, H a x ∧ A a b ∧ H b y
  obtain ⟨b,surj⟩ := contact_conjugate sym p q
  have on' : N o n := ⟨o,e,oo,⟨e,oe,am_refl⟩,sat _ _ _ h am_refl⟩
  obtain ⟨z,nz⟩ := m.1 n
  have blank := contact_predecessor sym loop zero rot fe run cover nf m oe nz
  have no : A n o := ⟨z,nz,fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩⟩
  have id {x y z} (xy : N x y) (yz : A y z) : SameRow Q x z :=
    contact_cancel sym loop zero rot fe run cover turn b.1 p.1 b.2.1 p.2.1 b.2.2 p.2.2 on' no xy yz
  have onto : ∀ y, ∃ x, A x y := by
    intro y
    obtain ⟨x,yx⟩ := b.1 y
    obtain ⟨u,xu⟩ := m.1 x
    exact ⟨x,u,xu,am_rev (id yx ⟨u,xu,am_refl⟩)⟩
  refine ⟨⟨p.1,onto,?_⟩,p.2.2⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.1 nk xu yv,?_⟩
  intro same
  obtain ⟨i,ix⟩ := surj onto x
  obtain ⟨j,jy⟩ := surj onto y
  exact b.2.1 nk ix jy (fun t kt =>
    (id ix xu t).trans ((same t kt).trans (id jy yv t).symm))


/-- A one-way change suffices for the earlier frame theorem. -/
theorem contact_forward_frame (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (m : ContactForward Q f M) (oe : M o e) : ∃ o f R N, hs_frame_input Q e o f R N :=
  ⟨o,f,R,_,⟨sym,zero,.inl loop,rot,fe,
    contact_reverse sym loop zero rot fe run cover turn m oe,⟨e,oe,am_refl⟩,cover,turn⟩,repeat_closure sym loop run⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactReading
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Read a comparison step at any image of its fixed argument.
    A hit on either side certifies that the fixed row is live. -/
theorem contact_move_image (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (move : CalMove (Contact.Agree Q) o k x y)
    (pair : sc_pair Q H G) (kt : H k t) : Q x t ↔ Q y t := by
  have test (live : ¬ Origin Q t) : Q x t ↔ Q y t := by
    have ne : ¬ CalRow (Contact.Agree Q) k o := by
      intro row
      apply live
      exact (sc_origin pair kt).mp (fun j h => zero j ((calibration_row.mp row j).mp h))
    exact move ne t (frame_direction.mpr ((pair.1.2.2 kt k).mp am_unit))
  exact ⟨fun h => (test (fun z => z x (sym _ _ h))).mp h,
    fun h => (test (fun z => z y (sym _ _ h))).mpr h⟩


/-- To change the other argument, pull the fixed one back through the
    second motion and read the original step at that preimage. -/
theorem contact_move_pair (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (move : CalMove (Contact.Agree Q) o k x y)
    (pair : sc_pair Q H G) (xu : H x u) (yv : H y v) : Q k u ↔ Q k v := by
  obtain ⟨j,jk⟩ := pair.2.1.2.1 k
  have read := contact_move_image sym zero move (rb_shift_back (sc_swap sym pair)) jk
  have test : Q u k ↔ Q v k := (pair.2.2 xu jk).symm.trans (read.trans (pair.2.2 yv jk))
  exact ⟨fun h => sym _ _ (test.mp (sym _ _ h)),fun h => sym _ _ (test.mpr (sym _ _ h))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactColumn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Reading the unit column after the perpendicular motion decides
    the transverse branch. A silent row is recognized by the two
    readings together. -/
theorem contact_cover (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e) (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (read : ∀ x, ∃ a, Aligned Q e a ∧ Same Q e x a)
    (x : X) : (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x := by
  obtain ⟨y,xy⟩ := rot.1.left x
  obtain ⟨a,ea,ya⟩ := read y
  rcases contact_reach sym loop run ea with blank|⟨H,G,p,h⟩
  · have fx := rr_quiet rot.1.flip fe xy (show sx_quiet Q e y from
      fun t et yt => blank t ((ya t et).mp yt))
    obtain ⟨b,eb,xb⟩ := read x
    have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
    have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
    have fb := hs_axis_quiet sym rot fe zero
      (hs_closure_axes zero sym (repeat_closure sym loop run)) off eb
    have row := contact_both sym both ((frame_directional sym).mpr xb) fx fb
    exact .inr (am_along eb (am_rev row))
  obtain ⟨u,eu⟩ := p.2.1.1 e
  have along := (p.2.1.2.2 eu e).mp am_unit
  have yu := ((rw_same sym).mpr ya u (rw_line.mpr along)).mpr ((p.2.2 h eu).mp loop)
  obtain ⟨t,tu⟩ := rot.1.right u
  exact .inl (rw_hit sym (rw_line.mpr ((ir_aligned rot.1 fe tu).mpr along))
    ((rot.1.edge xy tu).mpr yu))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRepeatUnique
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A change fixing e fixes every point obtained from e by a line
    motion. If it moved such a point, every direction would contain e. -/
theorem repeat_fixed (sym : ∀ x y, Q x y → Q y x)
    (off : ¬ ∀ y, Contact.A Q e y) (move : pmv_pair Q H G)
    (ee : H e e) (xz : H x z) (leg : LineMotion Q A) (ex : A e x) :
    SameRow Q x z := by
  rcases pmv_spread sym move xz with same|sep
  · exact same
  apply False.elim
  apply off
  intro y
  obtain ⟨v,yv⟩ := move.1.1 y
  apply frame_direction.mpr
  rcases pmv_spread sym move yv with fixed|other
  · exact total_aligned_flip ((leg.2.2 ex y).mpr (rw_align (sep y v yv fixed)))
  exact rw_align (other e e ee am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactMotion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Change the two inputs separately. Corresponding preimages of
    the same output must agree on direction membership. -/
def ContactTransport (Q U V : X → X → Prop) :=
  (∀ x, ∃ u, U x u) ∧ (∀ u, ∃ x, U x u) ∧
  (∀ x, ∃ u, V x u) ∧ (∀ u, ∃ x, V x u) ∧
  (∀ {x y u v}, U x u → V y v → (Q x y ↔ Q u v)) ∧
  ∀ {x y u}, U x u → V y u → ∀ k, Contact.A Q k x ↔ Contact.A Q k y


theorem contact_transport (d : Bridge Q Q U) :
    ContactTransport Q U U := by
  refine ⟨d.left,d.right,d.left,d.right,d.edge,?_⟩
  intro x y u xu yu k
  obtain ⟨t,kt⟩ := d.left k
  exact frame_direction.trans ((ir_aligned d kt xu).trans
    ((ir_aligned d kt yu).symm.trans frame_direction.symm))


/-- Compare the two ways of returning from a common output. -/
theorem contact_cross (sym : ∀ x y, Q x y → Q y x) (tr : ContactTransport Q U V) :
    sc_pair Q (fun x y => ∃ u, U x u ∧ V y u) (fun x y => ∃ u, V x u ∧ U y u) := by
  obtain ⟨ul,ur,vl,vr,edge,dir⟩ := tr
  apply repeat_paired.mp
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := ul x
    obtain ⟨y,yu⟩ := vr u
    exact ⟨y,u,xu,yu⟩
  · intro y
    obtain ⟨u,yu⟩ := vl y
    obtain ⟨x,xu⟩ := ur u
    exact ⟨x,u,xu,yu⟩
  · rintro x y ⟨u,xu,yu⟩ k
    exact dir xu yu k
  · intro x
    obtain ⟨u,xu⟩ := vl x
    obtain ⟨y,yu⟩ := ur u
    exact ⟨y,u,xu,yu⟩
  · intro y
    obtain ⟨u,yu⟩ := ul y
    obtain ⟨x,xu⟩ := vr u
    exact ⟨x,u,xu,yu⟩
  · rintro x y ⟨u,xu,yu⟩ k
    exact (dir yu xu k).symm
  rintro x y z t ⟨u,xu,zu⟩ ⟨v,yv,tv⟩
  exact (edge xu yv).trans
    ((Iff.intro (sym u v) (sym v u)).trans
      ((edge tv zu).symm.trans (Iff.intro (sym t z) (sym z t))))


/-- One fixed row forces the whole first motion to fix every row.
    The blank case is handled at the point where it occurs. -/
theorem contact_fixed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (p : sc_pair Q H G) (eb : H e b) (be : SameRow Q b e) (yz : H y z) :
    SameRow Q y z := by
  obtain ⟨A,q,sat⟩ := ge_saturate p
  have ee := sat _ _ _ eb be
  have az := sat _ _ _ yz am_refl
  rcases pmv_spread sym (pmv_of q) az with row|sep
  · exact row
  rcases repeat_roots sym loop run y (rw_align (sep e e ee am_refl)) with blank|⟨B,C,u,r,eu,uy⟩
  · have zero := (sc_origin p yz).mp blank
    exact fun t => ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩
  exact repeat_fixed sym off (pmv_of q) ee az (sc_join r r).1 ⟨u,eu,uy⟩


/-- A contact at the unit survives using the first transport in
    both slots. This fixes the discrepancy at the unit, hence everywhere. -/
theorem contact_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (tr : ContactTransport Q U V) (xe : Q x e) (xa : U x a) (ei : U e i) (ai : Q a i)
    (yu : U y u) (zu : V z u) : SameRow Q y z := by
  obtain ⟨b,bi⟩ := tr.2.2.2.1 i
  have p := contact_cross sym tr
  have xb := (tr.2.2.2.2.1 xa bi).mpr ai
  have be := ge_touch (total_aligned_flip ((p.1.2.2 ⟨i,ei,bi⟩ e).mp am_unit))
    (sym x b xb) (sym x e xe)
  exact contact_fixed sym loop off run p ⟨i,ei,bi⟩ be ⟨u,yu,zu⟩


/-- All contacts are now preserved and reflected with one transport. -/
theorem contact_bridge (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (tr : ContactTransport Q U V) (xe : Q x e) (xa : U x a) (ei : U e i) (ai : Q a i) :
    Bridge Q Q U := by
  refine ⟨tr.1,tr.2.1,?_⟩
  intro p q u v pu qv
  obtain ⟨z,zv⟩ := tr.2.2.2.1 v
  have qz := contact_agree sym loop off run tr xe xa ei ai qv zv
  exact (rw_column sym qz).trans (tr.2.2.2.2.1 pu zv)


/-- For the perpendicular transport, self-contact of one image suffices. -/
theorem contact_perp (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (tr : ContactTransport Q U V) (ei : U e i) (ii : Q i i)
    (quiet : ∀ x u, U x u → ∀ y, Contact.A Q y x → ¬ Q y u) :
    hs_perp_motion Q U :=
  ⟨contact_bridge sym loop off run tr loop ei ei ii,
    fun x u xu y yx => quiet x u xu y (frame_direction.mpr yx)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactOutput
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The target of a local change only has to be silent on the other
    reading. The change need carry just the displayed contact in
    common order. The remaining contacts and the target axis follow. -/
theorem contact_place (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (place : ∀ x, Q x e → ∃ U V a i, ContactTransport Q U V ∧
      U x a ∧ U e i ∧ Q a i ∧ ∀ t, Contact.A Q f t → ¬ Q a t) :
    ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  intro x xe
  obtain ⟨U,V,a,i,tr,xa,ei,ai,quiet⟩ := place x xe
  have off : ¬ ∀ y, Contact.A Q e y := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  exact ⟨a,U,contact_bridge sym loop off run tr xe xa ei ai,xa,(cover a).resolve_left
    (fun ⟨t,ft,at'⟩ => quiet t (frame_direction.mpr (rw_align ft)) at')⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactCriterion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- At any perpendicular representative, the two readings separate
    rows. The axis of the recovered chart need not use this name. -/
theorem contact_joint (w : rw_marked Q e o a M D P) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have af := (rsl_reverse_line w f).mp (fun t et => hs_perp_line rot fe (rw_align et))
  obtain ⟨_,_,p,h⟩ := rsl_orbit w (rsl_nf w) nf af
  intro x y ex fx
  exact av_separate w ((frame_directional w.1).mp ex)
    (rsl_read w.1 (rb_shift_back p) h ((frame_directional w.1).mp fx))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactSeed
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Every reading at the mark has a representative along it.
    The transverse reading therefore supplies the blank. -/
theorem contact_empty (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (read : ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) :
    ∃ o, Origin Q o := by
  obtain ⟨o,eo,fo⟩ := read f
  refine ⟨o,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp eo) with blank|⟨_,_,p,h⟩
  · exact blank
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have along := (p.2.1.2.2 ev e).mp am_unit
  have ov := (p.2.2 h ev).mp loop
  exact (hs_perp_line rot fe along ((fo v (frame_direction.mpr along)).mpr ov)).elim


/-- A single hit after changing the transverse mark determines
    where the blank goes. No particular name of the blank is fixed. -/
theorem contact_land (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) (ou : M o u) :
    SameRow Q u e := by
  have ne : ¬ Origin Q e := fun z => z e loop
  have fo : Same Q e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have ue := (m.2.1 ne fy ou fo e (.inl rfl)).mp ye
  exact contact_equal sym loop rot fe both
    (fun t ft ut => zero t ((m.2.2 ou t ft).mpr ut)) ue


/-- Precisely the tests used on contacts before reconstructing a
    solution. This definition mentions no sum, multiplication,
    evaluator, table, slide, inverse, turn period or exponent. -/
def DirectionTests (Q : X → X → Prop) (e : X) :=
  (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Contact.Reproduce Q e ∧
  (∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) ∧
  ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
    (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
    (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) ∧
    ∀ x, Q x e → ∃ U V a i, ContactTransport Q U V ∧
      U x a ∧ U e i ∧ Q a i ∧ ∀ t, Contact.A Q f t → ¬ Q a t


theorem contact_frame (h : DirectionTests Q e) :
    ∃ o f R N, hs_frame_input Q e o f R N := by
  obtain ⟨sym,loop,run,read,_,_,f,_,tr,fe,ej,jj,quiet,both,⟨_,_,m,fy,ye⟩,place⟩ := h
  have off : ¬ ∀ y, Contact.A Q e y := fun all => quiet f e fe e (all f) loop
  have rot := contact_perp sym loop off run tr ej jj quiet
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run read
  have cover := contact_cover sym loop zero rot fe run both
    (fun x => (read x).imp (fun _ h => ⟨frame_direction.mp h.1,(frame_directional sym).mp h.2⟩))
  have turn := contact_place sym loop rot fe run cover place
  obtain ⟨u,ou⟩ := m.1 o
  have row := contact_land sym loop zero rot fe both m fy ye ou
  exact contact_forward_frame sym loop zero rot fe run cover turn
    (contact_saturate m) ⟨u,ou,row⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyUnique
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Following a forward change by the inverse slide fixes the blank
    if the two changes start there with the same image. -/
theorem early_coincide (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (ma : M o a) (n : Slide Q f N) (na : N o a)
    (mx : M x u) (nx : N x v) : SameRow Q u v := by
  obtain ⟨b,bu⟩ := n.toParallel.onto u
  have rev := parallel_reverse n.toParallel
  have back : ContactForward Q f (fun x y => N y x) :=
    ⟨rev.total,fun nk h g => (rev.compare nk h g).mp,fun h t ft => (n.along h t ft).symm⟩
  have xb := early_cancel sym loop zero rot fe run cover both m back ma na mx bu
  exact pmx_row sym (pmx_of n.toParallel) bu nx (am_rev xb)


/-- A slide in the given direction is fixed on rows by its value
    on the blank. That value can be any common output. -/
theorem early_slides (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : Slide Q f M) (ma : M o a) (n : Slide Q f N) (na : N o a)
    (mx : M x u) (nx : N x v) : SameRow Q u v :=
  early_coincide sym loop zero rot fe run cover both
    ⟨m.toParallel.total,fun nk h g => (m.toParallel.compare nk h g).mp,m.along⟩ ma n na mx nx

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyAdd
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Add along the reference axis by using the same slide on the
    blank and on the input. The input can be off the axis. -/
def AxisSum (Q : X → X → Prop) (f o a x u : X) :=
  ∃ M, Slide Q f M ∧ M o a ∧ M x u


theorem axis_slide_sat (m : Slide Q f M) :
    Slide Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := m.toParallel.total x
    exact ⟨y,y,xy,am_refl⟩
  · intro y
    obtain ⟨x,xy⟩ := m.toParallel.onto y
    exact ⟨x,y,xy,am_refl⟩
  · rintro k x y u v nk ⟨a,xa,au⟩ ⟨b,yb,bv⟩
    exact (m.toParallel.compare nk xa yb).trans
      ⟨fun h t kt => (au t).symm.trans ((h t kt).trans (bv t)),
       fun h t kt => (au t).trans ((h t kt).trans (bv t).symm)⟩
  rintro x y ⟨a,xa,ay⟩ t ft
  exact (m.along xa t ft).trans (ay t)


theorem axis_slide_back (m : Slide Q f M) : Slide Q f (fun x y => M y x) :=
  ⟨parallel_reverse m.toParallel,fun h t ft => (m.along h t ft).symm⟩


theorem axis_slide_chain (m : Slide Q f M) (n : Slide Q f N) :
    Slide Q f (fun x z => ∃ y, M x y ∧ N y z) := by
  refine ⟨chain_parallel m.toParallel n.toParallel,?_⟩
  rintro x z ⟨y,xy,yz⟩ t ft
  exact (m.along xy t ft).trans (n.along yz t ft)


theorem axis_sum_left (o f x : X) : AxisSum Q f o o x x := by
  refine ⟨Eq,⟨⟨fun y => ⟨y,rfl⟩,fun y => ⟨y,rfl⟩,?_⟩,?_⟩,rfl,rfl⟩
  · rintro _ _ _ _ _ _ rfl rfl
    exact Iff.rfl
  rintro _ _ rfl _ _
  exact Iff.rfl


theorem axis_sum_move (sym : ∀ x y, Q x y → Q y x) (h : AxisSum Q f o a x u)
    (ab : SameRow Q a b) (xy : SameRow Q x y) (uv : SameRow Q u v) :
    AxisSum Q f o b y v := by
  obtain ⟨M,m,oa,xu⟩ := h
  obtain ⟨z,yz⟩ := m.toParallel.total y
  have uz := pmx_row sym (pmx_of m.toParallel) xu yz xy
  exact ⟨_,axis_slide_sat m,⟨a,oa,ab⟩,z,yz,am_trans (am_rev uz) uv⟩


/-- Paired changes pull back every comparison before and after the
    slide, so they transport the addition rule. -/
theorem axis_slide_pair (sym : ∀ x y, Q x y → Q y x) (m : Slide Q f M)
    (p : sc_pair Q H G) :
    Slide Q f (fun x y => ∃ a b, H a x ∧ M a b ∧ H b y) := by
  have fw : ContactForward Q f M :=
    ⟨m.toParallel.total,fun nk h g => (m.toParallel.compare nk h g).mp,m.along⟩
  obtain ⟨s,onto⟩ := contact_conjugate sym fw p
  refine ⟨⟨s.1,onto m.toParallel.onto,?_⟩,s.2.2⟩
  rintro k x y u v nk ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩
  exact ⟨s.2.1 nk ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩,
    fun h => hs_pair_same sym (rb_shift_back p) ax cy
      ((m.toParallel.compare nk ab cd).mpr (hs_pair_same sym p bu dv h))⟩


theorem axis_sum_pair (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (p : sc_pair Q H G) (h : AxisSum Q f o a x u) (ab : H a b) (xy : H x y) (uv : H u v) :
    AxisSum Q f o b y v := by
  obtain ⟨M,m,oa,xu⟩ := h
  obtain ⟨C,q,sat⟩ := ge_saturate p
  obtain ⟨t,ot⟩ := p.1.1 o
  have z := (sc_origin p ot).mp zero
  have oo := sat o t o ot (fun i => ⟨fun k => (z i k).elim,fun k => (zero i k).elim⟩)
  exact ⟨_,axis_slide_pair sym m q,
    ⟨o,a,oo,oa,sat _ _ _ ab am_refl⟩,x,u,sat _ _ _ xy am_refl,xu,sat _ _ _ uv am_refl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyAddLaws
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The available displacements lie on the reference axis. -/
theorem axis_sum_axis (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (h : AxisSum Q f o a x u) :
    Aligned Q e a := by
  obtain ⟨_,m,oa,_⟩ := h
  exact (cover a).resolve_left (fun ⟨t,ft,at'⟩ => zero t ((m.along oa t ft).mpr at'))


theorem axis_sum_closed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (h : AxisSum Q f o a x u) (ex : Aligned Q e x) : Aligned Q e u := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have quiet := hs_axis_quiet sym rot fe zero
    (fun al => hs_closure_axes zero sym (repeat_closure sym loop run) al) off ex
  obtain ⟨_,m,_,xu⟩ := h
  exact (cover u).resolve_left (fun ⟨t,ft,ut⟩ => quiet t ft ((m.along xu t ft).mpr ut))


/-- Conjugate the unit slide by a paired change taking the mark to
    the requested displacement. -/
theorem axis_sum_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (run : Contact.Reproduce Q e) (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (x : X) : ∃ u, AxisSum Q f o a x u := by
  rcases contact_reach sym loop run ea with blank|⟨_,_,p,ha⟩
  · have oa : SameRow Q o a := fun t => ⟨fun h => (zero t h).elim,fun h => (blank t h).elim⟩
    exact ⟨x,axis_sum_move sym (axis_sum_left o f x) oa am_refl am_refl⟩
  obtain ⟨y,yx⟩ := p.1.2.1 x
  obtain ⟨z,yz⟩ := slide.toParallel.total y
  obtain ⟨u,zu⟩ := p.1.1 z
  have h : AxisSum Q f o e y z := ⟨T,slide,oe,yz⟩
  exact ⟨u,axis_sum_pair sym zero p h ha yx zu⟩


theorem axis_sum_single (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ab : AxisSum Q f o a x u) (ac : AxisSum Q f o a x v) : SameRow Q u v := by
  obtain ⟨_,m,ma,mx⟩ := ab
  obtain ⟨_,n,na,nx⟩ := ac
  exact early_slides sym loop zero rot fe run cover both m ma n na mx nx


/-- Composing two slides proves the associative law, even on an
    input outside the reference direction. -/
theorem axis_sum_join (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ab : AxisSum Q f o a b c) (bx : AxisSum Q f o b x y) (ay : AxisSum Q f o a y z) :
    AxisSum Q f o c x z := by
  obtain ⟨_,m,ma,bc⟩ := ab
  obtain ⟨_,n,nb,xy⟩ := bx
  obtain ⟨u,yu⟩ := m.toParallel.total y
  have uz := axis_sum_single sym loop zero rot fe run cover both ⟨_,m,ma,yu⟩ ay
  exact ⟨_,axis_slide_chain n (axis_slide_sat m),⟨b,nb,c,bc,am_refl⟩,y,xy,u,yu,uz⟩


theorem axis_sum_assoc (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ab : AxisSum Q f o a b c) (bx : AxisSum Q f o b x y) (ay : AxisSum Q f o a y z)
    (cx : AxisSum Q f o c x u) : SameRow Q z u :=
  axis_sum_single sym loop zero rot fe run cover both
    (axis_sum_join sym loop zero rot fe run cover both ab bx ay) cx


/-- Two displacements that cancel the same input agree. -/
theorem axis_sum_cancel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ax : AxisSum Q f o a x o) (bx : AxisSum Q f o b x o) : SameRow Q a b := by
  obtain ⟨_,m,ma,xo⟩ := ax
  obtain ⟨_,n,nb,yo⟩ := bx
  obtain ⟨v,va⟩ := n.toParallel.onto a
  have ov := early_slides sym loop zero rot fe run cover both
    (axis_slide_back m) xo (axis_slide_back n) yo ma va
  exact pmx_row sym (pmx_of n.toParallel) va nb (am_rev ov)


theorem axis_sum_reverse (h : AxisSum Q f o a x u) :
    ∃ d, AxisSum Q f o a d o ∧ AxisSum Q f o d a o ∧ AxisSum Q f o d u x := by
  obtain ⟨_,m,ma,xu⟩ := h
  obtain ⟨d,do'⟩ := m.toParallel.onto o
  exact ⟨d,⟨_,m,ma,do'⟩,⟨_,axis_slide_back m,do',ma⟩,_,axis_slide_back m,do',xu⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyAddComm
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A single paired change gives all axial additive inverses. The
    predecessor of the blank under the unit slide fixes this change.
    Commutativity of paired changes transports it to every other row. -/
theorem axis_sum_negation (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) :
    ∃ H G, sc_pair Q H G ∧ ∀ x y, Aligned Q e x → H x y → AxisSum Q f o x y o := by
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => zero t ((slide.along no t ft).mp nt))
  have live : ¬ Origin Q n := by
    intro zn
    have on' : SameRow Q o n := fun t => ⟨fun h => (zero t h).elim,fun h => (zn t h).elim⟩
    exact zero e ((pmx_row sym (pmx_of slide.toParallel) oe no on' e).mp loop)
  obtain ⟨H,G,p,hn⟩ := (contact_reach sym loop run en).resolve_left live
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_closure_axes zero sym (repeat_closure sym loop run) al
  have row {x} (zx : Origin Q x) : SameRow Q o x :=
    fun t => ⟨fun h => (zero t h).elim,fun h => (zx t h).elim⟩
  refine ⟨H,G,p,?_⟩
  intro x y ex xy
  rcases contact_reach sym loop run ex with zx|⟨A,B,q,ax⟩
  · exact axis_sum_move sym (axis_sum_left o f o) (row zx) (row ((sc_origin p xy).mp zx)) am_refl
  obtain ⟨b,nb⟩ := q.1.1 n
  obtain ⟨z,oz⟩ := q.1.1 o
  have by' := hs_pencil_commute sym rot fe zero slide oe axes off p q hn nb ax xy
  have xb := axis_sum_pair sym zero q (show AxisSum Q f o e n o from ⟨T,slide,oe,no⟩) ax nb oz
  exact axis_sum_move sym xb am_refl by' (am_rev (row ((sc_origin q oz).mp zero)))


/-- Conjugation by the change above preserves sums. Since it also
    gives inverses, the order of the two summands is immaterial. -/
theorem axis_sum_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ab : AxisSum Q f o a b c) (eb : Aligned Q e b) : AxisSum Q f o b a c := by
  have ea := axis_sum_axis zero cover ab
  have ec := axis_sum_closed sym loop zero rot fe run cover ab eb
  obtain ⟨H,G,p,neg⟩ := axis_sum_negation sym loop zero rot fe run cover slide oe
  obtain ⟨x,ax⟩ := p.1.1 a
  obtain ⟨y,by'⟩ := p.1.1 b
  obtain ⟨z,cz⟩ := p.1.1 c
  have xy := axis_sum_pair sym zero p ab ax by' cz
  obtain ⟨u,au⟩ := axis_sum_total sym loop zero run slide oe ea z
  have oy := axis_sum_join sym loop zero rot fe run cover both (neg _ _ ea ax) xy au
  have uy := axis_sum_single sym loop zero rot fe run cover both oy (axis_sum_left o f y)
  obtain ⟨d,ba⟩ := axis_sum_total sym loop zero run slide oe eb a
  have dz := axis_sum_join sym loop zero rot fe run cover both ba
    (axis_sum_move sym au am_refl am_refl uy) (neg _ _ eb by')
  have dc := axis_sum_cancel sym loop zero rot fe run cover both dz (neg _ _ ec cz)
  exact axis_sum_move sym ba am_refl am_refl dc


/-- Hence two slides in the same direction commute on every row,
    including rows outside the axis. -/
theorem axis_slide_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (m : Slide Q f M) (n : Slide Q f N) (xy : M x y) (yz : N y z) (xu : N x u) (uv : M u v) :
    SameRow Q z v := by
  obtain ⟨a,oa⟩ := m.toParallel.total o
  obtain ⟨b,ob⟩ := n.toParallel.total o
  obtain ⟨c,ac⟩ := n.toParallel.total a
  obtain ⟨d,bd⟩ := m.toParallel.total b
  have ba : AxisSum Q f o b a c := ⟨N,n,ob,ac⟩
  have ab : AxisSum Q f o a b d := ⟨M,m,oa,bd⟩
  have bc := axis_sum_comm sym loop zero rot fe run cover both slide oe ba
    (axis_sum_axis zero cover ab)
  have dc := axis_sum_single sym loop zero rot fe run cover both ab bc
  exact early_slides sym loop zero rot fe run cover both
    (axis_slide_chain m n) ⟨a,oa,ac⟩ (axis_slide_sat (axis_slide_chain n m))
    ⟨d,⟨b,ob,bd⟩,dc⟩ ⟨y,xy,yz⟩ ⟨v,⟨u,xu,uv⟩,am_refl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRepeatTable
namespace Contact
variable {X : Type} (K L : X → X → X → Prop)

/-- Read a single cell in the two orders on either face. -/
def Opposite (u v : X) :=
  ∃ p q, (K p q u ∧ K q p v) ∨ (L p q u ∧ L q p v)

end Contact

-- RHReadingRaw
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e a x y u v : X}

/-- Read a cell at the reference row. A nonblank reading requires
    a positive test of the cell. All tests come from Q itself. -/
def RawRead (Q : X → X → Prop) (e x y a : X) : Prop :=
  Contact.A Q e a ∧ Contact.Match Q x y e a ∧
    (Origin Q a ∨ ∃ H G i, Contact.Paired Q H G ∧ H x i ∧ Q i y)


/-- A hit on a reported value rules out the blank alternative in
    the reading that produced it. -/
theorem raw_detect (read : RawRead Q e x y v)
    (hit : ∃ H G i, Contact.Paired Q H G ∧ H v i ∧ Q i u) :
    ∃ H G i, Contact.Paired Q H G ∧ H x i ∧ Q i y := by
  rcases read.2.2 with blank|test
  · obtain ⟨H,G,i,p,vi,iu⟩ := hit
    exact ((sc_origin (repeat_paired.mp p) vi).mp blank u iu).elim
  exact test


/-- The direction consists exactly of the readings of opposite
    readings. Even a blank name occurs, via its own diagonal cell. -/
theorem raw_reproduce (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    Contact.Reproduce Q e ↔ ∀ a, Contact.A Q e a ↔
      ∃ x y u v, RawRead Q e x y u ∧ RawRead Q e y x v ∧ RawRead Q e v u a := by
  constructor
  · intro run a
    refine ⟨?_,fun ⟨_,_,_,_,_,_,read⟩ => read.1⟩
    intro ea
    rcases run a ea with blank|⟨x,y,u,v,eu,ev,xy,yx,read,hit⟩
    · have self : RawRead Q e a a a :=
        ⟨ea,fun _ _ _ i j _ _ =>
          ⟨fun h => (blank i (sym _ _ h)).elim,fun h => (blank j (sym _ _ h)).elim⟩,
          .inl blank⟩
      exact ⟨a,a,a,a,self,self,self⟩
    obtain ⟨H,G,p,hu,gv⟩ := repeat_legs sym loop eu ev xy yx hit
    obtain ⟨z,ez⟩ := p.2.1.1 e
    have g := sc_swap sym p
    have vu : RawRead Q e v u a :=
      ⟨ea,fun A B q i j vi ej => (read A B q j i ej vi).symm,
        .inr ⟨_,_,z,repeat_paired.mpr (sc_join g g),⟨e,gv,ez⟩,sym _ _ ((p.2.2 hu ez).mp loop)⟩⟩
    refine ⟨x,y,u,v,⟨eu,xy,.inr ?_⟩,⟨ev,yx,.inr hit⟩,vu⟩
    obtain ⟨A,B,i,q,yi,ix⟩ := hit
    obtain ⟨j,jx⟩ := q.2.1.2.1 x
    exact ⟨_,_,j,repeat_paired.mpr (rb_shift_back (sc_swap sym (repeat_paired.mp q))),
      jx,sym _ _ ((q.2.2 yi jx).mpr ix)⟩
  intro fixed a ea
  obtain ⟨x,y,u,v,left,right,last⟩ := (fixed a).mp ea
  rcases last.2.2 with blank|hit
  · exact .inl blank
  exact .inr ⟨x,y,u,v,left.1,right.1,left.2.1,right.2.1,
    fun A B q i j ei vj => (last.2.1 A B q j i vj ei).symm,raw_detect right hit⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReadingMatch
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem raw_self : Contact.Match Q x y x y :=
  fun _ _ p _ _ xi xj => sc_row (repeat_paired.mp p) xi xj y


theorem raw_flip (h : Contact.Match Q x y u v) : Contact.Match Q u v x y :=
  fun _ _ p _ _ ui xj => (h _ _ p _ _ xj ui).symm


theorem raw_chain (l : Contact.Match Q x y u v) (r : Contact.Match Q u v a b) :
    Contact.Match Q x y a b := by
  intro H G p i j xi aj
  obtain ⟨t,ut⟩ := p.1.1 u
  exact (l H G p i t xi ut).trans (r H G p t j ut aj)


/-- A matching reference name carries its own evidence of detection
    once the direction reproduces. -/
theorem raw_of_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Contact.A Q e a)
    (m : Contact.Match Q x y e a) : RawRead Q e x y a := by
  refine ⟨ea,m,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨H,G,p,ha⟩
  · exact .inl z
  obtain ⟨t,et⟩ := p.2.1.1 e
  obtain ⟨i,xi⟩ := p.2.1.1 x
  have pair := repeat_paired.mpr (sc_swap sym p)
  exact .inr ⟨G,H,i,pair,xi,(m G H pair i t xi et).mpr (sym _ _ ((p.2.2 ha et).mp loop))⟩


/-- Reference cells test all names in their own direction. -/
theorem raw_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (m : Contact.Match Q e x e y) :
    Contact.Agree Q e x y := by
  intro t et
  rcases contact_reach sym loop run (frame_direction.mp et) with z|⟨_,_,p,h⟩
  · exact ⟨fun q => (z x (sym _ _ q)).elim,fun q => (z y (sym _ _ q)).elim⟩
  have w := m _ _ (repeat_paired.mpr p) t t h h
  exact ⟨fun q => sym _ _ (w.mp (sym _ _ q)),fun q => sym _ _ (w.mpr (sym _ _ q))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReadingAxis
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q H G : X → X → Prop} {e a b c x y u v : X}

/-- Testing the transposed cells amounts to testing their originals
    with the inverse partner. -/
theorem raw_transpose (sym : ∀ x y, Q x y → Q y x) (m : Contact.Match Q x y u v) :
    Contact.Match Q y x v u := by
  intro A B p i j yi vj
  obtain ⟨s,sx⟩ := p.2.1.2.1 x
  obtain ⟨t,tu⟩ := p.2.1.2.1 u
  have inv := repeat_paired.mpr (rb_shift_back (sc_swap sym (repeat_paired.mp p)))
  have test := m _ _ inv s t sx tu
  have row : Q y s ↔ Q v t :=
    ⟨fun h => sym _ _ (test.mp (sym _ _ h)),fun h => sym _ _ (test.mpr (sym _ _ h))⟩
  exact (p.2.2 yi sx).symm.trans (row.trans (p.2.2 vj tu))


/-- Pull both second arguments back through the same partner.
    The first arguments remain available for every paired test. -/
theorem raw_second (m : Contact.Match Q x y u v) (p : sc_pair Q H G)
    (by' : G b y) (cv : G c v) : Contact.Match Q x b u c := by
  intro A B r i j xi uj
  obtain ⟨s,is'⟩ := p.1.1 i
  obtain ⟨t,jt⟩ := p.1.1 j
  have q := repeat_paired.mpr (sc_join (repeat_paired.mp r) p)
  have test := m _ _ q s t ⟨i,xi,is'⟩ ⟨j,uj,jt⟩
  exact (p.2.2 is' by').trans (test.trans (p.2.2 jt cv).symm)


/-- The opposite readings determine one another at the reference.
    Transposing the final comparison gives a reading of (a,e). -/
theorem raw_axis_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Contact.A Q e a) :
    Origin Q a ∨ ∃ z, Contact.A Q e z ∧ Contact.Match Q a e e z := by
  rcases run a ea with zero|⟨x,y,u,v,eu,ev,xy,yx,read,hit⟩
  · exact .inl zero
  obtain ⟨H,G,p,_,ve⟩ := repeat_legs sym loop eu ev xy yx hit
  obtain ⟨z,zv⟩ := p.2.1.2.1 v
  have ez := frame_direction.mpr ((p.2.1.2.2 zv e).mpr (frame_direction.mp ev))
  have ue := raw_chain (raw_transpose sym (raw_flip xy)) yx
  exact .inr ⟨z,ez,raw_chain (raw_transpose sym read) (raw_second ue p ve zv)⟩


/-- Reproduction supplies readings for every pair on the reference
    direction, even when one or both rows are blank. -/
theorem raw_axis_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Contact.A Q e a) (eb : Contact.A Q e b) :
    ∃ z, RawRead Q e a b z := by
  rcases raw_axis_match sym loop run ea with zero|⟨z,ez,m⟩
  · refine ⟨a,ea,?_,.inl zero⟩
    intro A B p i j ai _
    have blank := (sc_origin (repeat_paired.mp p) ai).mp zero
    exact ⟨fun h => (blank b h).elim,fun h => (zero j (sym _ _ h)).elim⟩
  rcases contact_reach sym loop run (frame_direction.mp eb) with zero|⟨H,G,p,hb⟩
  · refine ⟨b,eb,?_,.inl zero⟩
    intro A B q i j _ _
    exact ⟨fun h => (zero i (sym _ _ h)).elim,fun h => (zero j (sym _ _ h)).elim⟩
  have q := rb_shift_back (sc_swap sym p)
  obtain ⟨c,cz⟩ := q.2.1.2.1 z
  have ec := frame_direction.mpr ((q.2.1.2.2 cz e).mpr (frame_direction.mp ez))
  exact ⟨c,raw_of_match sym loop run ec (raw_second m q hb cz)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReadingReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A complete report at one cell suffices to reproduce all its
    answers, including their names, by comparing opposite outputs. -/
theorem raw_again (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (read : RawRead Q e x y a) :
    ∃ u v, Contact.Opposite (RawRead Q e) (RawRead Q e) u v ∧ RawRead Q e v u a ∧
      ∀ b, (Contact.A Q e b ∧ Contact.Match Q x y e b) ↔ RawRead Q e v u b := by
  obtain ⟨p,q,u,v,pq,qp,vu⟩ := ((raw_reproduce sym loop).mp run a).mp read.1
  have m := raw_chain read.2.1 (raw_flip vu.2.1)
  exact ⟨u,v,⟨p,q,.inl ⟨pq,qp⟩⟩,vu,fun _ =>
    ⟨fun b => raw_of_match sym loop run b.1 (raw_chain (raw_flip m) b.2),
      fun b => ⟨b.1,raw_chain m b.2.1⟩⟩⟩


/-- Compare each cell with the two outputs of a single cell in
    opposite orders. Require exactly the same reference readings
    for all names and at least one actual answer. -/
def WholeReading (Q : X → X → Prop) (e : X) :=
  let T := RawRead Q e
  ∀ x y, ∃ u v, Contact.Opposite T T u v ∧ (∃ a, T v u a) ∧
    ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ T v u a


/-- The extra content of requiring exact return on every input is
    precisely availability of a reading at every cell. -/
theorem raw_whole (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    WholeReading Q e ↔ Contact.Reproduce Q e ∧ ∀ x y, ∃ a, RawRead Q e x y a := by
  constructor
  · intro all
    have run : Contact.Reproduce Q e := by
      apply (raw_reproduce sym loop).mpr
      intro a
      refine ⟨?_,fun ⟨_,_,_,_,_,_,v⟩ => v.1⟩
      intro ea
      obtain ⟨u,v,⟨p,q,pair⟩,_,eq⟩ := all e a
      obtain ⟨pq,qp⟩ := Or.elim pair (fun h => h) (fun h => h)
      exact ⟨p,q,u,v,pq,qp,(eq a).mp ⟨ea,raw_self⟩⟩
    refine ⟨run,?_⟩
    intro x y
    obtain ⟨_,_,_,⟨a,h⟩,eq⟩ := all x y
    exact ⟨a,raw_of_match sym loop run h.1 ((eq a).mpr h).2⟩
  rintro ⟨run,total⟩ x y
  obtain ⟨a,read⟩ := total x y
  obtain ⟨u,v,p,vu,eq⟩ := raw_again sym loop run read
  exact ⟨u,v,p,⟨a,vu⟩,eq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReadingUnit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- On the reference direction agreement at all reachable tests
    fixes the full row, even if its name need not be unique. -/
theorem raw_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (l : RawRead Q e x y a) (r : RawRead Q e x y b) :
    Contact.Row Q a b := by
  have same := raw_agree sym loop run (raw_chain (raw_flip l.2.1) r.2.1)
  rcases contact_reach sym loop run (frame_direction.mp l.1) with za|⟨_,_,p,h⟩
  · rcases contact_reach sym loop run (frame_direction.mp r.1) with zb|⟨_,_,p,h⟩
    · exact fun t => ⟨fun q => (za t q).elim,fun q => (zb t q).elim⟩
    obtain ⟨t,et⟩ := p.2.1.1 e
    have along := frame_direction.mpr ((p.2.1.2.2 et e).mp am_unit)
    exact (za t ((same t along).mpr ((p.2.2 h et).mp loop))).elim
  obtain ⟨t,et⟩ := p.2.1.1 e
  have along := frame_direction.mpr ((p.2.1.2.2 et e).mp am_unit)
  have live := (p.2.2 h et).mp loop
  have ab := total_aligned_flip ((p.1.2.2 h b).mp (total_aligned_flip (frame_direction.mp r.1)))
  exact ge_touch ab live ((same t along).mp live)


/-- Reversing a cell reverses its reading by the same operation on
    the reference direction. The operation squares to the identity
    on rows. No scalar involution is supplied. -/
theorem raw_involution (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Contact.A Q e a) :
    ∃ b, RawRead Q e a e b ∧ RawRead Q e b e a ∧
      ∀ x y, RawRead Q e x y a ↔ RawRead Q e y x b := by
  obtain ⟨b,ab⟩ := raw_axis_total sym loop run ea (.inl (fun _ => Iff.rfl))
  have ba := raw_of_match sym loop run ea (raw_flip (raw_transpose sym ab.2.1))
  exact ⟨b,ab,ba,fun _ _ =>
    ⟨fun h => raw_of_match sym loop run ab.1 (raw_chain (raw_transpose sym h.2.1) ab.2.1),
      fun h => raw_of_match sym loop run ea (raw_chain (raw_transpose sym h.2.1) ba.2.1)⟩⟩


/-- Requiring all cells to return entails the old representative
    requirement. Only cells with the mark in the first slot are used. -/
theorem raw_projection (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (all : WholeReading Q e) (x : X) :
    ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp all
  obtain ⟨a,h⟩ := total e x
  exact ⟨a,h.1,raw_agree sym loop run h.2.1⟩


/-- The original contact relation is the exact unit fibre of the
    returned table, before any choice of coordinates. -/
theorem raw_contact (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (all : WholeReading Q e) (x y : X) : Q x y ↔ RawRead Q e x y e := by
  have read (a : X) (h : RawRead Q e x y a) : Q x y ↔ Q e a :=
    h.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) x e rfl rfl
  refine ⟨?_,fun h => (read e h).mpr loop⟩
  intro hit
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp all
  obtain ⟨a,h⟩ := total x y
  have same := ge_touch (frame_direction.mp h.1) loop (sym _ _ ((read a h).mp hit))
  apply raw_of_match sym loop run (.inl (fun _ => Iff.rfl))
  exact fun _ _ p _ j xi ej => (h.2.1 _ _ p _ j xi ej).trans (rw_column sym same).symm

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyAdjoint
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Renaming an output within its row leaves the reported reading intact. -/
theorem early_rename (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (r : RawRead Q e x y a) (ab : SameRow Q a b) :
    RawRead Q e x y b := by
  apply raw_of_match sym loop run (frame_direction.mpr (am_along (frame_direction.mp r.1) ab))
  exact fun _ _ p _ _ xi ej => (r.2.1 _ _ p _ _ xi ej).trans (rw_column sym ab)


/-- Apply the inverse first change to the two reference cells.
    Their shared hit identifies the reading with the preimage under
    the second change. The changes need not commute. -/
theorem early_adjoint (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (p : sc_pair Q H G) (ea : H e a) (be : G b e) :
    RawRead Q e a e b := by
  have dir := (p.1.2.2 ea e).mp am_unit
  obtain ⟨z,read⟩ := raw_axis_total sym loop run (frame_direction.mpr dir)
    (.inl (fun _ => Iff.rfl))
  obtain ⟨j,je⟩ := p.1.2.1 e
  have jz := (read.2.1 _ _ (repeat_paired.mpr (rb_shift_back p)) e j ea je).mp loop
  have jb := (p.2.2 je be).mpr loop
  have zb := (p.2.1.2.2 be z).mpr (total_aligned_flip (frame_direction.mp read.1))
  exact early_rename sym loop run read (ge_touch zb (sym _ _ jz) (sym _ _ jb))


theorem early_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (off : ¬ ∀ y, Contact.A Q e y) (p : pmv_pair Q H G) : sc_pair Q H G :=
  rw_motion_reflect sym (fun a => hs_closure_axes zero sym (repeat_closure sym loop run) a)
    (fun h => off (fun _ => frame_direction.mpr (h _))) p


/-- The adjoint graph used by the original arithmetic is the unit
    column of the reading, restricted to its reference direction. -/
theorem early_star_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (off : ¬ ∀ y, Contact.A Q e y) :
    am_star Q e o a b ↔ Contact.A Q e a ∧ RawRead Q e a e b := by
  constructor
  · rintro (⟨ao,bo⟩|⟨H,G,p,ea,be⟩)
    · have za : Origin Q a := fun t h => zero t ((ao t).mp h)
      have zb : Origin Q b := fun t h => zero t ((bo t).mp h)
      refine ⟨.inr (fun ⟨t,_,q⟩ => za t q),.inr (fun ⟨t,_,q⟩ => zb t q),?_,.inl zb⟩
      intro H G pair i j ai _
      have zi := (sc_origin (repeat_paired.mp pair) ai).mp za
      exact ⟨fun h => (zi e h).elim,fun h => (zb j (sym _ _ h)).elim⟩
    have q := early_reflect sym loop run zero off p
    exact ⟨frame_direction.mpr ((q.1.2.2 ea e).mp am_unit),early_adjoint sym loop run q ea be⟩
  rintro ⟨ea,r⟩
  rcases contact_reach sym loop run (frame_direction.mp ea) with za|⟨_,_,p,h⟩
  · have zb : Origin Q b := by
      rcases r.2.2 with z|⟨_,_,i,q,ai,ie⟩
      · exact z
      exact ((sc_origin (repeat_paired.mp q) ai).mp za e ie).elim
    have row {u} (z : Origin Q u) : SameRow Q u o :=
      fun t => ⟨fun g => (z t g).elim,fun g => (zero t g).elim⟩
    exact .inl ⟨row za,row zb⟩
  obtain ⟨j,je⟩ := p.2.1.2.1 e
  have jb := raw_unique sym loop run (early_adjoint sym loop run p h je) r
  obtain ⟨_,q,sat⟩ := ge_saturate (rb_shift_back (sc_swap sym p))
  exact .inr ⟨_,_,pmv_of (sc_swap sym (rb_shift_back q)),h,sat _ _ _ je jb⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyAction
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The earlier multiplication relation is entirely determined by
    contacts and paired changes, including its values away from the axis. -/
theorem early_action (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y) :
    am_mul Q e o a x z ↔ (Origin Q a ∧ Origin Q z) ∨
      ∃ H G, sc_pair Q H G ∧ H e a ∧ H x z := by
  constructor
  · rintro (⟨ao,zo⟩|⟨_,_,p,ea,xz⟩)
    · exact .inl ⟨fun t h => zero t ((ao t).mp h),fun t h => zero t ((zo t).mp h)⟩
    exact .inr ⟨_,_,early_reflect sym loop run zero off p,ea,xz⟩
  rintro (⟨za,zz⟩|⟨_,_,p,ea,xz⟩)
  · have row {u} (zu : Origin Q u) : SameRow Q u o := fun t =>
      ⟨fun h => (zu t h).elim,fun h => (zero t h).elim⟩
    exact .inl ⟨row za,row zz⟩
  exact am_of p ea xz


/-- A scalar exists at every reference name and acts on every point.
    No slide, perpendicular motion or chart enters the construction. -/
theorem early_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (ea : Contact.A Q e a) (x : X) : ∃ y, am_mul Q e o a x y := by
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
  · exact ⟨o,.inl ⟨fun t => ⟨fun u => (z t u).elim,fun u => (zero t u).elim⟩,am_refl⟩⟩
  obtain ⟨y,xy⟩ := p.1.1 x
  exact ⟨y,am_of p h xy⟩


theorem early_single (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (l : am_mul Q e o a x y) (r : am_mul Q e o a x z) : SameRow Q y z := by
  rcases (early_action sym loop run zero off).mp l with ⟨za,zy⟩|⟨_,_,p,ea,xy⟩ <;>
    rcases (early_action sym loop run zero off).mp r with ⟨zb,zz⟩|⟨_,_,q,eb,xz⟩
  · exact fun t => ⟨fun h => (zy t h).elim,fun h => (zz t h).elim⟩
  · exact ((sc_origin q eb).mpr za e loop).elim
  · exact ((sc_origin p ea).mpr zb e loop).elim
  obtain ⟨u,uy⟩ := q.1.2.1 y
  have xu := contact_fixed sym loop off run (sc_join p (rb_shift_back q)) ⟨a,ea,eb⟩ am_refl ⟨y,xy,uy⟩
  exact rw_pair_congr q uy xz (am_rev xu)


theorem early_product_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ax : am_mul Q e o a x z) (ex : Contact.A Q e x) : Contact.A Q e z := by
  rcases (early_action sym loop run zero off).mp ax with ⟨_,zz⟩|⟨_,_,p,_,xz⟩
  · exact .inr (fun ⟨t,_,zt⟩ => zz t zt)
  exact frame_direction.mpr ((p.1.2.2 xz e).mp (frame_direction.mp ex))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyAddDistribute
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Every recovered scalar preserves addition along the axis.
    No slide or frame is needed beyond the one witnessing the sum. -/
theorem axis_sum_distrib (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (s : AxisSum Q f o a x u) (ka : am_mul Q e o k a b)
    (kx : am_mul Q e o k x y) (ku : am_mul Q e o k u v) :
    AxisSum Q f o b y v := by
  rcases (early_action sym loop run zero off).mp ka with ⟨zk,_⟩|⟨_,_,p,ek,ab⟩
  · have row {r w} (h : am_mul Q e o k r w) : SameRow Q o w :=
      early_single sym loop run zero off
        ((early_action sym loop run zero off).mpr (.inl ⟨zk,zero⟩)) h
    exact axis_sum_move sym (axis_sum_left o f o) (row ka) (row kx) (row ku)
  obtain ⟨c,xc⟩ := p.1.1 x
  obtain ⟨d,ud⟩ := p.1.1 u
  have cy := early_single sym loop run zero off (am_of p ek xc) kx
  have dv := early_single sym loop run zero off (am_of p ek ud) ku
  exact axis_sum_move sym (axis_sum_pair sym zero p s ab xc ud) am_refl cy dv


/-- Given the displacement and the result, the input always exists.
    This also supplies subtraction of axial values. -/
theorem axis_sum_solve (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (run : Contact.Reproduce Q e) (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (u : X) : ∃ x, AxisSum Q f o a x u := by
  obtain ⟨_,_,m,oa,_⟩ := axis_sum_total sym loop zero run slide oe ea o
  obtain ⟨x,xu⟩ := m.toParallel.onto u
  exact ⟨x,_,m,oa,xu⟩


theorem axis_sum_subtract (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (eu : Aligned Q e u) :
    ∃ x, Aligned Q e x ∧ AxisSum Q f o a x u := by
  obtain ⟨x,ax⟩ := axis_sum_solve sym loop zero run slide oe ea u
  obtain ⟨_,_,_,du⟩ := axis_sum_reverse ax
  exact ⟨x,axis_sum_closed sym loop zero rot fe run cover du eu,ax⟩


theorem axis_sum_cancel_left (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ax : AxisSum Q f o a x u) (ay : AxisSum Q f o a y v) (uv : SameRow Q u v) :
    SameRow Q x y := by
  obtain ⟨_,m,oa,xu⟩ := ax
  obtain ⟨z,yz⟩ := m.toParallel.total y
  have vz := axis_sum_single sym loop zero rot fe run cover both ay ⟨_,m,oa,yz⟩
  exact pmx_row sym (pmx_of (parallel_reverse m.toParallel)) xu yz (am_trans uv vz)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyProduct
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Multiply by reading the reversed unit comparison and then one
    more cell. The first reading supplies the adjoint of x, which
    cancels the reversal inherent in the second reading. -/
theorem early_product (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ea : Contact.A Q e a) (ex : Contact.A Q e x) (z : X) :
    am_mul Q e o a x z ↔ ∃ u, RawRead Q e x e u ∧ RawRead Q e u a z := by
  obtain ⟨v,xv,vx,_⟩ := raw_involution sym loop run ex
  have step {u t : X} (ux : RawRead Q e u e x) (ax : am_mul Q e o a x t) :
      RawRead Q e u a t := by
    rcases (early_action sym loop run zero off).mp ax with ⟨za,zt⟩|⟨_,_,p,h,k⟩
    · exact ⟨.inr (fun ⟨i,_,g⟩ => zt i g),fun _ _ _ i j _ _ =>
        ⟨fun g => (za i (sym _ _ g)).elim,fun g => (zt j (sym _ _ g)).elim⟩,.inl zt⟩
    have et := frame_direction.mpr ((p.1.2.2 k e).mp (frame_direction.mp ex))
    exact raw_of_match sym loop run et (raw_second ux.2.1 (rb_shift_back (sc_swap sym p)) h k)
  refine ⟨fun ax => ⟨v,xv,step vx ax⟩,?_⟩
  rintro ⟨u,xu,uaz⟩
  have ux := raw_of_match sym loop run ex (raw_flip (raw_transpose sym xu.2.1))
  obtain ⟨t,ax⟩ := early_total sym loop run zero ea x
  have tz := raw_unique sym loop run (step ux ax) uaz
  rcases (early_action sym loop run zero off).mp ax with ⟨za,zt⟩|⟨_,_,p,h,k⟩
  · exact (early_action sym loop run zero off).mpr
      (.inl ⟨za,fun i g => zt i ((tz i).mpr g)⟩)
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact am_of q (sat _ _ _ h am_refl) (sat _ _ _ k tz)


/-- Composition implements multiplication on every input. -/
theorem early_compose (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y)
    (ay : am_mul Q e o a y z) : am_mul Q e o c x z := by
  rcases (early_action sym loop run zero off).mp ab with ⟨za,zc⟩|⟨_,_,p,ha,bc⟩
  · rcases (early_action sym loop run zero off).mp ay with ⟨_,zz⟩|⟨_,_,r,ea,_⟩
    · exact (early_action sym loop run zero off).mpr (.inl ⟨zc,zz⟩)
    exact ((sc_origin r ea).mpr za e loop).elim
  obtain ⟨v,yv⟩ := p.1.1 y
  have vz := early_single sym loop run zero off (am_of p ha yv) ay
  rcases (early_action sym loop run zero off).mp bx with ⟨zb,zy⟩|⟨_,_,q,h,k⟩
  · have zv := (sc_origin p yv).mp zy
    exact (early_action sym loop run zero off).mpr
      (.inl ⟨(sc_origin p bc).mp zb,fun i g => zv i ((vz i).mpr g)⟩)
  obtain ⟨_,r,sat⟩ := ge_saturate p
  exact am_of (sc_join q r) ⟨b,h,sat _ _ _ bc am_refl⟩ ⟨y,k,sat _ _ _ yv vz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyTimes
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem early_mul_move (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ax : am_mul Q e o a x z) (ab : SameRow Q a b) (xy : SameRow Q x y)
    (zu : SameRow Q z u) : am_mul Q e o b y u := by
  rcases (early_action sym loop run zero off).mp ax with ⟨za,zz⟩|⟨_,_,p,h,k⟩
  · exact (early_action sym loop run zero off).mpr
      (.inl ⟨fun t g => za t ((ab t).mpr g),fun t g => zz t ((zu t).mpr g)⟩)
  obtain ⟨v,yv⟩ := p.1.1 y
  have vz := rw_pair_congr p yv k (am_rev xy)
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact am_of q (sat _ _ _ h ab) (sat _ _ _ yv (am_trans vz zu))


/-- Reversal reverses products even before commutation is known. -/
theorem early_star_product (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ax : am_mul Q e o a x z) (ab : am_star Q e o a b)
    (xy : am_star Q e o x y) (zu : am_star Q e o z u) : am_mul Q e o y b u := by
  obtain ⟨ea,ra⟩ := (early_star_iff sym loop run zero off).mp ab
  obtain ⟨ex,rx⟩ := (early_star_iff sym loop run zero off).mp xy
  have rz := ((early_star_iff sym loop run zero off).mp zu).2
  obtain ⟨v,xv,va⟩ := (early_product sym loop run zero off ea ex z).mp ax
  have vy := raw_unique sym loop run xv rx
  have ba := raw_of_match sym loop run ea (raw_flip (raw_transpose sym ra.2.1))
  refine (early_product sym loop run zero off rx.1 ra.1 u).mpr ⟨a,ba,?_⟩
  have m : Contact.Match Q a y a v :=
    fun _ _ p _ _ ai aj => (rw_column sym vy).symm.trans (sc_row (repeat_paired.mp p) ai aj v)
  exact raw_of_match sym loop run rz.1 (raw_chain m (raw_chain (raw_transpose sym va.2.1) rz.2.1))


/-- Commutation follows from the perpendicular symmetry together with
    the reversible change. This does not use a placement or a phase. -/
theorem early_order (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e) (slide : Slide Q f N) (oe : N o e) :
    hs_pair_order Q := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  intro H G A B x a b c d p q xa ab xc cd
  exact hs_pencil_commute sym rot fe zero slide oe
    (fun h => hs_closure_axes zero sym (repeat_closure sym loop run) h) off p q xa ab xc cd


theorem early_mul_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (comm : hs_pair_order Q) (ex : Contact.A Q e x) (ax : am_mul Q e o a x z) :
    am_mul Q e o x a z := by
  obtain ⟨u,xa⟩ := early_total sym loop run zero ex a
  have uz : SameRow Q u z := by
    have blank {i j} (zi : Origin Q i) (zj : Origin Q j) : SameRow Q i j :=
      fun t => ⟨fun h => (zi t h).elim,fun h => (zj t h).elim⟩
    rcases (early_action sym loop run zero off).mp ax with ⟨za,zz⟩|⟨_,_,p,h,k⟩ <;>
      rcases (early_action sym loop run zero off).mp xa with ⟨zx,zu⟩|⟨_,_,q,r,s⟩
    · exact blank zu zz
    · exact blank ((sc_origin q s).mp za) zz
    · exact blank zu ((sc_origin p k).mp zx)
    exact comm p q h s r k
  exact early_mul_move sym loop run zero off xa am_refl am_refl uz

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyAddRoots
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem axis_sum_right (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (run : Contact.Reproduce Q e) (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) : AxisSum Q f o a o a := by
  obtain ⟨_,_,m,ma,_⟩ := axis_sum_total sym loop zero run slide oe ea o
  exact ⟨_,m,ma,ma⟩


/-- If two axial values have equal squares, their difference kills
    their sum. Every live difference acts by a reversible motion. -/
theorem axis_two_roots (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (eb : Aligned Q e b) (aa : am_mul Q e o a a z)
    (bb : am_mul Q e o b b z) : SameRow Q a b ∨ AxisSum Q f o a b o := by
  obtain ⟨d,ed,bd⟩ := axis_sum_subtract sym loop zero rot fe run cover slide oe eb ea
  rcases contact_reach sym loop run ed with blank|⟨_,_,p,h⟩
  · have row : SameRow Q d o := fun t => ⟨fun k => (blank t k).elim,fun k => (zero t k).elim⟩
    exact .inl (axis_sum_single sym loop zero rot fe run cover both
      (axis_sum_move sym bd am_refl row am_refl) (axis_sum_right sym loop zero run slide oe eb))
  right
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  have ae := frame_direction.mpr ea
  have be := frame_direction.mpr eb
  obtain ⟨u,ab⟩ := early_total sym loop run zero ae b
  obtain ⟨v,da⟩ := p.1.1 a
  obtain ⟨w,db⟩ := p.1.1 b
  obtain ⟨t,sum⟩ := axis_sum_total sym loop zero run slide oe eb a
  obtain ⟨r,dt⟩ := p.1.1 t
  have uv := axis_sum_distrib sym loop run zero off bd ab
    (early_mul_comm sym loop run zero off comm ae (am_of p h da)) aa
  have zw := axis_sum_distrib sym loop run zero off bd bb
    (early_mul_comm sym loop run zero off comm be (am_of p h db))
    (early_mul_comm sym loop run zero off comm be ab)
  have wv := axis_sum_pair sym zero p sum db da dt
  have ez := axis_sum_axis zero cover zw
  obtain ⟨q,zr⟩ := axis_sum_total sym loop zero run slide oe ez r
  have qz := axis_sum_assoc sym loop zero rot fe run cover both zw wv zr uv
  have ro := axis_sum_cancel_left sym loop zero rot fe run cover both zr
    (axis_sum_right sym loop zero run slide oe ez) qz
  have zt := (sc_origin p dt).mpr (fun i k => zero i ((ro i).mp k))
  have row : SameRow Q t o := fun i => ⟨fun k => (zt i k).elim,fun k => (zero i k).elim⟩
  exact axis_sum_move sym (axis_sum_comm sym loop zero rot fe run cover both slide oe sum ea)
    am_refl am_refl row

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyConjMove
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The perpendicular motion changes a paired scale to the inverse
    of its partner. This identity holds on every row. -/
theorem early_conj_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (h : sc_pair Q H G) (xa : H x a) (xt : R x t) (au : R a u) (bt : G b t) :
    SameRow Q u b := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun v ev => hs_perp_line rot fe (rw_align ev))
  have axes : ∀ {v}, Aligned Q e v → SameRow Q o v ∨ ∃ L J, pmv_pair Q L J ∧ L e v :=
    fun hv => hs_closure_axes zero sym (repeat_closure sym loop run) hv
  intro i
  obtain ⟨j,ij⟩ := h.1.1 i
  have eq := (h.2.2 ij bt).trans (hs_pencil_balance sym rot fe zero slide oe axes off h ij xa xt au)
  exact ⟨fun q => sym _ _ (eq.mpr (sym _ _ q)),fun q => sym _ _ (eq.mp (sym _ _ q))⟩


/-- A live contact of p with the unit separates all points on the
    reference direction by their readings along p. -/
theorem early_conj_line (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ep : Q e p)
    (ex : Aligned Q e x) (ey : Aligned Q e y) (read : Same Q p x y) : SameRow Q x y := by
  rcases contact_reach sym loop run ex with zx|⟨_,_,h,k⟩
  · rcases contact_reach sym loop run ey with zy|⟨_,_,h,k⟩
    · exact fun t => ⟨fun q => (zx t q).elim,fun q => (zy t q).elim⟩
    obtain ⟨t,pt⟩ := h.2.1.1 p
    have hit := (h.2.2 k pt).mp ep
    have same := (rw_same sym).mpr read t (rw_line.mpr ((h.2.1.2.2 pt p).mp am_unit))
    exact (zx t (same.mpr hit)).elim
  obtain ⟨t,pt⟩ := h.2.1.1 p
  have hit := (h.2.2 k pt).mp ep
  have same := (rw_same sym).mpr read t (rw_line.mpr ((h.2.1.2.2 pt p).mp am_unit))
  have xy := total_aligned_flip ((h.1.2.2 k y).mp (total_aligned_flip ey))
  exact ge_touch xy hit (same.mp hit)


/-- Pull back a common axial reading through a slide. The two
    preimages are silent along e. Turning them back puts both on
    the reference direction, where p separates them. -/
theorem early_two_reads (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : Slide Q f M) (oa : M o a) (ax : Same Q e a x) (ay : Same Q e a y)
    (pd : R p d) (ep : Q e p) (dxy : Same Q d x y) : SameRow Q x y := by
  have ne : ¬ Origin Q e := fun h => h e loop
  have nd : ¬ Origin Q d := fun h => (rot.1.origin pd).mpr h e (sym _ _ ep)
  obtain ⟨i,ix⟩ := m.toParallel.onto x
  obtain ⟨j,jy⟩ := m.toParallel.onto y
  obtain ⟨u,ui⟩ := rot.1.right i
  obtain ⟨v,vj⟩ := rot.1.right j
  have axis {b c z : X} (bc : R b c) (cz : M c z) (az : Same Q e a z) : Aligned Q e b := by
    have oc := (m.toParallel.compare ne oa cz).mpr az
    have quiet := rr_quiet rot.1.flip fe bc (fun t et ct => zero t ((oc t et).mpr ct))
    exact (cover b).resolve_left (fun ⟨t,ft,bt⟩ => quiet t ft bt)
  have uv := hs_turn_same rot.1.flip pd ui vj ((m.toParallel.compare nd ix jy).mpr dxy)
  have row := early_conj_line sym loop run ep (axis ui ix ax) (axis vj jy ay) uv
  apply pmx_row sym (pmx_of m.toParallel) ix jy
  intro t
  obtain ⟨l,lt⟩ := rot.1.right t
  exact (rot.1.edge ui lt).symm.trans ((row l).trans (rot.1.edge vj lt))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyConjPoint
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Locate an axial value and its adjoint as the two readings of
    one point. All such points are silent on the perpendicular of
    the translated transverse mark. -/
theorem early_conj_point (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (fp : N f p) (pd : R p d) (ea : Aligned Q e a) :
    ∃ b x y, RawRead Q e a e b ∧ R x y ∧ Same Q e a x ∧ Same Q e b y ∧ Same Q d x o := by
  rcases contact_reach sym loop run ea with za|⟨H,G,h,k⟩
  · obtain ⟨y,oy⟩ := rot.1.left o
    have zy := (rot.1.origin oy).mp zero
    refine ⟨o,o,y,⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inl zero⟩,oy,?_,?_,fun _ _ => Iff.rfl⟩
    · intro U V pair i j ai _
      have zi := (sc_origin (repeat_paired.mp pair) ai).mp za
      exact ⟨fun q => (zi e q).elim,fun q => (zero j (sym _ _ q)).elim⟩
    · exact fun t _ => ⟨fun q => (za t q).elim,fun q => (zero t q).elim⟩
    exact fun t _ => ⟨fun q => (zero t q).elim,fun q => (zy t q).elim⟩
  obtain ⟨b,be⟩ := h.2.1.2.1 e
  obtain ⟨c,fc⟩ := h.1.1 f
  obtain ⟨i,ci⟩ := rot.1.left c
  obtain ⟨x,px⟩ := h.1.1 p
  obtain ⟨y,xy⟩ := rot.1.left x
  have ne : ¬ Origin Q e := fun z => z e loop
  have of' : Same Q e o f := fun t et =>
    ⟨fun q => (zero t q).elim,fun q => (hs_perp_line rot fe (rw_align et) q).elim⟩
  have ep := (slide.toParallel.compare ne oe fp).mp of'
  have ax := hs_pair_same sym (rb_shift_back h) k px ep
  have cx := hs_pair_same sym (rb_shift_back h) fc px (slide.along fp)
  have iy := hs_turn_same rot.1 fe ci xy cx
  have ib := early_conj_motion sym loop zero rot fe slide oe run h fc fe ci be
  have silent := oc_quiet sym h px (fun t dt => hs_perp_line rot pd (rw_align dt))
  exact ⟨b,x,y,early_adjoint sym loop run h k be,xy,ax,
    fun t et => (ib t).symm.trans (iy t et),
    fun t dt => ⟨fun q => (silent t dt q).elim,fun q => (zero t q).elim⟩⟩


/-- Return through the perpendicular motion after changing the
    transverse coordinate. The other reading is preserved. -/
theorem early_conj_along (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : Slide Q f M) (xu : R x u) (yv : R y v) (uv : M u v) :
    Same Q e x y := by
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nz : ¬ Origin Q n := fun z => (rot.1.origin fe).mp ((rot.1.origin nf).mp z) e loop
  obtain ⟨_,_,q,h⟩ := (contact_reach sym loop run en).resolve_left nz
  exact rsl_read sym (rb_shift_back q) h (hs_turn_same rot.1.flip nf xu yv (m.along uv))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyConjShift
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Move one component, turn, move the other component and turn
    back. Each of the two readings follows its own slide. -/
theorem early_conj_shift (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : Slide Q f M) (n : Slide Q f N)
    (xy : R x y) (ax : Same Q e a x) (by' : Same Q e b y) (ac : M a c) (bk : N b k) :
    ∃ z w, R z w ∧ Same Q e c z ∧ Same Q e k w ∧ ∃ i j, M x i ∧ R i j ∧ N j w := by
  obtain ⟨i,xi⟩ := m.toParallel.total x
  obtain ⟨j,ij⟩ := rot.1.left i
  obtain ⟨w,jw⟩ := n.toParallel.total j
  obtain ⟨z,zw⟩ := rot.1.right w
  have ne : ¬ Origin Q e := fun q => q e loop
  have ci := (m.toParallel.compare ne ac xi).mp ax
  have iz := early_conj_along sym loop rot fe run cover n ij zw jw
  have yj := hs_turn_same rot.1 fe xy ij (m.along xi)
  have bj : Same Q e b j := fun t et => (by' t et).trans (yj t et)
  exact ⟨z,w,zw,fun t et => (ci t et).trans (iz t et),
    (n.toParallel.compare ne bk jw).mp bj,i,j,xi,ij,jw⟩


/-- The combined change preserves agreement in every live
    direction, including the one perpendicular to the corner. -/
theorem early_conj_parallel (rot : hs_perp_motion Q R)
    (m : Slide Q f M) (n : Slide Q f N) (nd : ¬ Origin Q d)
    (zw : R z w) (uv : R u v)
    (xz : ∃ i j, M x i ∧ R i j ∧ N j w)
    (yu : ∃ i j, M y i ∧ R i j ∧ N j v)
    (xy : Same Q d x y) : Same Q d z u := by
  obtain ⟨i,j,xi,ij,jw⟩ := xz
  obtain ⟨k,l,yk,kl,lv⟩ := yu
  obtain ⟨s,ds⟩ := rot.1.left d
  have ns : ¬ Origin Q s := fun h => nd ((rot.1.origin ds).mpr h)
  have jl := hs_turn_same rot.1 ds ij kl ((m.toParallel.compare nd xi yk).mp xy)
  exact hs_turn_same rot.1.flip ds zw uv ((n.toParallel.compare ns jw lv).mp jl)


/-- When the two displacements are conjugate, the combined change
    takes the blank to a point on the common silent line. -/
theorem early_conj_origin (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (fp : N f p) (pd : R p d) (ea : Aligned Q e a) (ab : RawRead Q e a e b)
    (m : Slide Q f M) (g : Slide Q f G) (oa : M o a) (ob : G o b) :
    ∃ z w, R z w ∧ Same Q d z o ∧ ∃ i j, M o i ∧ R i j ∧ G j w := by
  obtain ⟨r,or'⟩ := rot.1.left o
  have zr := (rot.1.origin or').mp zero
  have er : Same Q e o r := fun t _ =>
    ⟨fun h => (zero t h).elim,fun h => (zr t h).elim⟩
  obtain ⟨z,w,zw,az,bw,move⟩ :=
    early_conj_shift sym loop rot fe run cover m g or' (fun _ _ => Iff.rfl) er oa ob
  obtain ⟨c,x,y,ac,xy,ax,cy,quiet⟩ := early_conj_point sym loop zero rot fe slide oe run fp pd ea
  have cb := raw_unique sym loop run ac ab
  have wy : Same Q e w y := fun t et => (bw t et).symm.trans ((cb t).symm.trans (cy t et))
  have zx := both z x ((frame_directional sym).mpr (fun t et => (az t et).symm.trans (ax t et)))
    ((frame_directional sym).mpr (hs_turn_same rot.1.flip fe zw xy wy))
  exact ⟨z,w,zw,fun t dt => (zx t).trans (quiet t dt),move⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
