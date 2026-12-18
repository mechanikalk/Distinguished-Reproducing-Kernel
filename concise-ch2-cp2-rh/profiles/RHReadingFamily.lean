import RHRepeatReading
import RHViews

set_option autoImplicit false
set_option genInjectivity false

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

#print axioms views_reverse
#print axioms views_transpose
#print axioms views_find
#print axioms views_row
#print axioms views_equal
#print axioms views_by_columns
#print axioms views_axis
#print axioms views_replace
#print axioms views_move
#print axioms views_motion
#print axioms views_flip_axis
#print axioms views_paired
#print axioms views_build
#print axioms views_table
#print axioms views_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
