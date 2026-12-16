import ReturnMeetStillDir

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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


/-- A moving ternary reading reaches the non-loop column in at most
two steps, regardless of the chosen orientation. -/
theorem mt_mate_reach (d : mt_st_dir Q a b) (r : mt_st_rot Q T)
    (move : ∀ x y, T x y → ¬ Same Q a x y) (xu : T x u) (uv : T u v) :
    Q x b ∨ Q u b ∨ Q v b := by
  rcases r.2 a b d with stop|pos|neg
  · exact (move x u xu (stop x u xu)).elim
  · rcases d.2.2.2.2.2.2 x with xa|xb|q
    · exact .inr (.inl ((pos _ _ xu).1.mp xa))
    · exact .inl xb
    exact .inr (.inr ((pos _ _ uv).1.mp ((pos _ _ xu).2.2.mp q)))
  rcases d.2.2.2.2.2.2 x with xa|xb|q
  · exact .inr (.inr ((neg _ _ uv).2.2.mp ((neg _ _ xu).1.mp xa)))
  · exact .inl xb
  exact .inr (.inl ((neg _ _ xu).2.2.mp q))

/-- Once both entries hit the non-loop column, the full comparison
there agrees. Parallelism carries this agreement back to the start. -/
theorem mt_mate_same (sym : ∀ x y, Q x y → Q y x)
    (rotate : ∀ a b, mt_st_dir Q a b → ∃ T, mt_st_rot Q T ∧ ∀ x y, T x y → ¬ Same Q a x y)
    (d : mt_st_dir Q a b) (s : Same Q a x y) : Same Q b x y := by
  obtain ⟨T,r,move⟩ := rotate a b d
  obtain ⟨t,bt⟩ := d.2.2.2.1
  have na : ¬ Origin Q a := fun h => h a d.1
  have nb : ¬ Origin Q b := fun h => h t bt
  have rb : Radial Q a b := .inr d.2.2.2.2.1
  obtain ⟨u,xu⟩ := r.1.total x
  obtain ⟨v,uv⟩ := r.1.total u
  obtain ⟨i,yi⟩ := r.1.total y
  obtain ⟨j,ij⟩ := r.1.total i
  have su := (r.1.compare na xu yi).mp s
  have sv := (r.1.compare na uv ij).mp su
  rcases mt_mate_reach d r move xu uv with xb|ub|vb
  · exact rb_shift_meet sym xb ((s b rb).mp xb)
  · exact (r.1.compare nb xu yi).mpr (rb_shift_meet sym ub ((su b rb).mp ub))
  exact (r.1.compare nb xu yi).mpr
    ((r.1.compare nb uv ij).mpr (rb_shift_meet sym vb ((sv b rb).mp vb)))

theorem mt_mate_loop (sym : ∀ x y, Q x y → Q y x)
    (same : SameRow Q x w) (xx : Q x x) : Q w w :=
  (same w).mp (sym _ _ ((same x).mp xx))

/-- Two loops paired to the same non-loop row cannot be distinguished
by any column. First rule out a quiet reading between the loops. -/
theorem mt_mate_transfer (sym : ∀ x y, Q x y → Q y x)
    (rotate : ∀ a b, mt_st_dir Q a b → ∃ T, mt_st_rot Q T ∧ ∀ x y, T x y → ¬ Same Q a x y)
    (d : mt_st_dir Q a b) (p : mt_st_dir Q c w)
    (row : SameRow Q b w) (t : X) (at' : Q a t) : Q c t := by
  have off : Radial Q b c := .inr (by
    rintro ⟨j,bj,cj⟩
    exact p.2.2.2.2.1 ⟨j,cj,(row j).mp bj⟩)
  have pass (u : X) (au : Q a u) : Q u c ↔ Q a c :=
    mt_mate_same sym rotate d (rb_shift_meet sym (sym _ _ au) d.1) c off
  have ac : Q a c := by
    rcases d.2.2.2.2.2.2 c with ca|cb|q
    · exact sym _ _ ca
    · exact (p.2.1 ((row c).mp (sym _ _ cb))).elim
    have ra : Radial Q a c := .inr (by
      rintro ⟨j,aj,cj⟩
      exact q a (.inl rfl) (sym _ _ ((pass j aj).mp (sym _ _ cj))))
    rcases d.2.2.2.2.2.1 _ ra with ca|cb
    · exact sym _ _ ((ca a).mpr d.1)
    exact (d.2.2.1 (mt_mate_loop sym cb p.1)).elim
  exact sym _ _ ((pass t at').mpr ac)

/-- Loop rows determine their non-loop partners by the axis dichotomy.
The reverse direction uses the comparison transport above. -/
theorem mt_mate_unique (sym : ∀ x y, Q x y → Q y x)
    (rotate : ∀ a b, mt_st_dir Q a b → ∃ T, mt_st_rot Q T ∧ ∀ x y, T x y → ¬ Same Q a x y)
    (row : SameRow Q x w)
    (p : mt_st_dir Q x y ∨ mt_st_dir Q y x)
    (q : mt_st_dir Q w z ∨ mt_st_dir Q z w) : SameRow Q y z := by
  rcases p with p|p <;> rcases q with q|q
  · have rz : Radial Q x z := .inr (by
      rintro ⟨t,xt,zt⟩
      exact q.2.2.2.2.1 ⟨t,(row t).mp xt,zt⟩)
    have zy := (p.2.2.2.2.2.1 _ rz).resolve_left fun zx =>
      q.2.2.1 (mt_mate_loop sym (fun t => (zx t).symm) p.1)
    exact fun t => (zy t).symm
  · exact (q.2.2.1 (mt_mate_loop sym row p.1)).elim
  · exact (p.2.2.1 (mt_mate_loop sym (fun t => (row t).symm) q.1)).elim
  exact fun t => ⟨mt_mate_transfer sym rotate p q row t,
    mt_mate_transfer sym rotate q p (fun v => (row v).symm) t⟩

/-- The mate relation is symmetric, fixed-point-free and single valued
up to incidence rows, including when the input changes its name. -/
theorem mt_mates (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b))
    (rotate : ∀ a b, mt_st_dir Q a b → ∃ T, mt_st_rot Q T ∧ ∀ x y, T x y → ¬ Same Q a x y) :
    ∃ pair : X → X → Prop, (∀ x, ∃ y, pair x y) ∧
      (∀ x y, pair x y → pair y x) ∧
      (∀ x y z, pair x y → pair x z → SameRow Q y z) ∧
      (∀ x w y z, SameRow Q x w → pair x y → pair w z → SameRow Q y z) ∧
      (∀ x y, pair x y → ¬ SameRow Q x y) := by
  refine ⟨fun x y => mt_st_dir Q x y ∨ mt_st_dir Q y x,?_,
    fun _ _ p => p.elim Or.inr Or.inl,
    fun _ _ _ => mt_mate_unique sym rotate (fun _ => Iff.rfl),
    fun _ _ _ _ => mt_mate_unique sym rotate,?_⟩
  · intro x
    obtain ⟨a,b,d,h⟩ := cover x
    rcases h with rfl|rfl
    · exact ⟨b,.inl d⟩
    exact ⟨a,.inr d⟩
  rintro x y (p|p) row
  · exact p.2.1 ((row x).mp p.1)
  exact p.2.1 ((row y).mpr p.1)

#print axioms mt_mate_reach
#print axioms mt_mate_same
#print axioms mt_mate_loop
#print axioms mt_mate_transfer
#print axioms mt_mate_unique
#print axioms mt_mates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
