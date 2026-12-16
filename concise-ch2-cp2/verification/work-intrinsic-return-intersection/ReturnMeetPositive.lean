import ReturnMeetBase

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


/-- A disjoint pair of quiet neighbourhoods is incompatible with even one
contact at the reference by a point quiet at the other direction. -/
theorem mt_pos_common (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (quiet : sx_quiet Q e f)
    (off : ¬ Aligned Q e k) (ze : Q z e) (kz : sx_quiet Q k z)
    (dis : ∀ y, sx_quiet Q e y → sx_quiet Q k y → False) : False := by
  have ne := ex_live_e sym step
  refine mt_intersect sym step quiet (ex_live ne axes turn k) ?_ ?_ ze kz dis
  · intro t kt et
    exact off (ex_transitive sym axes turn ⟨t,et,fun _ => Iff.rfl⟩
      (total_aligned_flip ⟨t,kt,fun _ => Iff.rfl⟩))
  intro t kt w kw
  exact ex_transitive sym axes turn (total_aligned_flip ⟨t,kt,fun _ => Iff.rfl⟩)
    ⟨w,kw,fun _ => Iff.rfl⟩

/-- Under full radial coverage a positive axial reading forces each quiet
neighbour into a triangle of quiet directions, in the negative form
needed for propagation. Thus any returning layer contains, up to double
negation, all one-step and two-step quiet endpoints. -/
theorem mt_pos_layer (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (pos : ∃ t, Radial Q e t ∧ Q e t)
    (r : sx_layer Q e S) (se : S e) :
    (∀ y, sx_quiet Q e y → ¬¬ S y) ∧
    (∀ y z, sx_quiet Q e y → sx_quiet Q y z → ¬¬ S z) := by
  obtain ⟨t,rt,et⟩ := pos
  have live := ex_live (ex_live_e sym step) axes turn
  have atRef : Aligned Q e t := ⟨t,rt,fun _ => Iff.rfl⟩
  have both := r (fun U =>
      (∀ y, sx_quiet Q e y → ¬¬ U y) ∧
      (U e → ∀ y z, sx_quiet Q e y → sx_quiet Q y z → ¬¬ U z))
    ⟨fun _ h no => no h,fun h => (h _ rt et).elim⟩ (by
      intro U ih
      constructor
      · intro y ey no
        have off : ¬ Aligned Q e y := fun a =>
          ex_along sym axes turn (total_aligned_flip a) ey t rt et
        have yt := ex_along sym axes turn atRef (ex_reverse sym axes turn ey)
        apply mt_pos_common sym step turn axes ey off (sym _ _ et) yt
        intro z ez yz
        exact ih.1 _ ez fun uz => no ⟨z,live z,uz,ex_reverse sym axes turn yz⟩
      intro _ y z ey yz no
      exact ih.1 _ ey fun uy => no ⟨y,live y,uy,yz⟩)
  exact ⟨both.1,both.2 se⟩

/-- The isolating column has to lie along the reference direction, in
negative form. A quiet detour would otherwise make that column quiet
with itself and transfer the same failure of contact back to e. -/
theorem mt_pos_column (sym : ∀ x y, Q x y → Q y x)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (pos : ∃ t, Radial Q e t ∧ Q e t) (quiet : sx_quiet Q e f)
    (pin : ∀ z, S z → Q z k → z=e)
    (one : ∀ y, sx_quiet Q e y → ¬¬ S y)
    (two : ∀ y z, sx_quiet Q e y → sx_quiet Q y z → ¬¬ S z) : ¬¬ Aligned Q e k := by
  intro off
  obtain ⟨t,rt,et⟩ := pos
  have fk : sx_quiet Q f k := by
    intro z rz kz
    have ez := ex_along sym axes turn (show Aligned Q f z from ⟨z,rz,fun _ => Iff.rfl⟩) quiet
    apply one z ez
    intro sz
    exact (show sx_quiet Q e e from pin z sz (sym _ _ kz) ▸ ez) t rt et
  have kk : sx_quiet Q k k := by
    intro z rz kz
    have al : Aligned Q k z := ⟨z,rz,fun _ => Iff.rfl⟩
    apply two f z quiet (ex_along sym axes turn al fk)
    intro sz
    exact off (pin z sz (sym _ _ kz) ▸ total_aligned_flip al)
  obtain ⟨a,_,d,ka,ea⟩ := turn k
  have aa := rr_quiet d ka ka kk
  have ae := ex_along sym axes turn (total_aligned_flip ea) aa
  exact ex_along sym axes turn (total_aligned_flip ea) (ex_reverse sym axes turn ae) t rt et

/-- Any point incident to e but off its axis would have to be quiet
with no direction. Every point has a quiet direction by transport. -/
theorem mt_pos_touch (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (quiet : sx_quiet Q e f)
    (pin : ∀ z, S z → Q z k → z=e)
    (two : ∀ y z, sx_quiet Q e y → sx_quiet Q y z → ¬¬ S z)
    (ek : Aligned Q e k) (be : Q b e) (off : ¬ Aligned Q e b) : False := by
  have dis (y : X) (ey : sx_quiet Q e y) (by' : sx_quiet Q b y) : False := by
    obtain ⟨_,_,p,v⟩ := ex_orbit sym axes turn ek
    obtain ⟨z,bz⟩ := p.2.1.1 b
    have zk := sym _ _ ((p.2.2 v bz).mp (sym _ _ be))
    have al := p.2.1.aligned bz
    apply two y z ey (ex_along sym axes turn al (ex_reverse sym axes turn by'))
    intro sz
    exact off (pin z sz zk ▸ total_aligned_flip al)
  obtain ⟨a,_,d,ba,ea⟩ := turn b
  obtain ⟨z,zf⟩ := d.right f
  have fa := ex_along sym axes turn ea (ex_reverse sym axes turn quiet)
  have bz := rr_quiet d.flip ba zf (ex_reverse sym axes turn fa)
  apply dis z _ bz
  intro t rt zt
  have te := total_aligned_flip (show Aligned Q e t from ⟨t,rt,fun _ => Iff.rfl⟩)
  obtain ⟨_,_,p,v⟩ := ex_orbit sym axes turn te
  obtain ⟨w,zw⟩ := p.2.1.1 z
  have we := sym _ _ ((p.2.2 v zw).mp (sym _ _ zt))
  exact mt_pos_common sym step turn axes quiet off we
    (ex_along sym axes turn (p.2.1.aligned zw) bz) dis

theorem mt_positive (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (pos : ∃ t, Radial Q e t ∧ Q e t) : False := by
  obtain ⟨turn,f,_,quiet,_,_,trials⟩ := turns
  obtain ⟨S,k,r,se,_,pin⟩ := co_ref trials (mt_ne step free)
  obtain ⟨one,two⟩ := mt_pos_layer sym step turn axes pos r se
  apply mt_pos_column sym turn axes pos quiet pin one two
  intro ek
  obtain ⟨t,rt,et⟩ := pos
  have apart : ¬ Aligned Q e f :=
    fun ef => ex_along sym axes turn (total_aligned_flip ef) quiet t rt et
  apply apart
  refine ⟨f,.inr ?_,fun _ => Iff.rfl⟩
  rintro ⟨b,eb,fb⟩
  apply mt_pos_touch sym step turn axes quiet pin two ek (sym _ _ eb)
  intro al
  exact ex_along sym axes turn al (ex_reverse sym axes turn quiet) f (.inl rfl) (sym _ _ fb)

#print axioms mt_pos_common
#print axioms mt_pos_layer
#print axioms mt_pos_column
#print axioms mt_pos_touch
#print axioms mt_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
