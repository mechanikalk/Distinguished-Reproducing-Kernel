import ReturnLocalWeak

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

/-- The isolating column has to lie along the reference direction, in
negative form. A quiet detour would otherwise make that column quiet
with itself and transfer the same failure of contact back to e. -/
theorem lc_column (sym : ∀ x y, Q x y → Q y x)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (pos : ∃ t, Radial Q e t ∧ Q e t) (quiet : sx_quiet Q e f)
    (pin : ∀ z, S z → Q z k → z=e)
    (one : ∀ y, sx_quiet Q e y → ¬¬ S y)
    (two : ∀ y z, sx_quiet Q e y → sx_quiet Q y z → ¬¬ S z) : ¬¬ Aligned Q e k := by
  intro off
  obtain ⟨t,rt,et⟩ := pos
  have fk : sx_quiet Q f k := by
    intro z rz kz
    have ez := lc_along sym axes turn (show Aligned Q f z from ⟨z,rz,fun _ => Iff.rfl⟩) quiet
    apply one z ez
    intro sz
    exact (show sx_quiet Q e e from pin z sz (sym _ _ kz) ▸ ez) t rt et
  have kk : sx_quiet Q k k := by
    intro z rz kz
    have al : Aligned Q k z := ⟨z,rz,fun _ => Iff.rfl⟩
    apply two f z quiet (lc_along sym axes turn al fk)
    intro sz
    exact off (pin z sz (sym _ _ kz) ▸ total_aligned_flip al)
  apply turn k
  rintro ⟨a,_,d,ka,ea⟩
  have aa := rr_quiet d ka ka kk
  have ae := lc_along sym axes turn (total_aligned_flip ea) aa
  exact lc_along sym axes turn (total_aligned_flip ea) (lc_reverse sym axes turn ae) t rt et

/-- Any point incident to e but off its axis would have to be quiet
with no direction. Every point has a quiet direction by transport. -/
theorem lc_incident (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (quiet : sx_quiet Q e f)
    (pin : ∀ z, S z → Q z k → z=e)
    (two : ∀ y z, sx_quiet Q e y → sx_quiet Q y z → ¬¬ S z)
    (ek : Aligned Q e k) (be : Q b e) (off : ¬ Aligned Q e b) : False := by
  have dis (y : X) (ey : sx_quiet Q e y) (by' : sx_quiet Q b y) : False := by
    obtain ⟨_,_,p,v⟩ := ex_cover_axis axes ek
    obtain ⟨z,bz⟩ := p.2.1.1 b
    have zk := sym _ _ ((p.2.2 v bz).mp (sym _ _ be))
    have al := p.2.1.aligned bz
    apply two y z ey (lc_along sym axes turn al (lc_reverse sym axes turn by'))
    intro sz
    exact off (pin z sz zk ▸ total_aligned_flip al)
  apply turn b
  rintro ⟨a,_,d,ba,ea⟩
  obtain ⟨z,zf⟩ := d.right f
  have fa := lc_along sym axes turn ea (lc_reverse sym axes turn quiet)
  have bz := rr_quiet d.flip ba zf (lc_reverse sym axes turn fa)
  apply dis z _ bz
  intro t rt zt
  obtain ⟨H,_,m,u⟩ := axes _ rt
  have p := rb_shift_back m
  have v : Reverse H t e := u
  obtain ⟨w,zw⟩ := p.2.1.1 z
  have we := sym _ _ ((p.2.2 v zw).mp (sym _ _ zt))
  exact lc_common sym step turn axes quiet off we
    (lc_along sym axes turn (p.2.1.aligned zw) bz) dis


/-- The two-step pin already contradicts full axial coverage. The
contradiction uses turns only under double negation. -/
theorem lc_positive (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (quiet : sx_quiet Q e f)
    (pos : ∃ t, Radial Q e t ∧ Q e t)
    (pin : ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=e) : False := by
  obtain ⟨t,rt,et⟩ := pos
  have live (x : X) : ¬ Origin Q x := by
    intro z
    apply turn x
    rintro ⟨_,_,d,xa,ea⟩
    obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
    exact ex_live_e sym step ((sc_origin m u).mpr ((d.origin xa).mp z))
  have two (y z) (ey : sx_quiet Q e y) (yz : sx_quiet Q y z) :
      ¬¬ sx_next Q (sx_quiet Q e) z := fun no => no ⟨y,live y,ey,yz⟩
  have one (y) (ey : sx_quiet Q e y) : ¬¬ sx_next Q (sx_quiet Q e) y := by
    intro no
    have off : ¬ Aligned Q e y := fun a =>
      lc_along sym axes turn (total_aligned_flip a) ey t rt et
    have yt := lc_along sym axes turn
      (show Aligned Q e t from ⟨t,rt,fun _ => Iff.rfl⟩) (lc_reverse sym axes turn ey)
    apply lc_common sym step turn axes ey off (sym _ _ et) yt
    intro z ez yz
    exact two z y ez (lc_reverse sym axes turn yz) no
  apply lc_column sym turn axes ⟨_,rt,et⟩ quiet pin one two
  intro ek
  have apart : ¬ Aligned Q e f :=
    fun ef => lc_along sym axes turn (total_aligned_flip ef) quiet t rt et
  apply apart
  refine ⟨f,.inr ?_,fun _ => Iff.rfl⟩
  rintro ⟨b,eb,fb⟩
  apply lc_incident sym step turn axes quiet pin two ek (sym _ _ eb)
  intro al
  exact lc_along sym axes turn al (lc_reverse sym axes turn quiet) f (.inl rfl) (sym _ _ fb)

/-- If e was its own exception the occupied radial probe t cannot be
e. Retargeting at t places the pin back at the reference. -/
theorem lc_no_cover (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o)
    (pos : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u)
    (quiet : sx_quiet Q e f) (axis : pj_axis Q e o)
    (pins : ∀ a, Radial Q e a → a=o ∨ ∃ k, Q a k ∧
      ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  intro axes
  have turn := lc_weak sym axes loc
  obtain ⟨_,_,m,v,eu⟩ := pos
  obtain ⟨t,rt,row⟩ := m.1.aligned v
  have et := sym _ _ ((row e).mpr (sym _ _ eu))
  rcases pins e (.inl rfl) with eq|⟨_,_,pin⟩
  · subst o
    have no : ¬ Q e e := fun ee =>
      ((ex_contact_of sym step quiet).2 _ _ step.2.1).mp ee e (.inl rfl) ee
    have ne : t≠e := fun h => no (h ▸ et)
    obtain ⟨⟨_,_,p,move⟩,unique⟩ := (axis t rt).resolve_left ne
    obtain ⟨_,_,pin⟩ := (pins _ rt).resolve_left ne
    obtain ⟨_,_,moved⟩ := cf_retarget sym step p move unique
    have same (x : X) : Aligned Q e x ↔ Aligned Q t x :=
      ⟨fun h => total_aligned_flip ((p.1.2.2 move x).mp (total_aligned_flip h)),
       fun h => total_aligned_flip ((p.1.2.2 move x).mpr (total_aligned_flip h))⟩
    have tt (x : X) : ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q t y := by
      intro bad
      apply turn x
      rintro ⟨a,D,d,xa,ea⟩
      exact bad ⟨a,D,d,xa,(same a).mp ea⟩
    have aa (x) (r : Radial Q t x) : ∃ P R, sc_pair Q P R ∧ P t x := by
      obtain ⟨_,_,h,ex⟩ := ex_cover_axis axes ((same x).mpr ⟨_,r,fun _ => Iff.rfl⟩)
      exact ⟨_,_,sc_join (rb_shift_back p) h,e,move,ex⟩
    have te : Aligned Q t e := total_aligned_flip ⟨_,rt,fun _ => Iff.rfl⟩
    have qt := lc_reverse sym axes turn
      (lc_along sym axes turn (total_aligned_flip te) (lc_reverse sym axes turn quiet))
    have re : Radial Q t e := .inr (fun ⟨z,tz,ez⟩ =>
      (rt.resolve_left (fun h => ne h.symm)) ⟨z,ez,tz⟩)
    apply lc_positive sym moved tt aa qt ⟨_,re,sym _ _ et⟩ (k:=_)
    rintro z ⟨y,ny,ty,yz⟩ zk
    exact pin z ⟨y,ny,lc_reverse sym axes turn
      (lc_along sym axes turn te (lc_reverse sym axes turn ty)),yz⟩ zk
  exact lc_positive sym step turn axes quiet ⟨_,rt,et⟩ pin

#print axioms lc_column
#print axioms lc_incident
#print axioms lc_positive
#print axioms lc_no_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

