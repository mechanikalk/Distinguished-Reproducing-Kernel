import ReturnLocalCover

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

/-- The stationary case needs turns only for contacts with e. -/
theorem lc_stationary (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o)
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) : Origin Q o := by
  obtain ⟨_,_,q,_,_,test⟩ := trial
  have ne := ex_live_e sym step
  have neq := mt_ne step free
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases co_axis test _ r with eq|⟨⟨_,_,p,ex⟩,_⟩
    · exact .inr eq
    have same := fixed _ _ p _ ex
    exact .inl (r.resolve_right fun h => ne fun t et => h ⟨t,et,(same _).mp et⟩).symm
  have contact := (ex_contact_of sym step q).2
  have no : ¬ Q o e := fun oe => (contact o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,r,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ r).resolve_right fun h => no (h ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  obtain ⟨y,ey⟩ := step.1.total e
  have ry : Radial Q e y := by
    right
    rintro ⟨k,ek,yk⟩
    have same := (step.1.compare (fun h => h e (sym _ _ ek)) step.2.1 ey).mpr (rb_shift_meet sym ek yk)
    exact miss ⟨k,ek,(same k (.inl rfl)).mpr ek⟩
  have yo := (axis _ ry).resolve_left fun eq => free (eq ▸ ey)
  subst y
  have oo := (contact e o ey).mp ee o (.inr miss)
  have one (x : X) (xe : Q x e) : ∃ D, Bridge Q Q D ∧ D x e := by
    obtain ⟨a,D,d,xa,ea,away⟩ := loc x xe
    exact ⟨D,d,((axis a (co_radial (co_axis test) neq ea)).resolve_right away) ▸ xa⟩
  have two (x z : X) (ez : Q e z) (xz : Q x z) : ∃ D, Bridge Q Q D ∧ D x e := by
    obtain ⟨D,d,ze⟩ := one _ (sym _ _ ez)
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨T,m,ue⟩ := one u ((d.edge xu ze).mp xz)
    exact ⟨_,rr_compose d m,u,xu,ue⟩
  have only (x : X) (off : ¬ Q x x) : x=o := by
    refine (axis x (.inr ?_)).resolve_left (fun eq => off (eq.symm ▸ ee))
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    exact off ((d.edge xe xe).mpr ee)
  intro x ox
  have rx : Radial Q e x := by
    right
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    obtain ⟨b,ob⟩ := d.left o
    have bo := only b (fun loop => oo ((d.edge ob ob).mpr loop))
    exact no (bo ▸ (d.edge ob xe).mp ox)
  exact (axis x rx).elim (fun eq => no (eq ▸ ox)) (fun eq => oo (eq ▸ ox))


/-- The exception is empty before any target has been aligned. -/
theorem lc_origin (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o)
    (pos : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u)
    (quiet : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (trial : co_trials Q e o D)
    (pins : ∀ a, Radial Q e a → a=o ∨ ∃ k, Q a k ∧
      ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a) :
    e≠o ∧ Origin Q o := by
  have no := lc_no_cover sym step loc pos quiet (co_axis trial) pins
  have axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a :=
    fun _ r => (co_axis trial _ r).imp id And.left
  obtain ⟨ne,miss,_,fixed⟩ := cf_exception no axis
  have test : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D :=
    ⟨f,D,quiet,d,fe,trial⟩
  have free := cf_free sym step ne test
  refine ⟨ne,?_⟩
  intro t ot
  have move : ¬ rb_still Q e := fun q => lc_stationary sym step free loc test miss q t ot
  exact cf_moving sym step test axis fixed move t ot

/-- Test a label against any occupied direction already turned to
the reference. A positive answer transports a turn back. -/
theorem lc_detect (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (src : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a)
    (axis : pj_axis Q e o) (zero : Origin Q o) (d : Bridge Q Q D) (xa : D x a)
    (m : sc_pair Q H J) (ea : H e a) (y : X) :
    (∃ b U, Bridge Q Q U ∧ U y b ∧ Aligned Q e b) ∨ sx_quiet Q x y := by
  obtain ⟨w,yw⟩ := d.left y
  rcases mt_decide sym step (f:=o) (fun t _ => zero t) w with ⟨t,rt,wt⟩|silent
  · obtain ⟨⟨_,_,p,et⟩,_⟩ := (axis _ rt).resolve_left (fun eq => zero w (eq ▸ sym _ _ wt))
    obtain ⟨b,U,u,wb,eb⟩ := lc_touch sym src p et wt
    exact .inl ⟨_,_,rr_compose d u,⟨w,yw,wb⟩,eb⟩
  right
  apply rr_quiet d.flip xa yw
  intro t rt wt
  obtain ⟨v,rv,row⟩ := total_aligned_flip ((m.1.2.2 ea t).mpr
    (total_aligned_flip ⟨_,rt,fun _ => Iff.rfl⟩))
  exact silent _ rv (sym _ _ ((row w).mpr (sym _ _ wt)))

/-- Reverse the silence between the reference and the given
transverse direction without any global turn. -/
theorem lc_transverse (sym : ∀ x y, Q x y → Q y x)
    (axis : pj_axis Q e o) (zero : Origin Q o)
    (quiet : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) :
    sx_quiet Q f e := by
  intro t rt et
  obtain ⟨a,ta,_,ra⟩ := d.ray fe rt
  obtain ⟨b,eb⟩ := d.left e
  obtain ⟨⟨_,_,m,ea⟩,_⟩ := (axis a ra).resolve_left
    (fun eq => zero b (eq ▸ (d.edge ta eb).mp (sym _ _ et)))
  have u := ir_pair d.flip m
  have ft : ir_push (fun x y => D y x) _ f t := ⟨e,a,fe,ta,ea⟩
  obtain ⟨v,ve⟩ := u.2.1.2.1 e
  obtain ⟨r,rr,row⟩ := total_aligned_flip (u.2.1.aligned ve)
  exact quiet _ rr (sym _ _ ((row f).mpr (((sc_swap sym u).2.2 ve ft).mpr et)))

#print axioms lc_stationary
#print axioms lc_origin
#print axioms lc_detect
#print axioms lc_transverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

