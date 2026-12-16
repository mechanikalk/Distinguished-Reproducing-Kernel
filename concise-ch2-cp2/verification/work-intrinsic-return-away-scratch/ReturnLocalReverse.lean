import ReturnLocalAway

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

variable {g : X}

/-- Reverse silence follows in the stationary case. If e met the
partner of f, conjugating the exchange by the transverse bridge
would carry e to a label silent at e but still meeting that partner.
The original displacement then produces a contact at e silent at f,
contrary to isolation of e. -/
theorem aw_back (sym : ∀ x y, Q x y → Q y x) (de : mt_st_dir Q e o)
    (m : Generation.Parallel Q M) (eo : M e o) (oe : M o e)
    (d : Bridge Q Q D) (fe : D f e) (ef : sx_quiet Q e f)
    (pin : ∀ z, sx_quiet Q f z → Q z e → z=e) : sx_quiet Q f e := by
  obtain ⟨g,go⟩ := d.right o
  have fg := mt_st_bridge de d.flip fe go
  have off := ef e (.inl rfl)
  have eg : ¬ Q e g := by
    intro eg
    have qo := mt_st_quiet sym fg
      (fun h => ef o (.inr de.2.2.2.2.1) (sym _ _ h))
      (fun h => de.2.2.2.2.1 ⟨g,eg,h⟩)
    let N := ir_push (Reverse D) M
    have n : Generation.Parallel Q N := ir_parallel d.flip m
    have gf : N g f := ⟨o,e,go,fe,oe⟩
    have fg' : N f g := ⟨e,o,fe,go,eo⟩
    obtain ⟨u,eu⟩ := n.total e
    have fu := (n.compare (fun h => h e de.1) gf eu).mp
      (rb_shift_meet sym (sym _ _ eg) de.1)
    have qu : sx_quiet Q e u := fun t rt ut => ef t rt ((fu _ rt).mpr ut)
    have ug : Q u g := by
      have diff : ¬ ¬ Q u g := fun h =>
        (mt_st_exchange sym fg (parallel_reverse n) gf fg' eu).1 h eg
      rcases fg.2.2.2.2.2.2 u with uf|hit|silent
      · exact (diff (mt_st_disjoint sym fg uf)).elim
      · exact hit
      exact (diff (silent g (.inr fg.2.2.2.2.1))).elim
    obtain ⟨v,uv⟩ := m.total u
    have ov : Same Q f o v :=
      (m.compare (fun h => h f fg.1) eo uv).mp (mt_st_both sym fg eg ug)
    have fv : sx_quiet Q f v := fun t rt vt => qo t rt ((ov t rt).mpr vt)
    have ev := (m.compare (fun h => h e de.1) oe uv).mp
      (mt_equal sym de (.inr (.inr ⟨mt_st_quiet sym de de.2.1 de.2.2.1,qu⟩)))
    have eq := pin v fv ((ev e (.inl rfl)).mp de.1)
    exact fv g (.inr fg.2.2.2.2.1) (eq.symm ▸ eg)
  exact mt_st_quiet sym fg (fun h => off (sym _ _ h)) eg

/-- The stationary case needs turns only for contacts with e. -/
theorem aw_oneway (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (test : co_trials Q e o D)
    (hit : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u ∧
      (e≠o → ∀ z, sx_next Q (sx_quiet Q e) z → Q z u → z=e))
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) : Origin Q o := by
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
  intro t ot
  have de : mt_st_dir Q e o := by
    refine ⟨ee,no,oo,⟨t,ot⟩,miss,?_,?_⟩
    · intro x rx
      rcases axis x rx with eq|eq
      · subst x
        exact .inl (fun _ => Iff.rfl)
      subst x
      exact .inr (fun _ => Iff.rfl)
    intro x
    obtain ⟨u,ux⟩ := step.1.onto x
    rcases step.2.2 _ _ ux with ue|⟨w,rw,xw⟩
    · exact .inr (.inr ((contact _ _ ux).mp ue))
    exact (axis w rw).elim (fun s => .inl (s ▸ xw)) (fun s => .inr (.inl (s ▸ xw)))
  obtain ⟨G,u,p,eu,_,pin⟩ := hit
  have nf : ¬ Origin Q f := fun s => ne ((d.origin fe).mp s)
  have row := fixed _ _ p _ eu
  have one : ∀ z, sx_quiet Q f z → Q z e → z=e := fun z fz ze =>
    pin neq z ⟨f,nf,q,fz⟩ (sym _ _ ((row z).mp (sym _ _ ze)))
  have back := aw_back sym de step.1 ey step.2.1 d fe q one
  apply lc_stationary sym step free _ ⟨f,D,q,d,fe,test⟩ miss fixed t ot
  intro x xe
  obtain ⟨a,H,v,xa,ea⟩ := loc x xe
  exact ⟨a,H,v,xa,ea,fun eq => aw_exclude sym de step.1 ey step.2.1 loc axis d fe back one v (eq ▸ xa) xe⟩

/-- No image of a contact is required to avoid the marked exception.
After proving that the exception has an empty row this avoidance
follows at every contact. -/
theorem aw_direct (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (pos : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u ∧
      (e≠o → ∀ z, sx_next Q (sx_quiet Q e) z → Q z u → z=e))
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D ∧
      ∀ a, Radial Q e a → a=o ∨ ∃ k, Q a k ∧ ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a) :
    e≠o ∧ Origin Q o ∧ co_turns Q e o := by
  obtain ⟨f,D,q,d,fe,t,pins⟩ := trial
  have hit : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u := by
    obtain ⟨G,u,p,eu,meet,_⟩ := pos
    exact ⟨G,u,p,eu,meet⟩
  have no := aw_no_cover sym step loc hit q (co_axis t) pins
  have axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a :=
    fun _ r => (co_axis t _ r).imp id And.left
  obtain ⟨ne,miss,_,fixed⟩ := cf_exception no axis
  have test : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D :=
    ⟨f,D,q,d,fe,t⟩
  have free := cf_free sym step ne test
  have zero : Origin Q o := by
    intro z oz
    have move : ¬ rb_still Q e := fun v =>
      aw_oneway sym step free loc q d fe t pos miss v z oz
    exact cf_moving sym step test axis fixed move z oz
  refine lc_turns sym step ?_ hit ⟨f,D,q,d,fe,t,pins⟩
  intro x xe
  obtain ⟨a,H,h,xa,ea⟩ := loc x xe
  exact ⟨a,H,h,xa,ea,fun eq => (h.origin xa).mpr (eq.symm ▸ zero) e xe⟩


#print axioms aw_back
#print axioms aw_oneway
#print axioms aw_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
