import ReturnFramePeriod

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

/-- A comparison inside the simultaneous orbit forces that symmetry
to square to the identity on every row, even away from the reference. -/
theorem pc_involution (g : cf_seed Q e o M) (h : sc_pair Q G G)
    (ea : G e a) (hit : Q e a) :
    ∀ x y z, G x y → G y z → SameRow Q x z := by
  obtain ⟨p,oo⟩ := cf_pair g h
  obtain ⟨b,ab⟩ := p.total a
  have sq := chain_parallel p p
  have fix : Chain G G o o := ⟨o,oo,oo⟩
  have eb : Chain G G e b := ⟨a,ea,ab⟩
  have row := ge_touch (cf_aligned g sq fix eb) hit (g.1 _ _ ((h.2.2 ea ab).mp hit))
  exact fun _ y _ xy yz => cf_centred g sq fix (ex_live_e g.1 g.2.1) eb row ⟨y,xy,yz⟩

/-- A simultaneous orbit containing one positive comparison identifies
the two possible calibrations before any product test. -/
theorem pc_static (g : cf_seed Q e o M) :
    (∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a) ↔ Q e e ∨ po_flip Q o e e := by
  constructor
  · rintro ⟨G,a,h,ea,hit⟩
    rcases cf_sign g h (pc_involution g h ea hit) with fixed|neg
    · exact .inl ((fixed ea e).mpr (g.1 _ _ hit))
    exact .inr ⟨a,neg ea,hit⟩
  rintro (loop|⟨a,neg,hit⟩)
  · exact ⟨Eq,e,sc_refl Q,rfl,loop⟩
  exact ⟨po_neg Q o,a,(cf_opposite g).1,neg,hit⟩

/-- Contact with the additive opposite characterizes translation. -/
theorem pc_translate (g : cf_seed Q e o M) :
    po_flip Q o e e ↔
      ∀ x y z, M x y → IntrinsicSum Q e x z → SameRow Q y z := by
  constructor
  · rintro ⟨a,ea,hit⟩ x y z xy xz
    obtain ⟨p,oe,_⟩ := cf_translate g (ex_live_e g.1 g.2.1)
    obtain ⟨t,to'⟩ := g.2.1.1.onto o
    have te := (g.2.1.2.2 t o to').resolve_right (fun ⟨k,_,ok⟩ => (cf_empty g).1 k ok)
    exact cf_rigid_contact g g.2.1.1 p g.2.1.2.1 oe to' ea te (g.1 _ _ hit) xy xz
  intro translation
  obtain ⟨a,ea⟩ := (cf_neg_parallel g).1.total e
  obtain ⟨z,az⟩ := g.2.1.1.total a
  have row := translation a z o az ea
  have ae := (g.2.1.2.2 _ _ az).resolve_right
    (fun ⟨t,_,zt⟩ => (cf_empty g).1 _ ((row _).mp zt))
  exact ⟨a,ea,g.1 _ _ ae⟩

/-- The orbit observation and the transverse two-step observation
are equivalent already on the additive geometry. -/
theorem pc_probe (g : cf_seed Q e o M) (q : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e) :
    (∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a) ↔
      ∃ u v t, M f u ∧ M u v ∧ Radial Q f t ∧ Q f t ∧ Q v t := by
  have live := ex_live_e g.1 g.2.1
  have zero := (cf_empty g).1
  have nf : ¬ Origin Q f := fun h => live ((d.origin fe).mp h)
  obtain ⟨p,oe,_⟩ := cf_translate g live
  apply (pc_static g).trans
  constructor
  · intro alt
    obtain ⟨a,ra,ea⟩ := (ex_decide g.1 g.2.1 g.2.2.1.1 e).resolve_right
      (fun s => zero e (((ex_contact_of g.1 g.2.1 q).2 _ _ g.2.1.2.1).mpr s))
    obtain ⟨t,ta,_,rt⟩ := d.flip.ray fe ra
    have ft := (d.edge fe ta).mpr ea
    obtain ⟨u,fu⟩ := g.2.1.1.total f
    obtain ⟨v,uv⟩ := g.2.1.1.total u
    refine ⟨u,v,t,fu,uv,rt,ft,?_⟩
    rcases alt with loop|flip
    · exact ((cf_reflect g loop).2 f u v fu uv t).mp ft
    have along {x y} (xy : M x y) (xt : Q x t) : Q y t := by
      obtain ⟨z,xz⟩ := p.total x
      exact ((pc_translate g |>.mp flip) x y z xy xz t).mpr ((cf_project g nf q xz t rt).mp xt)
    exact along uv (along fu ft)
  rintro ⟨u,v,t,fu,uv,rt,ft,vt⟩
  rcases cf_twice g q fu uv rt ft vt with loop|ut
  · exact .inl loop
  obtain ⟨a,au⟩ := p.onto u
  have at' := (cf_project g nf q au t rt).mpr ut
  exact .inr ((pc_translate g).mpr fun _ _ _ xy xz =>
    cf_rigid_contact g g.2.1.1 p g.2.1.2.1 oe fu au ft at' xy xz)

/-- A static observation on the orbit of the reference suffices.
Neither the transverse bridge nor the displacement occurs in that test. -/
theorem pc_period (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turns : co_turns Q e o) (ne : e≠o) (q : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e) :
    (∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a) ↔
      ∃ u v t, M f u ∧ M u v ∧ Radial Q f t ∧ Q f t ∧ Q v t := by
  have free := cf_moved sym step turns ne
  have zero := cf_origin sym step free (cf_align sym step free turns) turns.2
  exact pc_probe (cf_seed_of sym step zero turns) q d fe

#print axioms pc_involution
#print axioms pc_static
#print axioms pc_translate
#print axioms pc_probe
#print axioms pc_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
