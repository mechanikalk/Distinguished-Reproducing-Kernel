import ReturnMeetTower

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

/-- The moving row loses a positive entry and gains a positive entry.
Even an independently chosen total and onto motion of columns cannot
make this displacement a comparison symmetry of the original relation. -/
theorem scp_change (d : sc_pair Q D D) (p : mt_process (ProbeHit Q D) e o M) :
    Origin Q o ∧ M o e ∧
    ∀ N : X → X → Prop, (∀ x, ∃ y, N x y) → (∀ y, ∃ x, N x y) →
      (∃ a b c, M a o ∧ N b c ∧ Q a b ∧ ¬ Q o c) ∧
      (∃ b c, N b c ∧ ¬ Q o b ∧ Q e c) := by
  have empty := mt_origin p.1 p.2.1 (p.2.2.1 e (.inl rfl)) p.2.2.2.1
  have z : Origin Q o := by
    intro t ot
    obtain ⟨y,yt⟩ := d.1.2.1 t
    exact empty y ⟨t,yt,ot⟩
  have s := p.2.1
  obtain ⟨a,ao⟩ := s.1.onto o
  have ae := (s.2.2 _ _ ao).resolve_right (fun ⟨t,_,ot⟩ => empty t ot)
  obtain ⟨b,_,ab⟩ := ae
  obtain ⟨_,_,c,_,ec⟩ := (s.2.2 _ _ s.2.1).resolve_left (empty e)
  refine ⟨z,s.2.1,?_⟩
  intro N total onto
  obtain ⟨u,bu⟩ := total b
  obtain ⟨v,vc⟩ := onto c
  exact ⟨⟨a,b,u,ao,bu,ab,z u⟩,⟨v,c,vc,z v,ec⟩⟩

/-- The symmetry fixes the origin. The displacement has a different
effect even when the very same displacement acts on both arguments. -/
theorem scp_roles (d : sc_pair Q D D) (p : mt_process (ProbeHit Q D) e o M) :
      (∀ H, Bridge Q Q H → H o o ∧ ∀ x y, H x y → (x=o ↔ y=o)) ∧
      D o o ∧ M o e ∧ e≠o ∧ ¬ Bridge Q Q M ∧
      (∃ a b c, M a o ∧ M b c ∧ Q a b ∧ ¬ Q o c) ∧
      (∃ b c, M b c ∧ ¬ Q o b ∧ Q e c) := by
  have free := p.2.2.1 e (.inl rfl)
  have ne := mt_ne p.2.1 free
  have org := (mt_intersection p.1 p.2.1 free p.2.2.2.1).1
  have unique (x : X) : Origin Q x ↔ x=o := by
    refine Iff.trans ?_ (org x)
    constructor
    · exact fun z _ ⟨t,_,xt⟩ => z t xt
    intro z t xt
    obtain ⟨y,yt⟩ := d.1.2.1 t
    exact z y ⟨t,yt,xt⟩
  have rigid (H) (b : Bridge Q Q H) :
      H o o ∧ ∀ x y, H x y → (x=o ↔ y=o) := by
    have r (x y) (xy : H x y) := (unique x).symm.trans ((b.origin xy).trans (unique y))
    obtain ⟨y,oy⟩ := b.left o
    exact ⟨(r o y oy).mp rfl ▸ oy,r⟩
  have bd : Bridge Q Q D := ⟨d.1.1,d.1.2.1,fun u v => d.2.2 u v⟩
  obtain ⟨_,oe,w⟩ := scp_change d p
  have step := p.2.1.1
  exact ⟨rigid,(rigid D bd).1,oe,ne,
    fun b => ne (((rigid M b).2 o e oe).mp rfl),w M step.total step.onto⟩

/-- A history grows by one row class at each step. Already observed
triples keep all their readings by inclusion, on both faces at once. -/
theorem scp_history (p : mt_process (ProbeHit Q D) e o M) :
    let P := ProbeHit Q D
      ∀ x n, let S := gr_past P M x n
             let T := gr_past P M x (n+1)
             (∀ u, S u → T u) ∧
             (∀ s u v w, S u → S v → S w →
               (Growth.Seen (Dual Q e s) T u v w ↔ Growth.Seen (Dual Q e s) S u v w)) ∧
             ∃ y, gr_path M x (n+1) y ∧ T y ∧ ¬ S y ∧
               ∀ z, (T z ∧ ¬ S z) ↔ SameRow P y z := by
  intro P x n
  obtain ⟨keep,seen,gain⟩ := gr_grows (co_motion.mp (mt_equivalent.mp p)) x n
  exact ⟨keep,fun s => seen (Dual Q e s),gain⟩

/-- The same witnesses give a solution, a symmetry, a displacement that
changes incidence in both directions, and nested histories on both faces. -/
theorem scp_tower (h : mt_datum Q) :
    ∃ e o D M, let P := ProbeHit Q D
      sc_pair Q D D ∧ mt_process P e o M ∧
      rf_solution Q e (Dual Q e true) (Dual Q e false) ∧
      D o o ∧ M o e ∧ e≠o ∧ ¬ Bridge Q Q M ∧
      (∃ a b c, M a o ∧ M b c ∧ Q a b ∧ ¬ Q o c) ∧
      (∃ b c, M b c ∧ ¬ Q o b ∧ Q e c) ∧
      ∀ x n, let S := gr_past P M x n
             let T := gr_past P M x (n+1)
             (∀ u, S u → T u) ∧
             (∀ s u v w, S u → S v → S w →
               (Growth.Seen (Dual Q e s) T u v w ↔ Growth.Seen (Dual Q e s) S u v w)) ∧
             ∃ y, gr_path M x (n+1) y ∧ T y ∧ ¬ S y ∧
               ∀ z, (T z ∧ ¬ S z) ↔ SameRow P y z := by
  obtain ⟨e,o,D,M,d,p,_,_,sol,_⟩ := mt_tower h
  obtain ⟨_,fixed,move,ne,no,lost,gained⟩ := scp_roles d p
  exact ⟨e,o,D,M,d,p,sol,fixed,move,ne,no,lost,gained,scp_history p⟩

#print axioms scp_change
#print axioms scp_roles
#print axioms scp_history
#print axioms scp_tower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
