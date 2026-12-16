import ReadingPeriodic
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open NativeIncidenceDiagram (Relabel)

/- The action on a point of the marked ray has two possible values.
   Its norm reads itself, so the original relabelling preserves that
   norm and hence the measurement from the origin. -/
theorem motion_branch (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) {r : Relabel Q Q} (re : r.send e=e) (rf : r.send f=f)
    (fix : ∀ x, Reading A x x → r.send x=x) :
    ∀ x, Radial Q e x → x=r.send x ∨ Adjoint Q e f x (r.send x) := by
  have p := h.spine
  have read : ∀ x, Radial Q e x → ∃ a, A o x a ∧ A o (r.send x) a := by
    intro x rx
    obtain ⟨u,ax⟩ := adjoint_exists p rx
    obtain ⟨v,xu⟩ := p.product rx ax.1
    have av := ax.product p (ax.reverse p) xu xu
    have fv := fix v ((reading_self_iff h g).mpr av)
    have prod := (r.times e f x u v).mp xu
    rw [re,rf,fv] at prod
    have ay := periodic_adjoint h re rf ax
    exact (marks_origin h g (line_pair p rx ax xu) (line_pair p ay.radial ay prod)).mpr rfl
  exact fun x => mirror_branch (x:=x) h ab g re rf read

theorem motion_twin (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) {r : Relabel Q Q} (re : r.send e=e) (rf : r.send f=f)
    (fix : ∀ x, Reading A x x → r.send x=x) (moved : ∃ z, r.send z≠z) :
    ∀ x, Twin Q e f x (r.send x) := by
  have branch := motion_branch h g ab re rf fix
  have image := fun t => mirror_axis_action (x:=t) h.spine re rf moved branch
  intro x
  obtain ⟨a,b,gx⟩ := h.spine.cover x
  have gy := (r.grid e f a b x).mp gx
  rw [re,rf] at gy
  exact ⟨_,_,_,_,gx,gy,image a gx.1,image b gx.2.1⟩

/- The two branches at the generator are distinct. In the fixed case,
   testing its sum with each axial point forces that point to be fixed. -/
theorem motion_cases (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (gi : Generator Q e i) {r : Relabel Q Q}
    (re : r.send e=e) (rf : r.send f=f) (fix : ∀ x, Reading A x x → r.send x=x) :
    (r.send i=i ∧ (∀ x, Radial Q e x → r.send x=x) ∧ ∀ x, SameRow Q x (r.send x)) ∨
      (r.send i≠i ∧ ∀ x, Twin Q e f x (r.send x)) := by
  have p := h.spine
  have branch := motion_branch h g ab re rf fix
  obtain ⟨j,ai,ij,sum⟩ := generator_phase p h.anchor ab gi
  have ne := phase_distinct p h.anchor ai ij sum
  rcases branch i ai.radial with fi|ri
  · have axis : ∀ x, Radial Q e x → r.send x=x :=
      fun _ rx => ((mirror_fixed p re rf branch ai fi rx).resolve_left ne).symm
    refine .inl ⟨fi.symm,axis,?_⟩
    intro x
    obtain ⟨a,b,gx⟩ := p.cover x
    have gy := (r.grid e f a b x).mp gx
    rw [re,rf,axis a gx.1,axis b gx.2.1] at gy
    exact p.labels gx gy
  have moved : r.send i≠i := fun eq => ne (eq.symm.trans (adjoint_unique p ri ai))
  exact .inr ⟨moved,motion_twin h g ab re rf fix ⟨i,moved⟩⟩

/- The second iterate is determined even without choosing a generator.
   A point sent to its adjoint returns because the adjoint reverses. -/
theorem motion_order (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) {r : Relabel Q Q} (re : r.send e=e) (rf : r.send f=f)
    (fix : ∀ x, Reading A x x → r.send x=x) :
    (∀ x, Radial Q e x → r.send (r.send x)=x) ∧ ∀ x, SameRow Q x (r.send (r.send x)) := by
  have p := h.spine
  have axis : ∀ x, Radial Q e x → r.send (r.send x)=x := by
    intro x rx
    rcases motion_branch h g ab re rf fix x rx with eq|ax
    · exact (congrArg r.send eq.symm).trans eq.symm
    exact adjoint_unique p (periodic_adjoint h re rf ax) (ax.reverse p)
  refine ⟨axis,?_⟩
  intro x
  obtain ⟨a,b,gx⟩ := p.cover x
  have gy := (r.grid e f a b x).mp gx
  rw [re,rf] at gy
  have gz := (r.grid e f _ _ _).mp gy
  rw [re,rf,axis a gx.1,axis b gx.2.1] at gz
  exact p.labels gx gz

#print axioms motion_branch
#print axioms motion_twin
#print axioms motion_cases
#print axioms motion_order
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
