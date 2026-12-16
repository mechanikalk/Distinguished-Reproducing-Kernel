import ReturnComplexEvalOps

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- The recovered inverse equation can be tested entirely on the
    image, retaining the unit as a comparison state. -/
theorem cs_eval_inverse (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β) :
    Projective.inverse Q e x y ↔ cs_eq (cs_mul Q e f o α β) (cs_one Q e f o) :=
  (s.1.spine.incidence.projective_times s.1.spine.moves x y e).trans
    (cs_eval_mul h s nh ph xa yb (cs_eval_one s ph))

theorem cs_eval_cube (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) (zc : cs_eval Q e f i z γ) :
    Cube Q e x z ↔ cs_eq (cs_mul Q e f o (cs_mul Q e f o α α) α) γ := by
  have p := s.1.spine
  have rx := cs_eval_radial s xa
  have mul := p.incidence.projective_times p.moves
  obtain ⟨a,xx⟩ := p.product rx rx
  apply Iff.trans _ (cs_eval_mul h s nh ph (cs_eval_mul_value h s nh ph xa xa xx) xa zc)
  refine ⟨?_,fun ax => ⟨a,(mul _ _ _).mpr xx,(mul _ _ _).mpr ax⟩⟩
  rintro ⟨_,bb,bx⟩
  exact p.incidence.rays.single ((mul _ _ _).mp bb) xx ▸ (mul _ _ _).mp bx

/-- The projective comparison of two axis labels is multiplication
    by the second completed scalar's conjugate. -/
theorem cs_eval_pair (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β)
    (zc : cs_eval Q e f i z γ) :
    Projective.pairing Q e x y z ↔ cs_eq (cs_mul Q e f o α (cs_conj Q e f o β)) γ := by
  have p := s.1.spine
  have rx := cs_eval_radial s xa
  obtain ⟨v,yv⟩ := adjoint_exists p (cs_eval_radial s yb)
  obtain ⟨u,xv⟩ := p.product rx yv.1
  apply Iff.trans _ (cs_eval_mul h s nh ph xa (cs_eval_conj_value s ph yb yv) zc)
  exact ⟨fun pair => pair_unique p (line_pair p rx yv xv) pair ▸ xv,line_pair p rx yv⟩

/-- The actual squared radius of an axis label is represented by the
    sum of the squares of its two principal components. -/
theorem cs_eval_norm_value (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α)
    (xx : Projective.pairing Q e x x z) : sd_eq (cs_norm Q e f o α) (mc_point Q e f z) := by
  have p := s.1.spine
  obtain ⟨a,b,g,ra,ib⟩ := xa
  obtain ⟨n,_,dn,_⟩ := g.norm_value p
  obtain ⟨_,xc,k⟩ := g.norm p (cx_ab s) ph dn
  obtain rfl := pair_unique p (line_pair p g.radial xc k) xx
  obtain ⟨_,_,aa,bb,sum⟩ := dn
  exact cs_eval_sum s (g.realPart.product p g.realPart aa aa)
    (g.imagPart.product p g.imagPart bb bb)
    (cs_eval_product h s nh g.realPart g.realPart ra ra aa)
    (cs_eval_product h s nh g.imagPart g.imagPart ib ib bb) sum

theorem cs_eval_norm (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) (fz : Adjoint Q e f z z) :
    Projective.pairing Q e x x z ↔ sd_eq (cs_norm Q e f o α) (mc_point Q e f z) := by
  refine ⟨cs_eval_norm_value h s nh ph xa,?_⟩
  intro eq
  have p := s.1.spine
  obtain ⟨b,_,xx,_⟩ := pair_value p x x
  have fb := norm_square_fixed p (diagonal_square p s.from_contact xx)
  exact cs_eval_pin s fb fz (cs_eval_norm_value h s nh ph xa xx) eq ▸ xx

/-- Strict interior on the original axis is exactly proper inclusion
    of the completed norm in the principal unit cut. -/
theorem cs_eval_interior (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) :
    UnitInterior Q x ↔
      (∀ t, cs_norm Q e f o α t → mc_point Q e f e t) ∧ ¬ cs_norm Q e f o α e := by
  have p := s.1.spine
  obtain ⟨n,rn,xx,_⟩ := pair_value p x x
  have eq := cs_eval_norm_value h s nh ph xa xx
  have nn := (eq n).mpr (norm_refl p rn)
  apply (unit_less p s.from_contact xx).trans
  constructor
  · rintro ⟨ne,diff⟩
    exact ⟨fun t u => norm_trans p s.from_contact ((eq t).mp u) ne,
      fun u => diff (norm_antisymm p ne ((eq e).mp u))⟩
  rintro ⟨low,miss⟩
  exact ⟨low n nn,fun en => miss (en ▸ nn)⟩

/-- The phase required to read the original scalar operations is
    supplied by the simultaneous return law. The image already covers
    the completed line precisely under the two representation tests. -/
theorem cs_eval_graph (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) :
    ∃ i, AxialPhase Q e f o i ∧
      (∀ x, Radial Q e x → ∃ α, cs_eval Q e f i x α) ∧
      cs_eval Q e f i o (cs_zero Q e f o) ∧ cs_eval Q e f i e (cs_one Q e f o) ∧
      (∀ x α, cs_eval Q e f i x α → cs_state Q e f α) ∧
      (∀ x y α β, cs_eval Q e f i x α → cs_eval Q e f i y β →
        (x=y ↔ cs_eq α β) ∧ (Adjoint Q e f x y ↔ cs_eq (cs_conj Q e f o α) β) ∧
        ∀ z γ, cs_eval Q e f i z γ →
          (Projective.plus Q e x y z ↔ cs_eq (cs_add Q e f α β) γ) ∧
          (Projective.times Q e x y z ↔ cs_eq (cs_mul Q e f o α β) γ) ∧
          (Projective.pairing Q e x y z ↔ cs_eq (cs_mul Q e f o α (cs_conj Q e f o β)) γ)) ∧
      ((∀ α, cs_state Q e f α → ∃ x, cs_eval Q e f i x α) ↔
        hr_hit Q e o ∧ sd_fixed Q e f o) := by
  obtain ⟨i,ph⟩ := cx_phase h s
  have p := s.1.spine
  refine ⟨i,ph,fun _ => cs_eval_total s ph,cs_eval_zero s ph,cs_eval_one s ph,
    fun _ _ => cs_eval_state s,?_,cs_eval_joint h s ph⟩
  intro x y α β xa yb
  refine ⟨cs_eval_eq s ph xa yb,cs_eval_conj s ph xa yb,?_⟩
  intro z γ zc
  exact ⟨(p.incidence.projective_plus p.moves _ _ _).trans (cs_eval_add s ph xa yb zc),
    (p.incidence.projective_times p.moves _ _ _).trans (cs_eval_mul h s nh ph xa yb zc),
    cs_eval_pair h s nh ph xa yb zc⟩

#print axioms cs_eval_inverse
#print axioms cs_eval_cube
#print axioms cs_eval_pair
#print axioms cs_eval_norm_value
#print axioms cs_eval_norm
#print axioms cs_eval_interior
#print axioms cs_eval_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
