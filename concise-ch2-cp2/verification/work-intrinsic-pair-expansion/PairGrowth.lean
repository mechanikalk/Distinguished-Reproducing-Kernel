import PairDiagonal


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

/-- A finite history of emitted labels can grow by comparing two
    reversed outputs. In the diagonal version the two inputs coincide.
    Only labels other than the two distinguished ones are tracked. -/
def pp_grows (K : X → X → X → Prop) (e o : X) :=
  ∀ (diag : Bool) (S : X → Prop), Batch S → (∃ d, S d) →
    (∀ d, S d → d≠o ∧ d≠e ∧ ∃ x y, K x y d ∧ (diag=true → x=y)) →
    ∃ d a b s t u, S d ∧ (diag=true → a=b) ∧
      K a b s ∧ K b a t ∧ K s t u ∧ K d e u ∧ s≠o ∧ s≠e ∧ ¬ S s

theorem pp_escape (r : ReturnsAt K e f o) (h : script_sign_history K) : pp_grows K e o := by
  have avoid (d s : X) (nd : d≠o) (ne : d≠e) (sq : Times (Links K) e f s s d) :
      s≠o ∧ s≠e := by
    constructor
    · intro eq
      exact Temperature.live_right r.spine sq (fun z => nd (r.spine.pin z)) (eq.symm ▸ r.spine.origin)
    rintro rfl
    exact ne (r.spine.incidence.rays.single sq (r.spine.unit_left (.inl rfl)))
  intro diag S fin inh all
  cases diag
  · obtain ⟨d,a,s,t,u,sd,ae,ea,st,de,sq,no⟩ := pp_open_batch r h fin inh (by
      intro d sd
      obtain ⟨nd,_,x,y,xy,_⟩ := all d sd
      exact ⟨nd,x,y,xy⟩)
    obtain ⟨nd,ne,_⟩ := all d sd
    obtain ⟨so,se⟩ := avoid d s nd ne sq
    exact ⟨d,a,e,s,t,u,sd,(fun h => nomatch h),ae,ea,st,de,so,se,no⟩
  have axes (d : X) (sd : S d) : d≠e ∧ ∃ x, K x x d := by
    obtain ⟨_,ne,x,y,xy,eq⟩ := all d sd
    obtain rfl := eq rfl
    exact ⟨ne,x,xy⟩
  obtain ⟨d,a,s,u,sd,aa,ss,de,_,_,no⟩ := pp_diag_batch r h fin inh axes
  obtain ⟨ne,x,xx⟩ := axes d sd
  obtain ⟨so,se⟩ := avoid d s (all d sd).1 ne ((positive_step r xx aa).mp ⟨u,ss,de⟩)
  exact ⟨d,a,a,s,s,u,sd,fun _ => rfl,aa,aa,ss,de,so,se,no⟩

/-- One old site in each mode suffices to derive the global rule.
    For the unrestricted mode only the symmetric pole needs testing. -/
theorem pp_singleton (r : ReturnsAt K e f o) (grow : pp_grows K e o) :
    script_sign_history K := by
  obtain ⟨x,d,xe,_,de,_⟩ := pp_pole r
  have do' : d≠o := fun eq => r.spine.origin e (eq ▸ (compact_link r).mp de)
  have de' : d≠e := by
    intro eq
    exact (Temperature.diagonal r (show K e e o from eq ▸ de)).2.2 r.spine.origin
  obtain ⟨v,a,b,s,t,u,vd,_,ab,ba,st,vu,_⟩ :=
    grow false _ (Release.single d) ⟨d,rfl⟩
      (by rintro _ rfl; exact ⟨do',de',x,e,xe,fun h => nomatch h⟩)
  change v=d at vd
  subst v
  have uo := datum_functional r.datum _ _ _ _ vu de
  have edge : Cycle.OrthogonalOutputs K s t :=
    ⟨⟨a,b,ab,ba⟩,(compact_link r).mp (uo ▸ st)⟩
  refine (script_sign_history_iff r).mpr
    ⟨⟨a,b,s,t,ab,ba,(Cycle.orientations r edge).1⟩,o,e,r.1.1,?_⟩
  intro y j yy
  rcases axis_split r.spine (lg_radial r.2 yy) (.inl rfl) with je|ne
  · subst j
    obtain ⟨w,ee⟩ := Escape.table_value r e e
    exact ⟨o,e,w,r.1.1 o,ee,ee⟩
  have jo : j≠o := fun h => (Temperature.diagonal r yy).2.2 (h.symm ▸ r.spine.origin)
  obtain ⟨l,m,n,i,k,z,lj,eq,mn,nm,ik,lz,_⟩ :=
    grow true _ (Release.single j) ⟨j,rfl⟩
      (by rintro _ rfl; exact ⟨jo,ne,y,y,yy,fun _ => rfl⟩)
  change l=j at lj
  subst l
  obtain rfl := eq rfl
  obtain rfl := datum_functional r.datum _ _ _ _ mn nm
  exact ⟨m,i,z,mn,ik,lz⟩

theorem pp_growth_iff (r : ReturnsAt K e f o) :
    pp_grows K e o ↔ pp_cells K e :=
  (show pp_grows K e o ↔ script_sign_history K from
    ⟨pp_singleton r,pp_escape r⟩).trans (pp_iff r).symm

#print axioms pp_grows
#print axioms pp_escape
#print axioms pp_singleton
#print axioms pp_growth_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
