import NativeProjectiveBalanceDual

/-! The origin label records incidence and the unit label records a silent argument. This relation inherits the original paired actions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q M : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {N : X → X → Prop}

def Mask (Q : X → X → Prop) (e o x y z : X) :=
  (Q x y ∧ z=o) ∨ ((Origin Q x ∨ Origin Q y) ∧ z=e)

theorem mask_row (p : Spine Q e f o) :
    ConstantRow (Mask Q e o) x z ↔ Origin Q x ∧ z=e := by
  constructor
  · intro row
    rcases row o with ⟨hit,_⟩ | ⟨_,hz⟩
    · exact (p.origin x (p.symmetric hit)).elim
    subst z
    rcases row e with ⟨_,eq⟩ | ⟨h,_⟩
    · exact (p.unit (eq.symm ▸ p.origin)).elim
    exact ⟨h.resolve_right p.unit,rfl⟩
  · rintro ⟨h,rfl⟩ y
    exact .inr ⟨.inl h,rfl⟩

theorem mask_edges (p : Spine Q e f o) : Equivalent Q (KernelEdges (Mask Q e o)) := by
  intro x y
  constructor
  · exact fun hit => ⟨o,e,.inl ⟨hit,rfl⟩,(mask_row p).mpr ⟨p.origin,rfl⟩⟩
  · rintro ⟨z,w,h,row⟩
    rcases h with ⟨hit,_⟩ | ⟨_,rfl⟩
    · exact hit
    exact (p.unit ((mask_row p).mp row).1).elim

theorem mask_symm (p : Spine Q e f o) (x y z : X) : Mask Q e o x y z ↔ Mask Q e o y x z :=
  or_congr (and_congr ⟨p.symmetric,p.symmetric⟩ Iff.rfl) (and_congr or_comm Iff.rfl)

theorem mask_swap (p : Spine Q e f o) : Swap (Mask Q e o) o :=
  fun _ _ a => ⟨a.cols,a.rows,a.right,a.left,fun m n z =>
    (mask_symm p _ _ z).trans ((a.labels n m z).trans (mask_symm p _ _ z))⟩

theorem mask_transport (h : Bridge Q Q M) : Transport (Mask Q e o) M :=
  ⟨h.left,h.right,fun x y _ => or_congr (and_congr (h.edge x y) Iff.rfl)
    (and_congr (or_congr (h.origin x) (h.origin y)) Iff.rfl)⟩

theorem mask_along (p : Spine Q e f o) : AlongTable (KernelEdges (Mask Q e o)) e f (Mask Q e o) := by
  have g := mask_edges p
  constructor
  · obtain ⟨_,h,ef,fe,fix⟩ := p.exchange
    exact ⟨_,mask_transport h,ef,fe,fun _ _ k r => fix
      ⟨(g.same _ _ _).mpr k.1,(g.same _ _ _).mpr k.2⟩ ((g.radial _ _).mpr r)⟩
  · intro x
    obtain ⟨_,_,h,xy,r,pin⟩ := p.orbits x
    exact ⟨_,_,mask_transport h,xy,(g.radial _ _).mp r,pin⟩

theorem mask_action (p : Spine (KernelEdges K) e f o) (a : Action K o M N) :
    Action (Mask (KernelEdges K) e o) o M N := by
  have g := mask_edges p
  refine ⟨parallel_under g a.rows,parallel_under g a.cols,a.left,a.right,?_⟩
  intro x y u v mx ny z
  have b : Origin (KernelEdges K) y ↔ Origin (KernelEdges K) v := by
    constructor
    · intro ho w hit
      obtain ⟨_,m⟩ := a.rows.onto w
      exact ho _ (p.symmetric ((a.edge m ny).mpr (p.symmetric hit)))
    · intro ho w hit
      obtain ⟨_,m⟩ := a.rows.total w
      exact ho _ (p.symmetric ((a.edge m ny).mp (p.symmetric hit)))
  exact or_congr (and_congr (a.edge mx ny) Iff.rfl)
    (and_congr (or_congr (a.origin mx) b) Iff.rfl)

theorem mask_reach (p : Spine (KernelEdges K) e f o) (r : Reach K e o) :
    Reach (Mask (KernelEdges K) e o) e o := by
  have g := mask_edges p
  intro a ra na
  obtain ⟨_,_,h,m,k⟩ := r a ((g.radial e a).mpr ra) fun z => na ((g.origin _).mp z)
  exact ⟨_,_,mask_action p h,m,k⟩

#print axioms Mask
#print axioms mask_row
#print axioms mask_edges
#print axioms mask_symm
#print axioms mask_swap
#print axioms mask_transport
#print axioms mask_along
#print axioms mask_action
#print axioms mask_reach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
