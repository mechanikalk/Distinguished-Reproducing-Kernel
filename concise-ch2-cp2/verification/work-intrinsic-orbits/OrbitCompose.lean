import OrbitAction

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- A labelled action is maximal on representatives. All points with the
   same incidence row as an output are still outputs of that action. -/
theorem acts_row {bit : Bool} (a : Acts Q e f b bit x y)
    (s : SameRow Q y z) : Acts Q e f b bit x z := by
  have h {w} (t : TurnSecond Q e f b w y) : TurnSecond Q e f b w z := by
    obtain ⟨_,_,_,g,m,k⟩ := t
    obtain ⟨ka,kb,h₁,_,_,h₂,h₃,h₄,h₅⟩ := k
    exact ⟨_,_,_,g,m,ka,kb,(fun t rt => (h₁ t rt).trans (s t)),_,_,h₂,h₃,h₄,
      fun t rt => (s t).symm.trans (h₅ t rt)⟩
  cases bit
  · exact h a
  obtain ⟨w,t,r⟩ := a
  exact ⟨w,t,h r⟩

theorem acts_product (p : Spine Q e f o) {bit : Bool} (g : Grid Q e f o b y)
    (h : Acts Q e f c bit y z) :
    ∃ u v, (if bit then Adjoint Q e f b u else b=u) ∧
      Times Q e f u c v ∧ Grid Q e f o v z := by
  cases bit
  · obtain ⟨a,t,v,k,m,j⟩ := h
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves g k (fun _ => Iff.rfl)
    exact ⟨_,_,rfl,m,j⟩
  obtain ⟨_,⟨_,_,_,_,a,d,ax,by'⟩,_,_,_,k,m,j⟩ := h
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves g a (fun _ => Iff.rfl)
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves d k (fun _ => Iff.rfl)
  obtain rfl := adjoint_unique p (adjoint_zero p) ax
  exact ⟨_,_,by',m,j⟩

/- Apply the action with factor b and then the action with factor c.
   The second bit decides whether it conjugates the first multiplier.
   This identity of relations does not assume a unique point per row. -/
theorem compose_actions (r : ReturnsAt K e f o) (hb : UnitFactor (Links K) e f b)
    (hc : UnitFactor (Links K) e f c) (i j : Bool) :
    let P := Links K
    ∃ u v, (if j then Adjoint P e f b u else b=u) ∧ Times P e f u c v ∧
      UnitFactor P e f v ∧ ∀ x y,
        Chain (Acts P e f b i) (Acts P e f c j) x y ↔ Acts P e f v (Bool.xor i j) x y := by
  intro P
  have p := r.spine
  obtain ⟨first,a⟩ := action r hb i
  obtain ⟨second,d⟩ := action r hc j
  have g := first.chain second
  obtain ⟨v,hv,s⟩ := action_factor r g (compose_bit a d)
  obtain ⟨y,fy⟩ := first.1.1 f
  obtain ⟨z,yz⟩ := second.1.1 y
  have last := (action_mark p hv _).mp (s f z ⟨_,fy,yz⟩)
  obtain ⟨_,_,h,t,hz⟩ := acts_product p ((action_mark p hb i).mp fy) yz
  obtain rfl := (p.incidence.coords p.moves last hz (fun _ => Iff.rfl)).2
  refine ⟨_,_,h,t,hv,fun x y => ⟨s x y,?_⟩⟩
  intro xy
  obtain ⟨w,xw⟩ := g.1.1 x
  obtain ⟨l,xl,lw⟩ := xw
  have whole := ((graph_iff r).mp (action r hv (Bool.xor i j)).1).1
  exact ⟨l,xl,acts_row lw (whole.same_row (s x w ⟨l,xl,lw⟩) xy)⟩

#print axioms acts_row
#print axioms acts_product
#print axioms compose_actions
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
