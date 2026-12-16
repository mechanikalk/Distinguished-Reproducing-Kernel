import ReadingSymmetry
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

/- The return time may vary with the axial point. -/
def iterate (r : Relabel Q Q) (x : X) (n : Nat) :=
  Nat.rec (motive := fun _ => X) x (fun _ z => r.send z) n

def Periodic (Q : X → X → Prop) (e f : X) :=
  ∃ r : Relabel Q Q, r.send e=e ∧ r.send f=f ∧ (∃ z, r.send z≠z) ∧
    ∀ x, Radial Q e x → ∃ n : Nat, iterate r x n.succ=x

def Comparable (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) :=
  ∀ x y, Reading A x x → Reading A y y → ¬ ¬ Compares Q e x y

theorem periodic_adjoint (h : FactorGeometry Q e f o) {r : Relabel Q Q}
    (re : r.send e=e) (rf : r.send f=f) (ax : Adjoint Q e f x y) :
    Adjoint Q e f (r.send x) (r.send y) := by
  have c := (r.conjugate e f x y).mp (adjoint_conjugate h.spine h.anchor ax)
  rw [re,rf] at c
  exact (conjugate_iff h.spine h.anchor).mp c

theorem periodic_order (h : FactorGeometry Q e f o) {r : Relabel Q Q}
    (re : r.send e=e) (rf : r.send f=f) (xy : NormBelow Q e f x y) :
    NormBelow Q e f (r.send x) (r.send y) := by
  obtain ⟨a,⟨u,v,adj,prod⟩,sum⟩ := xy
  have mul := (r.times e f u v a).mp prod
  rw [re,rf] at mul
  exact ⟨_,⟨_,_,periodic_adjoint h re rf adj,mul⟩,mirror_sum re rf sum⟩

/- Traverse a finite orbit in a transitive relation, starting at the
   image of x. This applies in each orientation of the norm order. -/
theorem periodic_back {r : Relabel Q Q} {n : Nat}
    (tr : ∀ {u v w}, D u v → D v w → D u w)
    (move : ∀ {u v}, D u v → D (r.send u) (r.send v))
    (cycle : iterate r x n.succ=x) (step : D x (r.send x)) : D (r.send x) x := by
  have chain : ∀ k, D x (iterate r x (Nat.succ k)) :=
    Nat.rec step (fun _ prev => tr step (move prev))
  cases n with
  | zero =>
    change r.send x=x at cycle
    rw [cycle] at step ⊢
    exact step
  | succ k =>
    have back : D (r.send x) (iterate r x k.succ.succ) := move (chain k)
    rw [cycle] at back
    exact back

theorem periodic_fix (h : FactorGeometry Q e f o) {r : Relabel Q Q} {n : Nat}
    (re : r.send e=e) (rf : r.send f=f) (cycle : iterate r x n.succ=x)
    (cmp : Compares Q e x (r.send x)) : r.send x=x := by
  have p := h.spine
  rcases cmp with up|down
  · have step := (norm_test p h.anchor _ _).mp up
    exact norm_antisymm p (periodic_back (D:=NormBelow Q e f) (norm_trans p h.anchor)
      (periodic_order h re rf) cycle step) step
  have step := (norm_test p h.anchor _ _).mp down
  exact norm_antisymm p step (periodic_back (D:=fun x y => NormBelow Q e f y x)
    (fun u v => norm_trans p h.anchor v u) (periodic_order h re rf) cycle step)

theorem periodic_still (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (period : Periodic Q e f) (cmp : Comparable Q e A) : StillReal Q f A := by
  obtain ⟨r,re,rf,moved,returns⟩ := period
  refine ⟨r,rf,moved,?_⟩
  intro x real
  have p := h.spine
  have ax := (reading_self_iff h g).mp real
  have ay := periodic_adjoint h re rf ax
  obtain ⟨n,cycle⟩ := returns x ax.1
  obtain ⟨_,gap⟩ := (Seed.moves p.incidence p.moves).solve p.origin ay.1 ax.1
  rcases p.split ((p.incidence.projective_plus p.moves _ _ _).mpr gap).2.1 with z|nz
  · exact (norm_equal p gap).mpr z
  exact False.elim (cmp x (r.send x) real ((reading_self_iff h g).mpr ay)
    (fun c => (norm_strict p gap).mpr nz (periodic_fix h re rf cycle c)))

theorem twin_periodic (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (gen : Generator Q e i) (twin : TwinRepresentative Q e f) : Periodic Q e f := by
  have p := h.spine
  obtain ⟨u,inj,onto,uf,action⟩ := twin
  let r : Relabel Q Q := ⟨u,inj,onto,fun x y => (action x).respects p ab (action y)⟩
  have re := adjoint_unique p ((action e).axis p (.inl rfl)) (adjoint_unit p)
  obtain ⟨x,y,_,_,_,star,ne,_⟩ := gen
  have ax := (conjugate_iff p h.anchor).mp ((projective_star_iff p).mp star)
  have eq := adjoint_unique p ((action x).axis p ax.radial) ax
  refine ⟨r,re,uf,⟨x,fun fix => ne (fix.symm.trans eq)⟩,?_⟩
  intro z rz
  have az := (action z).axis p rz
  exact ⟨1,adjoint_unique p ((action (u z)).axis p az.1) (az.reverse p)⟩

#print axioms iterate
#print axioms Periodic
#print axioms Comparable
#print axioms periodic_adjoint
#print axioms periodic_order
#print axioms periodic_back
#print axioms periodic_fix
#print axioms periodic_still
#print axioms twin_periodic

end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
