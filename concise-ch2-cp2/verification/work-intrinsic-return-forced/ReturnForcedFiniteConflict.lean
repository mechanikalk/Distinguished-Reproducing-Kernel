import ReturnForcedFiniteShift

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

variable {L : X → X → X → Prop} {B : X → Prop} {S : X → Prop}
open NativeIncidencePlane (Numeral)

/-- A supply of pairwise different rows escapes every finite batch.
    The supply is a relation, so no sequence of choices is required. -/
theorem fj_ratio_escape (p : Spine Q e f o) (R : Nat → X → Prop)
    (all : ∀ n, ∃ z, R n z)
    (apart : ∀ n l, n<l → ∀ z w, R n z → R l w → ¬ SameRow Q z w)
    (fs : Batch S) : ∃ n z, R n z ∧ ∀ t, S t → ¬ SameRow Q z t := by
  obtain ⟨U,fin,eq⟩ := fs
  have aux : ∀ N : Nat, ∃ n z, N ≤ n ∧ R n z ∧ ∀ t, U t → ¬ SameRow Q z t := by
    refine fin (fun V => ∀ N : Nat, ∃ n z, N ≤ n ∧ R n z ∧ ∀ t, V t → ¬ SameRow Q z t) ?_ ?_
    · intro N
      obtain ⟨z,h⟩ := all N
      exact ⟨N,z,Nat.le_refl N,h,fun _ ht => False.elim ht⟩
    intro V a ih N
    obtain ⟨n,z,le,rz,fresh⟩ := ih N
    rcases mi_surj_row_dec p z a with same|ne
    · obtain ⟨l,w,lt,rw,free⟩ := ih (n+1)
      refine ⟨l,w,Nat.le_trans le (Nat.le_of_lt lt),rw,?_⟩
      rintro t (ht|rfl)
      · exact free t ht
      exact fun hw => apart n l lt z w rz rw (fun i => (same i).trans (hw i).symm)
    refine ⟨n,z,le,rz,?_⟩
    rintro t (ht|rfl)
    · exact fresh t ht
    exact ne
  obtain ⟨n,z,_,h,no⟩ := aux 0
  exact ⟨n,z,h,fun t ht => no t ((eq t).mp ht)⟩

/-- Failure of commutation would make even one old cell of the
    origin row produce outputs outside any finite set of rows. -/
theorem fj_ratio_conflict (g : Expansion Q K e f o B) (s : X) (h : OrderConflict Q e f)
    (fs : Batch S) : ∃ z, K o s z ∧ ∀ t, S t → ¬ SameRow Q z t := by
  obtain ⟨x,y,a,b,xy,yx,ne⟩ := h
  have p := g.spine
  have ny : ¬ Origin Q y := by
    intro hz
    obtain rfl := p.pin hz
    have rx := (product_axes xy).1
    exact ne ((p.incidence.rays.single xy (p.times_zero_right rx)).trans
      (p.incidence.rays.single (p.times_zero_left rx) yx))
  let R := fun (n : Nat) (w : X) => K o s w ∧ w≠e ∧
    ∃ r t u v, Numeral Q e f n r ∧ Times Q e f r y t ∧
      Plus Q e f t b u ∧ Plus Q e f t a v ∧ Times Q e f w v u
  have apart : ∀ n l, n<l → ∀ z w, R n z → R l w → ¬ SameRow Q z w := by
    rintro n l lt z w ⟨_,ne',r,t,u,v,num,ry,tb,ta,zv⟩ ⟨_,_,d,i,j,k,idx,dy,ib,ia,wk⟩ same
    obtain rfl := p.axis_unique (product_axes zv).1 (product_axes wk).1 (fun h _ => same h)
    have ti := fj_ratio_injective p ne' tb ta zv ib ia wk
    exact ((Temperature.index_order p g.contact num idx).mpr lt).2
      (p.cancel_right ny (ti ▸ ry) dy)
  obtain ⟨_,z,⟨k,_⟩,out⟩ := fj_ratio_escape p R (fj_ratio_shift g s xy yx ne) apart fs
  exact ⟨z,k,out⟩

/-- Any finite cover of one such cell up to equality of rows
    forces full scalar commutativity. -/
theorem fj_ratio_abelian (g : Expansion Q K e f o B) (s : X) (fs : Batch S)
    (cover : ∀ z, K o s z → ∃ t, S t ∧ SameRow Q z t) : Abelian Q e f := by
  apply (no_order_conflict g.spine).mp
  intro h
  obtain ⟨z,k,out⟩ := fj_ratio_conflict g s h fs
  obtain ⟨t,st,same⟩ := cover z k
  exact out t st same

#print axioms fj_ratio_escape
#print axioms fj_ratio_conflict
#print axioms fj_ratio_abelian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

