import ReturnNormAxisBase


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

variable {A : (X → X → Prop) → (X → X → Prop) → Prop} {S : X → Prop}
variable {T P R : X → X → Prop}

/-- A paired action that fixes one row with any incident edge fixes
    every row. The row need not be on the reference axis. -/
theorem nr_axis_fixed (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A)
    (m : sc_pair Q M N) (xu : M x u) (same : SameRow Q x u) (xw : Q x w)
    (yz : M y z) : SameRow Q y z := by
  obtain ⟨axes,pin,out,quiet⟩ := nr_axis_basic sym neq shift test
  obtain ⟨a,ea⟩ := m.1.1 e
  rcases ge_spread sym m ea with row|sep
  · exact ge_fixed_base sym axes pin out m ea row yz
  have rx : Radial Q e x := by
    rcases sep x u xu same with eq|h
    · exact .inl eq.symm
    exact .inr fun ⟨t,et,xt⟩ => h ⟨t,xt,et⟩
  rcases axes x rx with xo|⟨_,_,p,ex⟩
  · subst x
    have n := sc_swap sym m
    obtain ⟨v,wv⟩ := n.1.1 w
    obtain ⟨b,eb⟩ := n.1.1 e
    have fixw := ge_next sym m xu same wv xw
    rcases ge_spread sym n eb with row|off
    · intro j
      obtain ⟨k,jk⟩ := n.1.1 j
      have copy := ge_fixed_base sym axes pin out n eb row jk
      exact (m.2.2 yz jk).trans ⟨fun v => sym _ _ ((copy z).mpr (sym _ _ v)),
        fun v => sym _ _ ((copy z).mp (sym _ _ v))⟩
    apply False.elim
    apply quiet w _ xw
    rcases off w v wv fixw with eq|h
    · exact .inl eq.symm
    exact .inr fun ⟨t,et,wt⟩ => h ⟨t,wt,et⟩
  obtain ⟨b,by'⟩ := p.1.2.1 y
  exact ge_determined sym axes pin out p (sc_join p m) ex ⟨x,ex,xu⟩ same by' ⟨y,by',yz⟩

/-- A crossing at an arbitrary edge determines the chosen motion
    against the conjugate motion. -/
theorem nr_axis_seed (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A)
    (d : ∀ {x y u v}, D x u → T y v → (Q x y ↔ Q u v))
    (right : ∀ y, ∃ x, T x y)
    (cross : nr_axis_cross Q A D T) (sel : A M N) (m : sc_pair Q M N)
    (p : sc_pair Q (ir_push (Reverse D) M) (ir_push (Reverse T) N))
    (xy : M x y) (xz : ir_push (Reverse D) M x z) : SameRow Q y z := by
  obtain ⟨a,b,c,h,w,t,ab,ac,ch,bw,wt,ht⟩ := cross M N sel
  obtain ⟨j,jt⟩ := right t
  obtain ⟨k,ak⟩ := p.1.1 a
  have bj : ir_push (Reverse T) N b j := ⟨w,t,bw,jt,wt⟩
  have row := ge_touch (ge_same_direction m p ac ak)
    ((d ch jt).mpr ht) ((p.2.2 ak bj).mp ab)
  obtain ⟨u,uk⟩ := m.1.2.1 k
  obtain ⟨v,vz⟩ := m.1.2.1 z
  have f := nr_axis_fixed sym neq shift test (sc_join p (rb_shift_back m))
    (x:=a) (u:=u) ⟨k,ak,uk⟩ ((ge_rows m ac uk).mpr row) ab
    (show Chain (ir_push (Reverse D) M) (fun a b => M b a) x v from ⟨z,xz,vz⟩)
  exact (ge_rows m xy vz).mp f

#print axioms nr_axis_fixed
#print axioms nr_axis_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
