import ReturnArithmeticDecode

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- Check both responses on one decoded relation with the same witnesses. -/
def au_fixed (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  ∃ o f M D P, rw_marked Q e o f M D P ∧
    (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
    (∀ x y z, L x y z ↔ ac_partner Q e o x y z)

/-- Q is used only to identify which face supplied the input. -/
def au_solution (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  (Equivalent Q (Links K) ∧ au_fixed (Links K) e K L) ∨
  (Equivalent Q (Links L) ∧ au_fixed (Links L) e K L)

theorem au_transfer (d : Equivalent Q N) (s : au_fixed Q e K L) : au_fixed N e K L := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := s
  exact ⟨o,f,M,D,P,au_marked d w,fun x y z =>
    (k x y z).trans ⟨au_compact d,au_compact d.reverse⟩,fun x y z =>
    (l x y z).trans ⟨au_partner d,au_partner d.reverse⟩⟩

theorem au_edges (p : ∀ x y z, K x y z ↔ L x y z) (h : KernelEdges K x y) :
    KernelEdges L x y := by
  obtain ⟨a,b,t,u⟩ := h
  exact ⟨a,b,(p _ _ _).mp t,fun c => (p _ _ _).mp (u c)⟩

theorem au_links (p : ∀ x y z, K x y z ↔ L x y z) : Equivalent (Links K) (Links L) :=
  fun _ _ => ⟨fun h => h.imp (au_edges p) (au_edges p),fun h =>
    h.imp (au_edges (fun x y z => (p x y z).symm)) (au_edges (fun x y z => (p x y z).symm))⟩

theorem au_pair (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (Equivalent Q (Links K) ∧ Equivalent (po_flip Q o) (Links L)) ∨
    (Equivalent Q (Links L) ∧ Equivalent (po_flip Q o) (Links K)) := by
  rcases rt_decide w with loop|off
  · obtain ⟨a,b⟩ := (ac_links w).1 loop
    exact .inr ⟨fun x y => (a x y).trans ((au_links l) x y).symm,
      fun x y => (b x y).trans ((au_links k) x y).symm⟩
  obtain ⟨a,b⟩ := (ac_links w).2 off
  exact .inl ⟨fun x y => (a x y).trans ((au_links k) x y).symm,
    fun x y => (b x y).trans ((au_links l) x y).symm⟩

theorem au_criterion : au_solution Q e K L ↔ au_fixed Q e K L := by
  constructor
  · rintro (⟨d,h⟩|⟨d,h⟩)
    · exact au_transfer d.reverse h
    exact au_transfer d.reverse h
  intro h
  obtain ⟨o,f,M,D,P,w,k,l⟩ := h
  rcases au_pair w k l with ⟨d,_⟩|⟨d,_⟩
  · exact .inl ⟨d,au_transfer d ⟨o,f,M,D,P,w,k,l⟩⟩
  exact .inr ⟨d,au_transfer d ⟨o,f,M,D,P,w,k,l⟩⟩

theorem au_build (w : rw_marked Q e o f M D P) :
    au_solution Q e (ac_compact Q e o) (ac_partner Q e o) :=
  au_criterion.mpr ⟨o,f,M,D,P,w,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem au_iff : Concise.ContactInput.rows Q ↔ ∃ e K L, au_solution Q e K L := by
  constructor
  · intro h
    obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
    exact ⟨e,_,_,au_build w⟩
  rintro ⟨e,K,L,h⟩
  obtain ⟨o,f,M,D,P,w,_⟩ := au_criterion.mp h
  exact rw_literal.mpr ⟨e,o,f,M,D,P,w⟩

theorem au_ready (s : au_solution Q e K L) :
    pure_record_ready K e ∧ pure_record_ready L e := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp s
  have z := ra_origin w
  have v : Origin (po_flip Q o) o := fun _ ⟨_,_,h⟩ => z _ h
  have a : Origin (Links K) o ∧ Origin (Links L) o := by
    rcases au_pair w k l with ⟨r,t⟩|⟨r,t⟩
    · exact ⟨(r.origin _).mp z,(t.origin _).mp v⟩
    exact ⟨(t.origin _).mp v,(r.origin _).mp z⟩
  obtain ⟨⟨u,p,_⟩,⟨b,j,_⟩⟩ := ac_total w e e
  exact ⟨⟨o,a.1,fun y => (k _ _ _).mpr (ac_unit w (ap_zero w y)).1,u,(k _ _ _).mpr p⟩,
    ⟨o,a.2,fun y => (l _ _ _).mpr (ac_unit w (ap_zero w y)).2,b,(l _ _ _).mpr j⟩⟩

#print axioms au_fixed
#print axioms au_solution
#print axioms au_transfer
#print axioms au_edges
#print axioms au_links
#print axioms au_pair
#print axioms au_criterion
#print axioms au_build
#print axioms au_iff
#print axioms au_ready
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
