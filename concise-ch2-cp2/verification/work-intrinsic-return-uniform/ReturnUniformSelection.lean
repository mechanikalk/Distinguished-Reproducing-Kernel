import ReturnUniformDegrees
import ReturnUniformReply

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
variable {Y : Type} {R : Y → Y → Prop} {E O : Y} {N' : Y → Y → Prop}
variable {A B : Y → Y → Y → Prop}

/-- The independent test for the two powers, in terms of the actual
    answer tables. The hypotheses have no degree parameter. -/
theorem uf_powers (h : gr_return Q e o M) (r : uf_reply Q e o K L) :
    ∃ x a t d z, UnitInterior Q x ∧ UnitInterior Q a ∧ x≠o ∧
      IntrinsicSum Q x a o ∧ Projective.form Q e true x x t ∧
      K x x d ∧ L a x z ∧ Projective.times Q e d z e ∧
      ∀ m n : Nat, (Projective.power Q e t m d ∧
        ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔
        (m=3 ∧ n=3) := by
  obtain ⟨k,l⟩ := (uf_test h).mp r
  obtain ⟨x,a,t,d,z,i,j,n,s,f,u,v,w,m⟩ := uf_degrees h
  exact ⟨x,a,t,d,z,i,j,n,s,f,(k _ _ _).mpr u,(l _ _ _).mpr v,w,m⟩

/-- Existence on exactly the binary inputs passing the static test.
    Neither a choice of row representatives nor a kernel is an input. -/
theorem uf_exists : uf_datum Q ↔
    ∃ e o M K L, gr_return Q e o M ∧ uf_reply Q e o K L := by
  constructor
  · intro ok
    obtain ⟨e,o,M,h⟩ := uf_return.mp ok
    exact ⟨e,o,M,Dual Q e true,Dual Q e false,h,(uf_test h).mpr
      ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩⟩
  rintro ⟨e,o,M,_,_,h,_⟩
  exact uf_return.mpr ⟨e,o,M,h⟩

theorem uf_links (h : gr_return Q e o M) (r : uf_reply Q e o K L) :
    Equivalent Q (Links K) := by
  obtain ⟨p,c⟩ := ex_reconstruct (gr_exact.mp h)
  exact fun x y => ((ir_read p c).1 x y).trans
    (kp_link_eq ((uf_test h).mp r).1 x y).symm

/-- The exact remaining obstruction. Equivalent presentations of the
    compact answer, equivalent presentations of both answers, and a
    correspondence of incidence alone all give the same criterion. -/
theorem uf_select (h : gr_return Q e o M) (r : uf_reply Q e o K L)
    (j : gr_return R E O N') (s : uf_reply R E O A B) :
    ((∃ G, Bridge Q R G) ↔
      ∃ H : X → Y → Prop, (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧ ir_carry H K A) ∧
    ((∃ G, Bridge Q R G) ↔
      ∃ H, Bridge Q R H ∧ H e E ∧ H o O ∧ ir_carry H K A ∧ ir_carry H L B ∧
        ir_carry_ops H Q R e E ∧
        ∀ sign, ir_carry H (Projective.quadrance Q e sign) (Projective.quadrance R E sign) ∧
          ir_carry H (Projective.spread Q e sign) (Projective.spread R E sign)) := by
  obtain ⟨k,l⟩ := (uf_test h).mp r
  obtain ⟨a,b⟩ := (uf_test j).mp s
  have both : (∃ G, Bridge Q R G) ↔
      ∃ H, Bridge Q R H ∧ H e E ∧ H o O ∧ ir_carry H K A ∧ ir_carry H L B ∧
        ir_carry_ops H Q R e E ∧
        ∀ sign, ir_carry H (Projective.quadrance Q e sign) (Projective.quadrance R E sign) ∧
          ir_carry H (Projective.spread Q e sign) (Projective.spread R E sign) := by
    constructor
    · rintro ⟨G,g⟩
      obtain ⟨H,d,de,dz,ops,signs,_⟩ := gr_select h j g
      refine ⟨H,d,de,dz,?_,?_,ops,fun sign => (signs sign).2⟩
      · exact fun dx dy dw => (k _ _ _).trans
          (((signs true).1 dx dy dw).trans (a _ _ _).symm)
      exact fun dx dy dw => (l _ _ _).trans
        (((signs false).1 dx dy dw).trans (b _ _ _).symm)
    rintro ⟨H,d,_⟩
    exact ⟨H,d⟩
  refine ⟨⟨?_,?_⟩,both⟩
  · intro b
    obtain ⟨H,d,_,_,t,_⟩ := both.mp b
    exact ⟨H,d.left,d.right,t⟩
  rintro ⟨H,m,n,t⟩
  have d : Bridge (fun _ _ => True) (fun _ _ => True) H :=
    ⟨m,n,fun _ _ => Iff.rfl⟩
  exact ⟨H,m,n,fun dx dy => (uf_links h r _ _).trans
    ((ir_links_map d t dx dy).trans (uf_links j s _ _).symm)⟩

#print axioms uf_powers
#print axioms uf_exists
#print axioms uf_links
#print axioms uf_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
