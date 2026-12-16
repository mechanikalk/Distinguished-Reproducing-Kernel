import ReturnRawObservation
import ReturnEntryArithmetic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- Three repetitions of the very same first motion reach the successor
of the unit. No operations, numerical values or kernels occur here. -/
def raw_three (Q : X → X → Prop) (e : X) (N : X → X → Prop) :=
  ∃ H J x y d, pmv_pair Q H J ∧ H e x ∧ H x y ∧ H y d ∧ N e d

theorem raw_unit_product (rx : Radial Q e x) :
    ent_mul (ent_kernel Q e) e e x x :=
  ⟨e,⟨.inl rfl,ent_equiv.1 _ _⟩,⟨rx,ent_equiv.1 _ _⟩⟩

theorem raw_unit_step (h : cpx_base Q e o M) (rd : Radial Q e d) :
    N e d ↔ ent_add (ent_kernel Q e) e o N e e d := by
  have re : Radial Q e e := .inl rfl
  constructor
  · intro ed
    exact .inr ⟨e,d,⟨re,ent_equiv.1 _ _⟩,⟨rd,ent_equiv.1 _ _⟩,
      raw_unit_product re,ed,raw_unit_product rd⟩
  rintro (⟨eq,_⟩|⟨u,v,ru,rv,p,n,q⟩)
  · exact ((ent_facts h).2.1 eq).elim
  have ue := ent_times_unique h (raw_unit_product ru.1) p
  have vd := ent_times_unique h (raw_unit_product rv.1) q
  exact ue ▸ vd ▸ n

theorem raw_three_chart (h : cpx_base Q e o M) (ok : ent_datum Q)
    (s : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o N)
    (b : Bridge (ProbeHit Q D) R F) (de : F e E) (dz : F o O)
    (p : Spine R E I O) (sep : ∀ u v, SameRow R u v → u=v) :
    raw_three Q e N ↔ cb_cube R E I := by
  have re : Radial Q e e := .inl rfl
  have twice {d : X} {u : Y} (rd : Radial Q e d) (du : F d u) :
      N e d ↔ Plus R E I E E u :=
    (raw_unit_step h rd).trans (ent_plus h ok s g b de dz p sep re re rd de de du)
  constructor
  · rintro ⟨H,J,x,y,d,v,ex,xy,yd,ed⟩
    have m := (cpx_pairs h).1 H J v
    obtain ⟨j,je⟩ := m.2.1.2.1 e
    have rx := ent_radial h m ex re
    have ry := ent_radial h m xy rx
    have rd := ent_radial h m yd ry
    obtain ⟨x',dx⟩ := b.left x
    obtain ⟨y',dy⟩ := b.left y
    obtain ⟨d',dd⟩ := b.left d
    have sq := (ent_times h ok s g b de dz p sep rx rx ry dx dx dy).mp
      (ent_action h ok m ex je xy rx).2
    have prod := (ent_times h ok s g b de dz p sep rx ry rd dx dy dd).mp
      (ent_action h ok m ex je yd ry).2
    exact ⟨x',y',d',sq,p.associate sq sq prod,(twice rd dd).mp ed⟩
  rintro ⟨x',y',d',sq,cu,two⟩
  obtain ⟨x,dx,_,rx'⟩ := b.flip.ray de (product_axes sq).1
  obtain ⟨y,dy,_,ry'⟩ := b.flip.ray de (product_axis sq)
  obtain ⟨d,dd,_,rd'⟩ := b.flip.ray de (product_axis cu)
  have rx := (lm_twist_ray h.1 s).mp rx'
  have ry := (lm_twist_ray h.1 s).mp ry'
  have rd := (lm_twist_ray h.1 s).mp rd'
  have first := (ent_times h ok s g b de dz p sep rx rx ry dx dx dy).mpr sq
  obtain ⟨w,pow⟩ := p.product (product_axes sq).1 (product_axis sq)
  have last := (ent_times h ok s g b de dz p sep rx ry rd dx dy dd).mpr
    ((p.mul_assoc sq sq cu pow).symm ▸ pow)
  rcases (ent_facts h).2.2.1 x rx with rfl|⟨⟨H,J,m,ex⟩,_⟩
  · have eq := sep _ _ (b.same_row dx dz)
    subst x'
    have eq := p.incidence.rays.single cu (p.times_zero_right (product_axes cu).1)
    subst d'
    exact (p.not_two ⟨_,p.origin,two⟩).elim
  obtain ⟨j,je⟩ := m.2.1.2.1 e
  obtain ⟨u,xu⟩ := m.1.1 x
  obtain ⟨v,yv⟩ := m.1.1 y
  have uy := ent_times_unique h (ent_action h ok m ex je xu rx).2 first
  have vd := ent_times_unique h (ent_action h ok m ex je yv ry).2 last
  exact ⟨H,J,x,y,d,pmv_of m,ex,uy ▸ xu,vd ▸ yv,(twice rd dd).mpr two⟩

variable {L : X → X → X → Prop}

/-- The doubled-unit observation agrees with its chart expression
without any field or specification of the point labels. -/
theorem raw_chart_target (h : rf_solution Q e K L)
    (b : Bridge (Links K) R F) (de : F e E)
    (p : Spine R E I O) (sep : ∀ u v, SameRow R u v → u=v) :
    cb_target K e ↔ cb_cube R E I := by
  have j := (rf_again h).1
  have k := (sgl_equation.mp j).2.1
  have l : DistinctAxis R E := fun _ a => sep _ _ a
  have add : ir_carry F (Projective.plus (Links K) e) (Projective.plus R E) :=
    (ir_carry_operations j.1 l b de).1
  have pair : ir_carry F (Dual (Links K) e true) (Dual R E true) :=
    ir_carry_dual j.1 l b de true
  have both : cb_target K e ↔
      ∃ x y d, Projective.plus R E E E d ∧ Dual R E true x y d := by
    refine ir_carry_exists b fun dx => ir_carry_exists b fun dy => ir_carry_exists b fun dd => ?_
    exact and_congr (add de de dd) ((k _ _ _).trans (pair dx dy dd))
  apply both.trans
  constructor
  · rintro ⟨x,y,d,sum,kxy⟩
    obtain ⟨z,v,sq,cu⟩ := (cb_range p d).mp ⟨x,y,kxy⟩
    exact ⟨z,v,d,sq,cu,(p.incidence.projective_plus p.moves _ _ _).mp sum⟩
  rintro ⟨x,y,d,sq,cu,sum⟩
  obtain ⟨u,v,kxy⟩ := (cb_range p d).mpr ⟨x,y,sq,cu⟩
  exact ⟨u,v,d,(p.incidence.projective_plus p.moves _ _ _).mpr sum,kxy⟩

/-- At any admissible marks test the same motion three times. The
reference self-contact tells whether to reverse the input to the step.
No reference consistency convention or arithmetic field is supplied. -/
theorem raw_three_at (h : Concise.ContactInput.datum Q) (fr : sgl_frame Q e o M) :
    raw_double Q ↔
      ((¬ Q e e ∧ raw_three Q e M) ∨
       (Q e e ∧ raw_three Q e (Chain (po_neg Q o) M))) := by
  have v := sgl_literal.mp h
  have sol : rf_solution Q e (Dual Q e true) (Dual Q e false) :=
    sgl_equation.mpr ⟨⟨v,o,M,fr⟩,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  have marked := ent_marked.mp (sgl_exact.mp fr)
  have cf := oc_forward (cpx_marked.mp marked)
  obtain ⟨D,N,s,g,side,_⟩ := cf_normalize cf (cf_equation.mp sol).1.1
  have co : co_test Q e o D N := ⟨cf.1,s,mt_equivalent.mp (uc_equivalent.mp g)⟩
  have eq := (lm_output (er_marked.mp ⟨N,co_marked.mp co⟩) sol).1
  obtain ⟨Y,R,F,E,I,O,b,sep,_,de,dz,p,_⟩ := uc_plane g.1
  have c : Bridge (Links (Dual Q e true)) R F :=
    ⟨b.left,b.right,fun dx dy => (eq _ _).symm.trans (b.edge dx dy)⟩
  have test := (raw_double_at sol).trans
    ((raw_chart_target sol c de p sep).trans
      (raw_three_chart marked.1 (sgl_iff.mp v) s g.1 b de dz p sep).symm)
  rcases side with ⟨clean,_,rfl⟩|⟨loop,_,rfl⟩
  · exact test.trans ⟨fun u => .inl ⟨clean _,u⟩,
      fun u => (u.resolve_right (fun w => clean _ w.1)).2⟩
  exact test.trans ⟨fun u => .inr ⟨loop,u⟩,
    fun u => (u.resolve_left (fun w => w.1 loop)).2⟩

theorem raw_three_compact (h : Concise.ContactInput.datum Q) (fr : sgl_frame Q e o M)
    (clean : ¬ Q e e) : raw_double Q ↔ raw_three Q e M :=
  (raw_three_at h fr).trans ⟨fun u => (u.resolve_right (fun w => clean w.1)).2,
    fun u => .inl ⟨clean,u⟩⟩

#print axioms raw_three
#print axioms raw_unit_product
#print axioms raw_unit_step
#print axioms raw_three_chart
#print axioms raw_chart_target
#print axioms raw_three_at
#print axioms raw_three_compact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
