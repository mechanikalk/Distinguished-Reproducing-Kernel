import ReturnGeneratedCone
import ReturnGeneratedQuadratic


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}


open Concise.FieldModel
variable {G H : Type} [Base G] [Base H]
variable {P : G → X → Prop} {a₁ a₂ a₃ : G}
open Concise.FieldModel.Ordered

/-- Choose a nonnegative root by a proposition. No root selector is supplied. -/
theorem ge_root (h : rf_law Q e o) (s : Start Q e f o) (p : SquareValue Q e f a) :
    ∃ r, SquareValue Q e f r ∧ Times Q e f r r a := by
  have g := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  obtain ⟨y,yy⟩ := (ev_square_iff g ab).mp (rf_forward h).2 a (norm_square_fixed g p).1
  rcases cb_sign h s (sy_fixed g ab p yy) with q|⟨r,neg,q⟩
  · exact ⟨_,q,yy⟩
  exact ⟨_,q,cx_negative_mul g neg neg yy⟩

/-- The cone used to build each quadratic stage agrees with the
    geometric sign test after adjoining the nonnegative root. -/
theorem ge_ext_pos (h : rf_law Q e o) (s : Start Q e f o)
    (t : Total G) (D : Rad G) {T : Ext t D → X → Prop}
    (m : ge_map Q e f o T)
    (old : ∀ a, Base.pos a → ge_cone Q e f T ((emb t D).send a))
    (root : ge_cone Q e f T (Ext.mk Base.zero Base.one)) :
    ge_ordered Q e f o T := by
  refine ⟨m,?_⟩
  intro z x zx p
  let i := emb t D
  let r := (Ext.mk Base.zero Base.one : Ext t D)
  let u := i.send z.re
  let v := r*i.send z.im
  have split : z = u+v := by
    apply Concise.FieldModel.Ordered.coordinates
    · change z.re = z.re + (Base.zero*z.im + D.d*(Base.one*Base.zero))
      rw [Base.zero_mul,Base.mul_zero,Base.mul_zero,Base.add0,Base.add0]
    change z.im = Base.zero + (Base.zero*Base.zero + Base.one*z.im)
    rw [Base.zero_mul,Base.one_mul,Base.zero_add,Base.zero_add]
  have eq : i.send (Quadratic.norm D.d z.re z.im) = u*u + -(v*v) := by
    have rr : r*r = i.send D.d := adjoined t D
    unfold Quadratic.norm u v
    rw [i.add,i.neg,i.mul,i.mul,i.mul,← rr]
    bring_nf
  have pos : ge_cone Q e f T z := by
    change Cone D z.re z.im at p
    rw [split]
    rcases p with ⟨a,b⟩|⟨a,b⟩
    · apply ge_dominates h s m (old _ a)
      rw [← eq]
      exact old _ b
    rw [Base.addC u v]
    apply ge_dominates h s m (ge_mul_pos s m root (old _ a))
    have back : i.send (-(Quadratic.norm D.d z.re z.im)) = v*v + -(u*u) := by
      rw [i.neg,eq]
      bring_nf
    rw [← back]
    exact old _ b
  obtain ⟨y,zy,py⟩ := pos
  exact (ge_single m zy zx) ▸ py

theorem ge_step (h : rf_law Q e o) (s : Start Q e f o) (t : Total G) (D : Rad G)
    (m : ge_ordered Q e f o P) : ∃ T : Ext t D → X → Prop, ge_ordered Q e f o T := by
  obtain ⟨a,da⟩ := m.1.1 D.d
  obtain ⟨r,p,rr⟩ := ge_root h s (m.2 da D.nd)
  obtain ⟨T,k,tr,b⟩ := ge_quadratic s m.1 t D da rr (norm_square_fixed s.1.spine p)
  refine ⟨T,ge_ext_pos h s t D k ?_ ⟨r,tr,p⟩⟩
  intro a ha
  obtain ⟨x,i⟩ := m.1.1 a
  exact ⟨x,b _ _ i,m.2 i ha⟩

#print axioms ge_root
#print axioms ge_ext_pos
#print axioms ge_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
