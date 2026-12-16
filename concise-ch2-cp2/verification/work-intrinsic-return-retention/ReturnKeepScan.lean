import ReturnShiftSelection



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


variable {L A B : X → X → X → Prop}

/-- Label transport already preserves the symmetrized link relation.
    Every point visited in a scan is therefore normal. -/
theorem kp_normal (p : Spine (Links K) e f o) (a : Anchor (Links K) e)
    (visit : LabelOrbit K e x) : Normal (Links K) x := by
  obtain ⟨_,m,ex⟩ := visit
  exact normal_image (Transport.links m) ex (normal_axes p a).1

/-- A completed scan has zero, one, or two observations. In the
    two-observation case the first observation left a real motion
    available, witnessed by the reversal at the second point. -/
theorem kp_cases (p : Spine (Links K) e f o) (a : Anchor (Links K) e)
    (w : Trial K e f o) (g : JointStop K e f o t) :
    (t=e ∧ Still (Links K) (Transport K)) ∨
    (Plus (Links K) e f e e t ∧ ∃ x, LabelOrbit K e x ∧
      Still (Links K) (Remain (Links K) (Transport K) x)) ∨
    (Exhaustion (Links K) e f o t ∧ ∃ x, LabelOrbit K e x ∧
      ¬ Still (Links K) (Remain (Links K) (Transport K) x)) := by
  obtain ⟨u,F,x,scan,done,row⟩ := (joint_stop p w a t).mp g
  have ue : u=e := p.axis (.inl rfl) row
  subst u
  have fixed : Still (Links K) F := fun _ m _ _ d => (done _ m _ _ d).1
  let P := fun (H : (X → X → Prop) → Prop) (k b : X) =>
    (k=o ∧ b=t ∧ H=Transport K) ∨
    (LabelOrbit K e k ∧ BackProjection (Links K) e f o o k t b ∧
      H=Remain (Links K) (Transport K) k) ∨
    (Still (Links K) H ∧ (b=e → Exhaustion (Links K) e f o t) ∧
      ∃ y, LabelOrbit K e y ∧ ¬ Still (Links K) (Remain (Links K) (Transport K) y))
  have cases' : P F x e := by
    apply scan P (.inl ⟨rfl,rfl,rfl⟩)
    intro H k b y v prev visit turn move
    have ny := kp_normal p a visit
    have live := normal_live p ny
    rcases prev with ⟨rfl,rfl,rfl⟩ | ⟨old,first,rfl⟩ | ⟨still,_⟩
    · exact .inr (.inl ⟨visit,move,rfl⟩)
    · have nk := kp_normal p a old
      have lk := normal_live p nk
      have active : ¬ Still (Links K) (Remain (Links K) (Transport K) k) :=
        fun h => h.blocks p live turn
      obtain ⟨_,_,⟨_,q⟩,yz,neg⟩ := turn
      have perp := quiet_perp p lk q yz neg
      refine .inr (.inr ⟨fun _ ⟨⟨_,s⟩,d⟩ _ _ m => quiet_pair p lk live perp s d m,
        ?_,k,old,active⟩)
      intro ve
      exact (full_walk_iff p (fun _ h => normal_live p h)).mpr
        ⟨k,y,b,nk,ny,perp,first,ve ▸ move⟩
    exact (still.blocks p live turn).elim
  rcases cases' with ⟨_,et,rfl⟩ | ⟨visit,first,rfl⟩ | ⟨_,end',active⟩
  · exact .inl ⟨et.symm,fixed⟩
  · have re : Radial (Links K) e e := .inl rfl
    obtain ⟨_,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
    have step := (start_projection p a two (kp_normal p a visit)).mp first
    have eq := p.incidence.rays.single (p.unit_right two.1) step
    exact .inr (.inl ⟨eq ▸ two,x,visit,fixed⟩)
  exact .inr (.inr ⟨end' rfl,active⟩)

#print axioms kp_normal
#print axioms kp_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
