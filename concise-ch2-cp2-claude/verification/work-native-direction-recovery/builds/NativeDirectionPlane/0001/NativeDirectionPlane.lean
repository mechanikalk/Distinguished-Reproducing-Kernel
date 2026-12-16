import NativeDirectionPanel

/-! An unmarked mirror and incidence correspondences suffice for the
projective part. Only the fibre at the chosen image must separate points
which can be proved distinct. No imaginary unit is specified here. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

theorem thin (p : ReciprocalPanel Q e f i) : Thin Q := by
  intro x y same
  obtain ⟨_,m,r,t⟩ := p.toPanel
  obtain ⟨_,_,gx⟩ := m.grid.cover x
  obtain ⟨_,_,gy⟩ := m.grid.cover y
  obtain ⟨rfl,rfl⟩ := (m.row_labels r t p.no_box gx gy).mp same
  exact m.grid_not_distinct r t p.no_box gx gy

theorem mobile_iff :
    Mobile Q e f i ↔ Geometric Q e f i ∧ Basis.Centered Q e := by
  refine ⟨fun h => ⟨geometric_iff.mpr h.panel,(transitive_iff h.panel).mp h.directions⟩,?_⟩
  rintro ⟨g,c⟩
  have p := geometric_iff.mp g
  exact ⟨g.tests,g.motion,g.reflection,centered_motion p c,thin p⟩

theorem Mobile.transfer (h : Mobile Q e f i) (s : Equivalent Q P) : Mobile P e f i := by
  obtain ⟨g,c⟩ := mobile_iff.mp h
  have gp := s.geometric g
  exact mobile_iff.mpr ⟨gp,(all_iff (geometric_iff.mp gp)).mp
    (all_transfer s ((all_iff h.panel).mpr c))⟩

def Homogeneous (Q : X → X → Prop) (e : X) :=
  ∀ x, ∃ S y, Bridge Q Q S ∧ S x y ∧ Radial Q e y ∧ ∀ z, S z y → ¬ x≠z

theorem Homogeneous.transitive (h : Homogeneous Q e) : Transitive Q e := by
  intro x
  obtain ⟨S,y,g,s,r,_⟩ := h x
  exact ⟨S,y,g,s,r⟩

theorem Homogeneous.thin (h : Homogeneous Q e) (tests : Seed.Incidence Q e f)
    (motion : Movements Q e) : Thin Q := by
  intro x y same
  obtain ⟨S,u,g,sx,ru,back⟩ := h x
  obtain ⟨v,sy⟩ := g.left y
  have eq : SameRow Q u v := by
    intro w
    obtain ⟨t,st⟩ := g.right w
    exact (g.edge sx st).symm.trans ((same t).trans (g.edge sy st))
  obtain ⟨o,ho⟩ := tests.origin
  obtain ⟨_,_,gy⟩ := tests.cover v
  obtain ⟨rfl,rfl⟩ := tests.coords motion (tests.axis ho ru) gy eq
  exact back y ((tests.strip _ _ _ ho gy) ▸ sy)

theorem Mobile.homogeneous (h : Mobile Q e f i) : Homogeneous Q e := by
  intro x
  obtain ⟨S,y,g,s,r⟩ := h.directions x
  exact ⟨S,y,g,s,r,fun _ k => h.thin (g.flip.same_row s k)⟩

def MirrorAt (Q : X → X → Prop) (e f : X) :=
  ∃ r : Relabel Q Q, r.send e=e ∧ r.send f=f ∧
    ∀ x w, Radial Q e x → Radial Q e w →
      (Q w x ↔ ∃ c, Times Q e f w (r.send x) c ∧ Opposite Q e f e c)

structure PlaneData (Q : X → X → Prop) (e f : X) : Prop where
  tests : Seed.Incidence Q e f
  motion : Movements Q e
  mirror : MirrorAt Q e f
  directions : Homogeneous Q e

theorem PlaneData.mobile (d : PlaneData Q e f) (ho : Origin Q o) : Mobile Q e f o := by
  obtain ⟨r,re,rf,h⟩ := d.mirror
  have g := moves d.tests d.motion
  have eq := g.zero_unique ((r.origin o).mp ho) ho
  refine ⟨d.tests,d.motion,⟨r,re,rf,⟨o,ho,?_⟩,h⟩,d.directions.transitive,
    d.directions.thin d.tests d.motion⟩
  rw [eq]
  exact g.plus_zero (zero_axis ho) ho

theorem Mobile.plane (m : Mobile Q e f i) : PlaneData Q e f := by
  obtain ⟨r,re,rf,_,test⟩ := m.reflection
  exact ⟨m.tests,m.motion,⟨r,re,rf,test⟩,m.homogeneous⟩

theorem plane_iff : PlaneData Q e f ↔ ∃ i, Mobile Q e f i := by
  refine ⟨fun d => ?_,fun ⟨_,m⟩ => m.plane⟩
  obtain ⟨o,ho⟩ := d.tests.origin
  exact ⟨o,d.mobile ho⟩

theorem Mobile.bootstrap (m : Mobile Q e f i) : Basis.Bootstrap Q e f :=
  Basis.bootstrap (mobile_iff.mp m).1 (mobile_iff.mp m).2

theorem PlaneData.bootstrap (d : PlaneData Q e f) : Basis.Bootstrap Q e f := by
  obtain ⟨_,m⟩ := plane_iff.mp d
  exact m.bootstrap

#print axioms mobile_iff
#print axioms Mobile.transfer
#print axioms plane_iff
#print axioms PlaneData.bootstrap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
