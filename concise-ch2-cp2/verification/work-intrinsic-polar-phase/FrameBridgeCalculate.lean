import GlueModels

/-! Push incidence probes and dilations between point types, allowing multiple representatives of a row.
    Cross-type version of NativeStateSymmetryCalculate. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameBridge
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial)

variable {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop}
variable {e f o x y z : X} {g i j u v w : Y}
variable {T : X → X → Prop} {A : X → X → X → Prop}

theorem xfer_push_probe (d : Bridge Q P D) (h : ProbeSum Q A) :
    ProbeSum P (fun u v w => ∃ x y z, D x u ∧ D y v ∧ D z w ∧ A x y z) := by
  constructor
  · intro u v
    obtain ⟨x,dx⟩ := d.right u
    obtain ⟨y,dy⟩ := d.right v
    obtain ⟨z,k⟩ := h.total x y
    obtain ⟨w,dz⟩ := d.left z
    exact ⟨w,x,y,z,dx,dy,dz,k⟩
  · intro a ha u
    obtain ⟨o,m⟩ := d.right a
    obtain ⟨x,k⟩ := d.right u
    obtain ⟨l,r⟩ := h.zero ((d.origin m).mpr ha) x
    exact ⟨⟨o,x,x,m,k,k,l⟩,x,o,x,k,m,k,r⟩
  · rintro k _ _ _ _ _ _ nk s t ⟨_,_,_,dx,dy,dz,l⟩ ⟨_,_,_,du,dv,dw,r⟩
    obtain ⟨_,a⟩ := d.right k
    exact d.same a dz dw (h.compatible (fun ho => nk ((d.origin a).mp ho))
      (d.flip.same a dx du s) (d.flip.same a dy dv t) l r)

theorem xfer_push_sum (d : Bridge Q P D) (dx : D x u) (dy : D y v) (dz : D z w)
    (h : IntrinsicSum Q x y z) : IntrinsicSum P u v w := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,xfer_push_probe d a,x,y,z,dx,dy,dz,b⟩

theorem xfer_push_dilation (d : Bridge Q P D) (h : Dilation Q T) :
    Dilation P (fun u v => Radial P u v ∧ ∃ x y, D x u ∧ D y v ∧ T x y) := by
  constructor
  · intro u
    obtain ⟨x,dx⟩ := d.right u
    obtain ⟨y,c⟩ := h.total x
    obtain ⟨v,dy⟩ := d.ray dx (h.ray c)
    exact ⟨v,dy.2.2,x,y,dx,dy.1,c⟩
  · exact fun h => h.1
  · rintro k _ _ _ _ nk s ⟨_,_,_,dx,du,l⟩ ⟨_,_,_,dy,dv,r⟩
    obtain ⟨_,a⟩ := d.right k
    exact d.same a du dv (h.compatible (fun ho => nk ((d.origin a).mp ho))
      (d.flip.same a dx dy s) l r)

theorem xfer_push_radial (s : Spine P g i j) (d : Bridge Q P D) (m : D e g) (dx : D x u)
    (r : Radial Q e x) : Radial P g u := by
  obtain ⟨_,v⟩ := d.ray m r
  exact (s.axis v.2.2 (d.same_row dx v.1)).symm ▸ v.2.2

theorem xfer_push_times (s : Spine P g i j) (d : Bridge Q P D) (m : D e g)
    (dx : D x u) (dy : D y v) (dz : D z w) (h : Projective.times Q e x y z) :
    Projective.times P g u v w := by
  obtain ⟨rx,ry,rz,_,t,a,b⟩ := h
  have ru := xfer_push_radial s d m dx rx
  have rw := xfer_push_radial s d m dz rz
  obtain ⟨_,r⟩ := d.ray dy (t.ray b)
  have vw : Radial P v w := s.axis rw (d.same_row r.1 dz) ▸ r.2.2
  exact ⟨ru,xfer_push_radial s d m dy ry,rw,_,xfer_push_dilation d t,
    ⟨ru,e,x,m,dx,a⟩,vw,y,z,dy,dz,b⟩

theorem xfer_push_scale (s : Spine P g i j) (d : Bridge Q P D) (m : D e g)
    (dx : D x u) (dy : D y v) (dz : D z w) (h : ProjectiveScale Q e x y z) :
    ProjectiveScale P g u v w := by
  obtain ⟨rx,_,b,t,a,c,row⟩ := h
  have ru := xfer_push_radial s d m dx rx
  obtain ⟨l,r⟩ := d.ray dy (t.ray c)
  refine ⟨ru,_,l,xfer_push_dilation d t,⟨ru,e,x,m,dx,a⟩,⟨r.2.2,y,b,dy,r.1,c⟩,?_⟩
  intro k
  obtain ⟨h,dh⟩ := d.right k
  exact (d.edge r.1 dh).symm.trans ((row h).trans (d.edge dz dh))

variable (p : Spine Q e f o) (s : Spine P g i j) (d : Bridge Q P D) (m : D e g)
include p s d m

theorem xfer_radial (dx : D x u) : Radial Q e x ↔ Radial P g u :=
  ⟨xfer_push_radial s d m dx,xfer_push_radial p d.flip m dx⟩

theorem xfer_plus :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (Projective.plus Q e x y z ↔ Projective.plus P g u v w) := by
  intro _ _ _ _ _ _ a b c
  exact and_congr (xfer_radial p s d m a) (and_congr (xfer_radial p s d m b)
    (and_congr (xfer_radial p s d m c) ⟨xfer_push_sum d a b c,xfer_push_sum d.flip a b c⟩))

theorem xfer_times :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (Projective.times Q e x y z ↔ Projective.times P g u v w) :=
  fun a b c => ⟨xfer_push_times s d m a b c,xfer_push_times p d.flip m a b c⟩

theorem xfer_scale :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (ProjectiveScale Q e x y z ↔ ProjectiveScale P g u v w) :=
  fun a b c => ⟨xfer_push_scale s d m a b c,xfer_push_scale p d.flip m a b c⟩

theorem xfer_pairing :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (Projective.pairing Q e x y z ↔ Projective.pairing P g u v w) := by
  intro _ _ _ _ _ _ a b c
  refine and_congr (xfer_radial p s d m c) ⟨?_,?_⟩
  · intro h t r k
    obtain ⟨_,dt⟩ := d.right t
    obtain ⟨_,dr⟩ := d.right r
    exact (d.edge c dt).symm.trans
      ((h _ _ ((xfer_scale p s d m dt b dr).mpr k)).trans (d.edge a dr))
  · intro h t r k
    obtain ⟨_,dt⟩ := d.left t
    obtain ⟨_,dr⟩ := d.left r
    exact (d.edge c dt).trans
      ((h _ _ ((xfer_scale p s d m dt b dr).mp k)).trans (d.edge a dr).symm)

#print axioms xfer_push_probe
#print axioms xfer_push_sum
#print axioms xfer_push_dilation
#print axioms xfer_push_radial
#print axioms xfer_push_times
#print axioms xfer_push_scale
#print axioms xfer_radial
#print axioms xfer_plus
#print axioms xfer_times
#print axioms xfer_scale
#print axioms xfer_pairing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameBridge
