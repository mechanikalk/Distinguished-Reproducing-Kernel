import NativeStateSymmetryBase

/-! Push probe sums along a correspondence and restrict the image of a
dilation to the ray of each input. Duplicate representatives are allowed.
Only on the distinguished axis do we identify them by equality. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial)
variable {X : Type} {Q P D T : X → X → Prop} {A : X → X → X → Prop}
variable {e f o g i j x y z u v w : X}

theorem push_probe (d : Bridge Q P D) (h : ProbeSum Q A) :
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

theorem push_sum (d : Bridge Q P D) (dx : D x u) (dy : D y v) (dz : D z w)
    (h : IntrinsicSum Q x y z) : IntrinsicSum P u v w := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,push_probe d a,x,y,z,dx,dy,dz,b⟩

theorem push_dilation (d : Bridge Q P D) (h : Dilation Q T) :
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

theorem push_radial (s : Spine P g i j) (d : Bridge Q P D) (m : D e g) (dx : D x u)
    (r : Radial Q e x) : Radial P g u := by
  obtain ⟨_,v⟩ := d.ray m r
  exact (s.axis v.2.2 (d.same_row dx v.1)).symm ▸ v.2.2

theorem push_times (s : Spine P g i j) (d : Bridge Q P D) (m : D e g)
    (dx : D x u) (dy : D y v) (dz : D z w) (h : Projective.times Q e x y z) :
    Projective.times P g u v w := by
  obtain ⟨rx,ry,rz,_,t,a,b⟩ := h
  have ru := push_radial s d m dx rx
  have rw := push_radial s d m dz rz
  obtain ⟨_,r⟩ := d.ray dy (t.ray b)
  have vw : Radial P v w := s.axis rw (d.same_row r.1 dz) ▸ r.2.2
  exact ⟨ru,push_radial s d m dy ry,rw,_,push_dilation d t,
    ⟨ru,e,x,m,dx,a⟩,vw,y,z,dy,dz,b⟩

theorem push_scale (s : Spine P g i j) (d : Bridge Q P D) (m : D e g)
    (dx : D x u) (dy : D y v) (dz : D z w) (h : ProjectiveScale Q e x y z) :
    ProjectiveScale P g u v w := by
  obtain ⟨rx,_,b,t,a,c,row⟩ := h
  have ru := push_radial s d m dx rx
  obtain ⟨l,r⟩ := d.ray dy (t.ray c)
  refine ⟨ru,_,l,push_dilation d t,⟨ru,e,x,m,dx,a⟩,⟨r.2.2,y,b,dy,r.1,c⟩,?_⟩
  intro k
  obtain ⟨h,dh⟩ := d.right k
  exact (d.edge r.1 dh).symm.trans ((row h).trans (d.edge dz dh))

variable (p : Spine Q e f o) (s : Spine P g i j) (d : Bridge Q P D) (m : D e g)
include p s d m

theorem carry_radial (dx : D x u) : Radial Q e x ↔ Radial P g u :=
  ⟨push_radial s d m dx,push_radial p d.flip m dx⟩

theorem carry_plus : Carries D (Projective.plus Q e) (Projective.plus P g) := by
  intro _ _ _ _ _ _ a b c
  exact and_congr (carry_radial p s d m a) (and_congr (carry_radial p s d m b)
    (and_congr (carry_radial p s d m c) ⟨push_sum d a b c,push_sum d.flip a b c⟩))

theorem carry_times : Carries D (Projective.times Q e) (Projective.times P g) :=
  fun a b c => ⟨push_times s d m a b c,push_times p d.flip m a b c⟩

theorem carry_scale : Carries D (ProjectiveScale Q e) (ProjectiveScale P g) :=
  fun a b c => ⟨push_scale s d m a b c,push_scale p d.flip m a b c⟩

theorem carry_pairing : Carries D (Projective.pairing Q e) (Projective.pairing P g) := by
  intro _ _ _ _ _ _ a b c
  refine and_congr (carry_radial p s d m c) ⟨?_,?_⟩
  · intro h t r k
    obtain ⟨_,dt⟩ := d.right t
    obtain ⟨_,dr⟩ := d.right r
    exact (d.edge c dt).symm.trans
      ((h _ _ ((carry_scale p s d m dt b dr).mpr k)).trans (d.edge a dr))
  · intro h t r k
    obtain ⟨_,dt⟩ := d.left t
    obtain ⟨_,dr⟩ := d.left r
    exact (d.edge c dt).trans
      ((h _ _ ((carry_scale p s d m dt b dr).mp k)).trans (d.edge a dr).symm)

#print axioms push_probe
#print axioms push_sum
#print axioms push_dilation
#print axioms push_radial
#print axioms push_times
#print axioms push_scale
#print axioms carry_radial
#print axioms carry_plus
#print axioms carry_times
#print axioms carry_scale
#print axioms carry_pairing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
