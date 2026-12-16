import IntrinsicRowsAcross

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
variable {e x y z t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {Y : Type} {G : X → Y → Prop} {R : Y → Y → Prop}
variable {a u v w : Y} {T : X → X → Prop} {A : X → X → X → Prop}

/-- Match all three coordinates, including the result, across two carriers. -/
def ir_carry (G : X → Y → Prop) (K : X → X → X → Prop) (L : Y → Y → Y → Prop) :=
  ∀ {x y z u v w}, G x u → G y v → G z w → (K x y z ↔ L u v w)

def ir_carry_ops (G : X → Y → Prop) (Q : X → X → Prop) (R : Y → Y → Prop) (e : X) (a : Y) :=
  ir_carry G (Projective.plus Q e) (Projective.plus R a) ∧
  ir_carry G (Projective.minus Q e) (Projective.minus R a) ∧
  ir_carry G (Projective.times Q e) (Projective.times R a) ∧
  ir_carry G (Projective.exponent Q e) (Projective.exponent R a) ∧
  ir_carry G (Projective.both Q e) (Projective.both R a) ∧
  ir_carry G (Projective.either Q e) (Projective.either R a) ∧
  ∀ {x y u v}, G x u → G y v → (Projective.inverse Q e x y ↔ Projective.inverse R a u v)

theorem ir_carry_push_probe (d : Bridge Q R G) (h : ProbeSum Q A) :
    ProbeSum R (fun u v w => ∃ x y z, G x u ∧ G y v ∧ G z w ∧ A x y z) := by
  constructor
  · intro u v
    obtain ⟨x,dx⟩ := d.right u
    obtain ⟨y,dy⟩ := d.right v
    obtain ⟨z,k⟩ := h.total x y
    obtain ⟨w,dz⟩ := d.left z
    exact ⟨w,x,y,z,dx,dy,dz,k⟩
  · intro a' ha u
    obtain ⟨o,m⟩ := d.right a'
    obtain ⟨x,k⟩ := d.right u
    obtain ⟨l,r⟩ := h.zero ((d.origin m).mpr ha) x
    exact ⟨⟨o,x,x,m,k,k,l⟩,x,o,x,k,m,k,r⟩
  · rintro k _ _ _ _ _ _ nk s t ⟨_,_,_,dx,dy,dz,l⟩ ⟨_,_,_,du,dv,dw,r⟩
    obtain ⟨_,a'⟩ := d.right k
    exact d.same a' dz dw (h.compatible (fun ho => nk ((d.origin a').mp ho))
      (d.flip.same a' dx du s) (d.flip.same a' dy dv t) l r)

theorem ir_carry_push_sum (d : Bridge Q R G) (dx : G x u) (dy : G y v) (dz : G z w)
    (h : IntrinsicSum Q x y z) : IntrinsicSum R u v w := by
  obtain ⟨_,a',b⟩ := h
  exact ⟨_,ir_carry_push_probe d a',x,y,z,dx,dy,dz,b⟩

/-- Restrict the image of the dilation to a ray for each input. -/
theorem ir_carry_push_dilation (d : Bridge Q R G) (h : Dilation Q T) :
    Dilation R (fun u v => Radial R u v ∧ ∃ x y, G x u ∧ G y v ∧ T x y) := by
  constructor
  · intro u
    obtain ⟨x,dx⟩ := d.right u
    obtain ⟨y,c⟩ := h.total x
    obtain ⟨v,dy⟩ := d.ray dx (h.ray c)
    exact ⟨v,dy.2.2,x,y,dx,dy.1,c⟩
  · exact fun h => h.1
  · rintro k _ _ _ _ nk s ⟨_,_,_,dx,du,l⟩ ⟨_,_,_,dy,dv,r⟩
    obtain ⟨_,a'⟩ := d.right k
    exact d.same a' du dv (h.compatible (fun ho => nk ((d.origin a').mp ho))
      (d.flip.same a' dx dy s) l r)

theorem ir_carry_push_radial (s : DistinctAxis R a) (d : Bridge Q R G) (m : G e a) (dx : G x u)
    (r : Radial Q e x) : Radial R a u := by
  obtain ⟨_,v⟩ := d.ray m r
  exact (s v.2.2 (d.same_row dx v.1)).symm ▸ v.2.2

theorem ir_carry_push_times (s : DistinctAxis R a) (d : Bridge Q R G) (m : G e a)
    (dx : G x u) (dy : G y v) (dz : G z w) (h : Projective.times Q e x y z) :
    Projective.times R a u v w := by
  obtain ⟨rx,ry,rz,_,t,a',b⟩ := h
  have ru := ir_carry_push_radial s d m dx rx
  have rw := ir_carry_push_radial s d m dz rz
  obtain ⟨_,r⟩ := d.ray dy (t.ray b)
  have vw : Radial R v w := s rw (d.same_row r.1 dz) ▸ r.2.2
  exact ⟨ru,ir_carry_push_radial s d m dy ry,rw,_,ir_carry_push_dilation d t,
    ⟨ru,e,x,m,dx,a'⟩,vw,y,z,dy,dz,b⟩

theorem ir_carry_push_scale (s : DistinctAxis R a) (d : Bridge Q R G) (m : G e a)
    (dx : G x u) (dy : G y v) (dz : G z w) (h : ProjectiveScale Q e x y z) :
    ProjectiveScale R a u v w := by
  obtain ⟨rx,_,b,t,a',c,row⟩ := h
  have ru := ir_carry_push_radial s d m dx rx
  obtain ⟨l,r⟩ := d.ray dy (t.ray c)
  refine ⟨ru,_,l,ir_carry_push_dilation d t,⟨ru,e,x,m,dx,a'⟩,⟨r.2.2,y,b,dy,r.1,c⟩,?_⟩
  intro k
  obtain ⟨h,dh⟩ := d.right k
  exact (d.edge r.1 dh).symm.trans ((row h).trans (d.edge dz dh))

theorem ir_carry_sum (d : Bridge Q R G) :
    ir_carry G (IntrinsicSum Q) (IntrinsicSum R) :=
  fun h k l => ⟨ir_carry_push_sum d h k l,ir_carry_push_sum d.flip h k l⟩

variable (p : DistinctAxis Q e) (s : DistinctAxis R a) (d : Bridge Q R G) (m : G e a)
include p s d m

theorem ir_carry_radial (dx : G x u) : Radial Q e x ↔ Radial R a u :=
  ⟨ir_carry_push_radial s d m dx,ir_carry_push_radial p d.flip m dx⟩

theorem ir_carry_plus : ir_carry G (Projective.plus Q e) (Projective.plus R a) := by
  intro _ _ _ _ _ _ a' b c
  exact and_congr (ir_carry_radial p s d m a') (and_congr (ir_carry_radial p s d m b)
    (and_congr (ir_carry_radial p s d m c) (ir_carry_sum d a' b c)))

theorem ir_carry_times : ir_carry G (Projective.times Q e) (Projective.times R a) :=
  fun a' b c => ⟨ir_carry_push_times s d m a' b c,ir_carry_push_times p d.flip m a' b c⟩

theorem ir_carry_scale : ir_carry G (ProjectiveScale Q e) (ProjectiveScale R a) :=
  fun a' b c => ⟨ir_carry_push_scale s d m a' b c,ir_carry_push_scale p d.flip m a' b c⟩

theorem ir_carry_pairing : ir_carry G (Projective.pairing Q e) (Projective.pairing R a) := by
  intro _ _ _ _ _ _ a' b c
  refine and_congr (ir_carry_radial p s d m c) ⟨?_,?_⟩
  · intro h t r k
    obtain ⟨_,dt⟩ := d.right t
    obtain ⟨_,dr⟩ := d.right r
    exact (d.edge c dt).symm.trans
      ((h _ _ ((ir_carry_scale p s d m dt b dr).mpr k)).trans (d.edge a' dr))
  · intro h t r k
    obtain ⟨_,dt⟩ := d.left t
    obtain ⟨_,dr⟩ := d.left r
    exact (d.edge c dt).trans
      ((h _ _ ((ir_carry_scale p s d m dt b dr).mp k)).trans (d.edge a' dr).symm)

theorem ir_carry_minus : ir_carry G (Projective.minus Q e) (Projective.minus R a) :=
  fun dx dy dz => ir_carry_plus p s d m dy dz dx

theorem ir_carry_inverse (dx : G x u) (dy : G y v) :
    Projective.inverse Q e x y ↔ Projective.inverse R a u v :=
  ir_carry_times p s d m dx dy m

/-- Carry every possible representative of the counter and accumulator. -/
theorem ir_carry_push_exponent (dx : G x u) (dy : G y v) (dz : G z w)
    (h : Projective.exponent Q e x y z) : Projective.exponent R a u v w := by
  refine ⟨(ir_carry_radial p s d m dx).mp h.1,?_⟩
  intro F init next
  refine h.2 (fun a' b => ∀ c l, G a' c → G b l → F c l) ?_ ?_ v w dy dz
  · intro a' ha c l da dl
    have eq : l=a := s (.inl rfl) (d.same_row dl m)
    exact eq.symm ▸ init c ((d.origin da).mp ha)
  · intro a' b r t prev inc mul c l db dt
    obtain ⟨k,da⟩ := d.left a'
    obtain ⟨q,dr⟩ := d.left r
    exact next k c q l (prev k q da dr) ((ir_carry_plus p s d m da m db).mp inc)
      ((ir_carry_times p s d m dr dx dt).mp mul)

theorem ir_carry_exponent : ir_carry G (Projective.exponent Q e) (Projective.exponent R a) :=
  fun dx dy dz => ⟨ir_carry_push_exponent p s d m dx dy dz,ir_carry_push_exponent s p d.flip m dx dy dz⟩

theorem ir_carry_bit (dx : G x u) : Projective.bit Q e x ↔ Projective.bit R a u :=
  ir_carry_times p s d m dx dx dx

theorem ir_carry_both : ir_carry G (Projective.both Q e) (Projective.both R a) :=
  fun dx dy dz => and_congr (ir_carry_bit p s d m dx)
    (and_congr (ir_carry_bit p s d m dy) (ir_carry_times p s d m dx dy dz))

theorem ir_carry_either : ir_carry G (Projective.either Q e) (Projective.either R a) := by
  intro _ _ _ _ _ _ dx dy dz
  refine and_congr (ir_carry_bit p s d m dx) (and_congr (ir_carry_bit p s d m dy) ⟨?_,?_⟩)
  · rintro ⟨a',b,add,mul,sub⟩
    obtain ⟨_,da⟩ := d.left a'
    obtain ⟨_,db⟩ := d.left b
    exact ⟨_,_,(ir_carry_plus p s d m dx dy da).mp add,(ir_carry_times p s d m dx dy db).mp mul,
      (ir_carry_minus p s d m da db dz).mp sub⟩
  · rintro ⟨a',b,add,mul,sub⟩
    obtain ⟨_,da⟩ := d.right a'
    obtain ⟨_,db⟩ := d.right b
    exact ⟨_,_,(ir_carry_plus p s d m dx dy da).mpr add,(ir_carry_times p s d m dx dy db).mpr mul,
      (ir_carry_minus p s d m da db dz).mpr sub⟩

theorem ir_carry_operations : ir_carry_ops G Q R e a :=
  ⟨ir_carry_plus p s d m,ir_carry_minus p s d m,ir_carry_times p s d m,ir_carry_exponent p s d m,
    ir_carry_both p s d m,ir_carry_either p s d m,ir_carry_inverse p s d m⟩

#print axioms ir_carry
#print axioms ir_carry_ops
#print axioms ir_carry_push_probe
#print axioms ir_carry_push_sum
#print axioms ir_carry_push_dilation
#print axioms ir_carry_push_radial
#print axioms ir_carry_push_times
#print axioms ir_carry_push_scale
#print axioms ir_carry_sum
#print axioms ir_carry_radial
#print axioms ir_carry_plus
#print axioms ir_carry_times
#print axioms ir_carry_scale
#print axioms ir_carry_pairing
#print axioms ir_carry_minus
#print axioms ir_carry_inverse
#print axioms ir_carry_push_exponent
#print axioms ir_carry_exponent
#print axioms ir_carry_bit
#print axioms ir_carry_both
#print axioms ir_carry_either
#print axioms ir_carry_operations
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

