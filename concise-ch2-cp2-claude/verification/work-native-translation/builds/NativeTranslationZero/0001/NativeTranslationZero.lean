import NativeTranslationLive

/-! Rotate the sum of the marks to a point silent on the pivot
pencil. Its summands then project to opposite readings, one of
which an origin-fixing parallel sends back to the pivot. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


variable (d : MotionCore Q e f o)
include d

theorem pull_probe (m : Generation.Parallel Q M) (mo : M o o) (h : ProbeSum Q A) :
    ProbeSum Q (fun x y z => ∃ a b c, M x a ∧ M y b ∧ M z c ∧ A a b c) := by
  constructor
  · intro x y
    obtain ⟨a,ma⟩ := m.total x
    obtain ⟨b,mb⟩ := m.total y
    obtain ⟨c,g⟩ := h.total a b
    obtain ⟨z,mc⟩ := m.onto c
    exact ⟨z,a,b,c,ma,mb,mc,g⟩
  · intro x hx y
    obtain rfl := d.pin_origin hx
    obtain ⟨b,mb⟩ := m.total y
    exact ⟨⟨_,b,b,mo,mb,mb,(h.zero hx b).1⟩,⟨b,_,b,mb,mo,mb,(h.zero hx b).2⟩⟩
  · rintro k _ _ _ _ _ _ nk s t ⟨_,_,_,mx,my,mz,r⟩ ⟨_,_,_,mu,mv,mw,l⟩
    exact (m.compare nk mz mw).mpr
      (h.compatible nk ((m.compare nk mx mu).mp s) ((m.compare nk my mv).mp t) r l)

theorem pull_intrinsic (m : Generation.Parallel Q M) (mo : M o o)
    (mx : M x a) (my : M y b) (mz : M z c) (v : IntrinsicSum Q a b c) :
    IntrinsicSum Q x y z := by
  obtain ⟨_,h,k⟩ := v
  exact ⟨_,pull_probe d m mo h,a,b,c,mx,my,mz,k⟩

variable (g₀ : Gap Q f o)
include g₀

theorem rotate_silent (z : X) :
    ∃ D w, Bridge Q Q D ∧ D z w ∧ Same Q e o w := by
  obtain ⟨_,u,r,ru,i,_⟩ := d.orbits z
  obtain ⟨_,m,_,fe,_⟩ := d.exchange
  obtain ⟨w,mw⟩ := m.left u
  exact ⟨_,w,bridge_chain r m,⟨u,ru,mw⟩,
    m.same fe (d.bridge_origin m) mw ((d.gap_low g₀ _).mp i)⟩

theorem projected_zero (h : ProbeSum Q A) (v : A x y z) (hz : Same Q e o z)
    (vis : ¬ Same Q e o x ∨ ¬ Same Q e o y) :
    ∃ a, ImagePoint Q e o a ∧ IntrinsicSum Q e a o := by
  have nx : ¬ Same Q e o x := by
    intro t
    have yz := h.compatible (d.gap_unit g₀) t ident (h.zero d.origin y).1 v
    exact (vis.resolve_left (fun n => n t)) (link hz (flip yz))
  obtain ⟨a,ia,ax,_⟩ := d.read x
  obtain ⟨b,ib,by',_⟩ := d.read y
  obtain ⟨w,t⟩ := h.total a b
  have ew := link hz (flip (h.compatible (d.gap_unit g₀) ax by' t v))
  have fw := h.compatible (d.gap_high g₀) ((d.gap_low g₀ _).mp ia)
    ((d.gap_low g₀ _).mp ib) (h.zero d.origin o).1 t
  obtain rfl := (d.gap_unique g₀ (.inl rfl) ((d.gap_low g₀ _).mpr fw) ew).symm
  rcases ia with rfl|⟨_,m,mo,me⟩
  · exact (nx ax).elim
  obtain ⟨u,mu⟩ := m.onto b
  exact ⟨u,(d.gap_image g₀ m mo mu).mpr ib,
    pull_intrinsic d m mo me mu mo ⟨_,h,t⟩⟩

theorem sum_inverse (h : ProbeSum Q A) : ∃ a, ImagePoint Q e o a ∧ IntrinsicSum Q e a o := by
  obtain ⟨z,t⟩ := h.total e f
  obtain ⟨_,w,r,rw,hw⟩ := rotate_silent d g₀ z
  obtain ⟨_,re⟩ := r.left e
  obtain ⟨_,rf⟩ := r.left f
  exact projected_zero d g₀ (push_probe r h) ⟨e,f,z,re,rf,rw,t⟩ hw
    (bridge_visible d g₀ r re rf)

#print axioms pull_probe
#print axioms pull_intrinsic
#print axioms rotate_silent
#print axioms projected_zero
#print axioms sum_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
