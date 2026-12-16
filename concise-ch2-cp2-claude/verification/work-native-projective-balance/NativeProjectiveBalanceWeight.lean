import NativeProjectiveBalanceRules
import NativeProjectiveBalancePencil

/-! For orthogonal inputs with equal diagonal form the two legs divide first by the form and then by its square. Right cancellation recovers the precise ordered product. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop} {i : X}

theorem weight_iff (d : Frame K e f o) (g : Projective.pairing (KernelEdges K) e x y o)
    (hx : Projective.form (KernelEdges K) e true x x b)
    (hy : Projective.form (KernelEdges K) e true y y b)
    (nb : ¬ Origin (KernelEdges K) b) (sq : Times (KernelEdges K) e f b b i)
    (cu : Times (KernelEdges K) e f i b c) : Transfer K e f o x y z e ↔ z=c := by
  have p := d.spine
  have ri := product_axis sq
  have ni := p.product_nonzero nb nb sq
  obtain ⟨s,_,ns,bs,_,uniq⟩ := p.two_sided_inverse (product_axes sq).1 nb
  obtain ⟨t,_,nt,it,_,single⟩ := p.two_sided_inverse ri ni
  have cs := p.associate cu bs (p.unit_right ri)
  constructor
  · rintro ⟨_,_,_,gs,gt,zs,rt⟩
    obtain rfl := uniq _ (.inl ((base_leg d hx).mp gs))
    obtain rfl := single _ (.inl ((zero_leg d g hx hy sq).mp gt))
    obtain rfl := p.cancel_right nt (d.apply_iff.mp rt) it
    exact p.cancel_right ns (d.apply_iff.mp zs) cs
  · rintro rfl
    exact ⟨s,t,i,(base_leg d hx).mpr bs,(zero_leg d g hx hy sq).mpr it,
      d.apply_iff.mpr cs,d.apply_iff.mpr it⟩

theorem weight_unique (d : Frame K e f o) (g : Projective.pairing (KernelEdges K) e x y o)
    (hx : Projective.form (KernelEdges K) e true x x b)
    (hy : Projective.form (KernelEdges K) e true y y b)
    (sq : Times (KernelEdges K) e f b b i)
    (u : Transfer K e f o x y z w) (v : Transfer K e f o x y z l) : w=l := by
  have p := d.spine
  obtain ⟨_,_,_,s,t,zs,rt⟩ := u
  obtain ⟨_,_,_,s',t',zs',rt'⟩ := v
  have bs := (base_leg d hx).mp s
  have nb : ¬ Origin (KernelEdges K) b := by
    intro zero
    have z := p.times_zero_left (product_axes bs).2
    exact p.unit (p.incidence.rays.single z ((p.pin zero) ▸ bs) ▸ p.origin)
  have ni := p.product_nonzero nb nb sq
  obtain rfl := PencilMoves.cancel_factor p.incidence.rays nb bs ((base_leg d hx).mp s')
  obtain rfl := PencilMoves.cancel_factor p.incidence.rays ni ((zero_leg d g hx hy sq).mp t)
    ((zero_leg d g hx hy sq).mp t')
  obtain rfl := p.incidence.rays.single (d.apply_iff.mp zs) (d.apply_iff.mp zs')
  exact p.incidence.rays.single (d.apply_iff.mp rt) (d.apply_iff.mp rt')

#print axioms weight_iff
#print axioms weight_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
