import NativeTriangleLaw

/-! The transverse mirror excludes every off-axis point from the common fixed set. A second comparison on the axis detects exactly the self-adjoint points. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


def Solo (A : X → X → X → Prop) (Q : X → X → Prop) (e o x : X) :=
  Radial Q e x ∧ ∀ y, Radial Q e y → TwoMarks A e o x y → y=x

theorem solo_iff (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (c : Abelian Q e f) (x : X) : Solo A Q e o x ↔ Adjoint Q e f x x := by
  constructor
  · rintro ⟨r,k⟩
    obtain ⟨_,a⟩ := adjoint_exists h.spine r
    exact k _ a.1 ((marks_adjoint h vA c r a.1).mpr (.inr a)) ▸ a
  intro a
  refine ⟨a.radial,fun _ r g => ?_⟩
  exact ((marks_adjoint h vA c a.radial r).mp g).elim Eq.symm
    (fun k => adjoint_unique h.spine k a)

theorem solo_mirror (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    Transport A (Mirror Q e f) ∧ Mirror Q e f e e := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have total (x : X) : ∃ y, Mirror Q e f x y := by
    obtain ⟨_,_,g⟩ := p.cover x
    obtain ⟨_,s⟩ := ops.solve p.origin g.2.1 (zero_axis p.origin)
    have r := ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1
    obtain ⟨_,k⟩ := p.incidence.make p.moves g.1 r
    exact ⟨_,_,_,_,g,⟨_,p.origin,s⟩,k⟩
  have back {x y} (d : Mirror Q e f x y) : Mirror Q e f y x := by
    obtain ⟨_,_,_,g,⟨_,ho,s⟩,k⟩ := d
    exact ⟨_,_,_,k,⟨_,ho,ops.commute ho s⟩,g⟩
  have unit := p.row_zero (a:=e) (.inl rfl)
  refine ⟨form_to_reading h vA ⟨total,fun y => (total y).imp fun _ => back,?_⟩,
    _,_,_,unit,⟨_,p.origin,ops.plus_zero (zero_axis p.origin) p.origin⟩,unit⟩
  rintro x y u v ⟨_,_,_,gx,⟨_,hz,s⟩,gu⟩ ⟨_,_,_,gy,⟨_,hw,t⟩,gv⟩ z
  obtain ⟨_,a⟩ := adjoint_exists p gy.1
  obtain ⟨_,b⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,d⟩ := adjoint_exists p gv.2.1
  obtain ⟨_,l⟩ := p.product gx.1 a.1
  obtain ⟨_,m⟩ := p.product gx.2.1 b.1
  obtain ⟨_,n⟩ := p.product gu.2.1 d.1
  obtain rfl := negate_factors p (p.pin hz ▸ s) (p.pin hw ▸ t) b d m n
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin (product_axis l) (product_axis m)
  have left := pair_grid p gx gy a b l m sum
  have right := pair_grid p gu gv a d l n sum
  exact exists_congr fun _ => and_congr
    ⟨fun r => pair_unique p left r ▸ right,fun r => pair_unique p right r ▸ left⟩ Iff.rfl

theorem solo_stabilizer (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (c : Abelian Q e f) (x : X) :
    Solo A Q e o x ↔ ∀ D, Transport A D → D e e → ∀ y, D x y → y=x := by
  have p := h.spine
  constructor
  · rintro ⟨r,only⟩ D d de y dx
    exact only y (push_radial p (reading_bridge h vA d) de dx r)
      (marks_orbit h vA ⟨D,d,de,dx⟩)
  intro fixed
  obtain ⟨d,de⟩ := solo_mirror h vA
  obtain ⟨_,dx⟩ := d.1 x
  obtain rfl := fixed _ d de _ dx
  obtain ⟨_,_,_,g,opp,k⟩ := dx
  obtain rfl := p.height g k (fun _ => Iff.rfl)
  obtain rfl := p.pin (p.double_zero opp)
  have rx := (p.aligned_axis _).mp ⟨_,g.1,p.labels (p.row_zero g.1) g⟩
  refine ⟨rx,fun y ry t => ?_⟩
  obtain ⟨D,m,me,my⟩ := (axial_orbits h vA c rx ry).mpr t
  exact fixed D m me y my

#print axioms Solo
#print axioms solo_iff
#print axioms solo_mirror
#print axioms solo_stabilizer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
