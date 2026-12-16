import NativeTotalProduct

/-! For any linked pair the adjoint of the second unit image inverts the first. Reading the inverse needs only the comparison and the unit. -/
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


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def SymmetryInverse (K : X → X → X → Prop) (e x y : X) :=
  ∃ M N b, LinkedPair K M N ∧ M e x ∧ N e b ∧ SymmetryPairing K e e b y

theorem total_other_leg (d : Datum K e f o) (m : LinkedPair K M N) (mx : M e x)
    (nb : N e b) (y : X) :
    SymmetryPairing K e e b y ↔ Inverse (KernelEdges K) e f x y := by
  have p := d.spine
  have a := (total_action d).mp m
  have rb := p.parallel_axis a.cols a.right (.inl rfl) nb
  have nx : ¬ Origin (KernelEdges K) x := fun h => p.unit ((a.origin mx).mpr h)
  have first {z : X} (h : Projective.pairing (KernelEdges K) e e b z) :
      Times (KernelEdges K) e f x z e :=
    a.inverse p d.anchor mx nb (pair_hermitian p (p.unit_pair rb) h)
  apply (total_pairing d e b y).trans
  refine ⟨first,?_⟩
  intro inv
  obtain ⟨_,_,k,_⟩ := pair_value p e b
  exact cancel_factor p.incidence.rays nx (first k) inv ▸ k

theorem total_inverse (d : Datum K e f o) (x y : X) :
    SymmetryInverse K e x y ↔ Inverse (KernelEdges K) e f x y := by
  constructor
  · rintro ⟨_,_,_,m,mx,nb,h⟩
    exact (total_other_leg d m mx nb y).mp h
  intro inv
  have p := d.spine
  obtain ⟨rx,ry⟩ := product_axes inv
  have nx : ¬ Origin (KernelEdges K) x := by
    intro z
    obtain rfl := p.pin z
    exact p.unit (p.incidence.rays.single (p.times_zero_left ry) inv ▸ p.origin)
  obtain ⟨M,N,m,mx,_⟩ := datum_reach d x rx nx
  obtain ⟨b,nb⟩ := m.cols.total e
  have h := (total_action d).mpr m
  exact ⟨M,N,b,h,mx,nb,(total_other_leg d h mx nb y).mpr inv⟩

theorem total_inverse_product (d : Datum K e f o) (x y : X) :
    SymmetryInverse K e x y ↔ SymmetryProduct K e o x y e :=
  (total_inverse d x y).trans (total_product d x y e).symm

theorem total_inverse_value (d : Datum K e f o) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) :
    ∃ y, Radial (Links K) e y ∧ ¬ Origin (Links K) y ∧
      SymmetryInverse K e x y ∧ SymmetryInverse K e y x ∧
      ∀ z, SymmetryInverse K e x z ∨ SymmetryInverse K e z x → z=y := by
  have h := datum_links d
  obtain ⟨y,ry,ny,l,r,k⟩ := d.spine.two_sided_inverse ((h.radial e x).mp rx)
    (fun z => nx ((h.origin x).mpr z))
  exact ⟨y,(h.radial e y).mpr ry,fun z => ny ((h.origin y).mp z),
    (total_inverse d x y).mpr l,(total_inverse d y x).mpr r,
    fun z v => k z (v.imp (total_inverse d x z).mp (total_inverse d z x).mp)⟩

theorem total_inverse_domain (d : Datum K e f o) (x : X) :
    (∃ y, SymmetryInverse K e x y) ↔ Radial (Links K) e x ∧ x≠o := by
  have h := datum_links d
  have p := d.spine
  constructor
  · rintro ⟨_,_,_,_,m,mx,_⟩
    have a := (total_action d).mp m
    exact ⟨(h.radial e x).mpr (p.parallel_axis a.rows a.left (.inl rfl) mx),
      fun z => p.unit ((a.origin mx).mpr (z.symm ▸ p.origin))⟩
  rintro ⟨rx,nx⟩
  obtain ⟨y,_,_,k,_⟩ := total_inverse_value d rx (fun z => nx (p.pin ((h.origin x).mp z)))
  exact ⟨y,k⟩

#print axioms SymmetryInverse
#print axioms total_other_leg
#print axioms total_inverse
#print axioms total_inverse_product
#print axioms total_inverse_value
#print axioms total_inverse_domain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
