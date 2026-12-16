import NativeUnitBook

/-! Convert a comparison of squared sizes to an incidence gap. On a finite
    Gaussian sample the skew terms cancel in the sum with its adjoint. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop}
variable {e f o i x v r w a : X}

theorem norm_represented (p : Spine Q e f o) (anc : Anchor Q e)
    (h : Represented Q e f r) : SquareValue Q e f r := by
  obtain ⟨_,_,ad,mul⟩ := h
  exact ⟨_,_,((conjugate_iff p anc).mp ad).reverse p,mul⟩

theorem norm_bound (p : Spine Q e f o) (anc : Anchor Q e) (c : Abelian Q e f)
    (h : Bound Q e f w a) :
    ∃ z n, Adjoint Q e f w z ∧ Times Q e f w z n ∧ NormBelow Q e f n a := by
  obtain ⟨_,_,⟨_,ad,mul⟩,rep,add⟩ := h
  exact ⟨_,_,(conjugate_iff p anc).mp ad,c mul,_,norm_represented p anc rep,add⟩

theorem norm_ratio_trace (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (t : Basis.Turning Q e f i) (pair : RatioPair Q e f i x)
    (adj : Adjoint Q e f x v) (sum : Plus Q e f x v r) : SignedRatio Q e r := by
  obtain ⟨_,_,_,ha,hb,ib,add⟩ := pair
  obtain ⟨_,d,s,pr⟩ := m.panel.toPanel
  obtain ⟨_,bb⟩ := d.product_exists s pr (sr_axis m hb) (sr_axis m hb)
  obtain ⟨_,skew,⟨_,ho,neg⟩,_⟩ := t.imag_term (sr_fixed m hb) ib bb
  have con := (d.conj_plus s (sr_fixed m ha) skew (adjoint_conjugate p anc adj)).mp add
  obtain ⟨_,twice⟩ := d.sum_exists ho (sr_axis m ha) (sr_axis m ha)
  have cancel := Direction.Interpolation.crossed m.panel add con twice neg sum
  exact d.single ho (d.plus_zero twice.1 ho) cancel ▸ sr_add m ha ha twice

#print axioms norm_represented
#print axioms norm_bound
#print axioms norm_ratio_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
