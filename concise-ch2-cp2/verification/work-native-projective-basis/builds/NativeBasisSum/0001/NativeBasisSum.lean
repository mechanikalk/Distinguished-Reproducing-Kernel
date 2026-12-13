import NativeBasisCriteria

/-! Closure of scalar norms under unit increment implies closure under
sums. Divide the two input labels before taking their norms, then restore
the squared scale by multiplication. The zero label is handled separately. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Pairing)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c u v w : X}

theorem grid_pair (p : ReciprocalPanel Q e f i) (g : Grid Q e f a b x)
    (na : NormGraph Q e f a u) (nb : NormGraph Q e f b v) (sum : Plus Q e f u v w) :
    Pairing Q e f x x w := by
  obtain ⟨_,ca,ma⟩ := na
  obtain ⟨_,cb,mb⟩ := nb
  exact ⟨_,_,_,_,_,_,_,_,g,g,ca,cb,p.drawing_comm ma,p.drawing_comm mb,sum⟩

theorem norm_axis (p : ReciprocalPanel Q e f i) (rx : Radial Q e x) :
    ∃ a, NormGraph Q e f x a := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,cx⟩ := m.conjugate_exists r rx
  obtain ⟨_,mx⟩ := m.product_exists r s cx.2.1 rx
  exact ⟨_,_,cx,mx⟩

theorem norm_product (p : ReciprocalPanel Q e f i) (nx : NormGraph Q e f x a)
    (ny : NormGraph Q e f y b) (nz : NormGraph Q e f z c) (mul : Times Q e f x y z) :
    Times Q e f a b c := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,cx,mx⟩ := nx
  obtain ⟨_,cy,my⟩ := ny
  obtain ⟨_,cz,mz⟩ := nz
  exact m.norm_scale r s p.no_box p.drawing_comm cx cy cz mul
    (p.drawing_comm mx) (p.drawing_comm my) (p.drawing_comm mz)

theorem norm_ratio (p : ReciprocalPanel Q e f i) (nx : NormGraph Q e f x a)
    (nz : ¬ Origin Q x) (ny : NormGraph Q e f y b) :
    ∃ z c, NormGraph Q e f z c ∧ Times Q e f a c b := by
  obtain ⟨z,rz,mul,_⟩ := p.moves.divide p.projection (norm_input nx) nz (norm_input ny)
  obtain ⟨c,nc⟩ := norm_axis p rz
  exact ⟨z,c,nc,norm_product p nx nc ny mul⟩

theorem sum_norms (p : ReciprocalPanel Q e f i) (step : NormStep Q e f) : NormSum Q e f := by
  rintro a b c ⟨x,nx⟩ ⟨y,ny⟩ ab
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  rcases m.origin_split r (norm_input nx) with ox|nz
  · obtain ⟨_,cx,mx⟩ := nx
    have oa := (m.norm_zero r s cx (p.drawing_comm mx)).mpr ox
    have eq := m.single ho (m.plus_zero (norm_output ny) oa) (m.commute ho ab)
    exact ⟨y,eq ▸ ny⟩
  obtain ⟨_,d,nd,div⟩ := norm_ratio p nx nz ny
  obtain ⟨t,inc⟩ := m.sum_exists ho (.inl rfl) (norm_output nd)
  obtain ⟨u,nu⟩ := step d t ⟨_,nd⟩ inc
  obtain ⟨z,prod⟩ := m.product_exists r s (norm_input nx) (norm_input nu)
  obtain ⟨_,ng⟩ := norm_axis p (product_axis prod)
  have scaled := norm_product p nx nu ng prod
  have sum := m.left_dist r s p.no_box inc (m.times_one r (norm_output nx)) div scaled
  exact ⟨z,m.single ho sum ab ▸ ng⟩

#print axioms grid_pair
#print axioms norm_axis
#print axioms norm_product
#print axioms norm_ratio
#print axioms sum_norms
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
