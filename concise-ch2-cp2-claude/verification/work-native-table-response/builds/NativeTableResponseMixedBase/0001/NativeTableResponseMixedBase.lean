import NativeTableResponseUnpinned

/-! On the reference line both order choices give the same multiplier.
An output commutes with this multiplier even if several stopping labels
are admitted. At the origin every advance fixes the unit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Generation
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o a b h j w z : X}

def CommutesWith (Q : X → X → Prop) (e f h w : X) :=
  ∃ v, Times Q e f h w v ∧ Times Q e f w h v

variable (p : Spine Q e f o)
include p

theorem commutes_start (rh : Radial Q e h) : CommutesWith Q e f h e :=
  ⟨h,p.unit_right rh,p.unit_left rh⟩

theorem commutes_step (prev : CommutesWith Q e f h w) (step : Times Q e f h w z) :
    CommutesWith Q e f h z := by
  obtain ⟨_,g,r⟩ := prev
  obtain rfl := p.incidence.rays.single g step
  obtain ⟨_,m⟩ := p.product (product_axes step).1 (product_axis step)
  exact ⟨_,m,p.associate step r m⟩

theorem commutes_cancel (prev : CommutesWith Q e f h w) (nw : ¬ Origin Q w)
    (step : Times Q e f j w z) (last : CommutesWith Q e f h z) :
    CommutesWith Q e f h j := by
  obtain ⟨_,hw,wh⟩ := prev
  obtain ⟨_,hz,zh⟩ := last
  have rh := (product_axes hw).1
  have rj := (product_axes step).1
  obtain ⟨_,hj⟩ := p.product rh rj
  obtain ⟨_,jh⟩ := p.product rj rh
  obtain ⟨_,u⟩ := p.product rj (product_axis hw)
  obtain rfl := p.mul_assoc step wh zh u
  exact ⟨_,hj,p.cancel_right nw (p.associate jh hw u) (p.associate hj step hz) ▸ jh⟩

theorem commutes_unshift (ea : Plus Q e f e a h) (eb : Plus Q e f e b j)
    (both : CommutesWith Q e f h j) (ab : Times Q e f a b z) : Times Q e f b a z := by
  obtain ⟨_,hj,jh⟩ := both
  obtain ⟨ra,rb⟩ := product_axes ab
  obtain ⟨_,hb⟩ := p.product ea.1 rb
  obtain ⟨_,bh⟩ := p.product rb ea.1
  have m := Seed.moves p.incidence p.moves
  obtain rfl := m.cancel p.origin (p.left_dist eb (p.unit_right ea.1) hb hj)
    (p.right_dist eb (p.unit_left ea.1) bh jh)
  obtain ⟨_,ba⟩ := p.product rb ra
  exact m.cancel p.origin (p.left_dist ea (p.unit_right rb) ba bh)
    (p.right_dist ea (p.unit_left rb) ab hb) ▸ ba

theorem response_line (resp : Responds Q e K) (ra : Radial Q e a)
    (ea : Plus Q e f e a h) (label : K a e z)
    (P : X → Prop) (start : P e)
    (step : ∀ {w y}, P w → Times Q e f h w y → P y) : P z := by
  obtain ⟨U,m,ua⟩ := p.moves.dilations a ra
  have id := identity_dilation Q
  obtain ⟨_,_,r⟩ := (resp U Eq a e e m id ua rfl (.inl rfl)
    (probe_adjoint p (adjoint_unit p)) z).mp label
  suffices q : Radial Q e z ∧ P z from q.2
  refine r (fun x _ => Radial Q e x ∧ P x) ⟨.inl rfl,start⟩ ?_
  intro _ _ _ _ g alt _
  have prod := alt.elim
    (advance_iff p m id ua rfl (p.unit_right ra) ea g.1).mp
    (advance_iff p id m rfl ua (p.unit_left ra) ea g.1).mp
  exact ⟨product_axis prod,step g.2 prod⟩

theorem response_commutes (resp : Responds Q e K) (ra : Radial Q e a)
    (ea : Plus Q e f e a h) (label : K a e z) : CommutesWith Q e f h z :=
  response_line p resp ra ea label _ (commutes_start p ea.1) (fun g s => commutes_step p g s)

omit p in
theorem Uncalibrated.unit (d : Uncalibrated K e f o) (x z : X) (v : ConstantRow K x z) : z=e := by
  have p := d.1.spine
  have zero : Projective.pairing (KernelEdges K) e o x o :=
    ⟨zero_axis p.origin,fun _ _ _ => ⟨fun h => (p.origin _ h).elim,fun h => (p.origin _ h).elim⟩⟩
  obtain ⟨_,_,g,_⟩ := pair_value p x o
  obtain rfl := adjoint_unique p (pair_hermitian p zero g) (adjoint_zero p)
  have k := (project_label p d.2.1 g).mp (v o)
  have one : Radial (KernelEdges K) e e := .inl rfl
  have eo := (Seed.moves p.incidence p.moves).plus_zero one p.origin
  refine response_line p d.2.2.1 (zero_axis p.origin) eo k (fun w => w=e) rfl ?_
  intro w y eq prod
  obtain rfl := eq
  exact p.incidence.rays.single prod (p.unit_left one)

#print axioms CommutesWith
#print axioms commutes_start
#print axioms commutes_step
#print axioms commutes_cancel
#print axioms commutes_unshift
#print axioms response_line
#print axioms response_commutes
#print axioms Uncalibrated.unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
