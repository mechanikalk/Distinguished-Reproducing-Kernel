import NativePairedActionsWindow

/-! The ordered balance is ((r w) w) z w = r. Right cancellation
and two successive inverse steps isolate the cube without commuting factors. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open NativeIncidencePlane (Origin Times)
open PencilMoves (product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f o h w v t r d i c z : X}

theorem balance_iff (p : Spine Q e f o) (hw : Times Q e f h w e)
    (nr : ¬ Origin Q r) (vt : Times Q e f v t r) (rw : Times Q e f r w d)
    (sq : Times Q e f h h i) (cu : Times Q e f i h c) :
    Balance Q e w v t d z ↔ z=c := by
  obtain ⟨rh,aw⟩ := product_axes hw
  have nw : ¬ Origin Q w := by
    intro zero
    obtain rfl := p.pin zero
    exact p.unit ((p.incidence.rays.single hw (p.times_zero_right rh)).symm ▸ p.origin)
  obtain ⟨_,_,_,inv,_,single⟩ := p.two_sided_inverse aw nw
  have wh : Times Q e f w h e := (single _ (.inr hw)).symm ▸ inv
  obtain ⟨_,dw⟩ := p.product (product_axis rw) aw
  have na := p.product_nonzero (p.product_nonzero nr nw rw) nw dw
  obtain ⟨_,ai⟩ := p.product (product_axis dw) (product_axis sq)
  obtain rfl := p.mul_assoc (p.inverse_undo_right wh dw) sq (p.inverse_undo_right wh rw) ai
  obtain ⟨_,ac⟩ := p.product (product_axis dw) (product_axis cu)
  have last := p.inverse_undo_right hw (p.associate ai cu ac)
  constructor
  · rintro ⟨_,_,_,s,g,k,m⟩
    obtain rfl := p.incidence.rays.single ((send_iff p).mp s) dw
    obtain rfl := p.incidence.rays.single ((send_iff p).mp m) vt
    obtain rfl := p.cancel_right nw ((send_iff p).mp k) last
    exact cancel_factor p.incidence.rays na ((send_iff p).mp g) ac
  · rintro rfl
    exact ⟨_,_,_,(send_iff p).mpr dw,(send_iff p).mpr ac,
      (send_iff p).mpr last,(send_iff p).mpr vt⟩

#print axioms balance_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
