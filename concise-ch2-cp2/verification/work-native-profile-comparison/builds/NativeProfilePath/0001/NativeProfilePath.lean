import NativeProfilePathBalance

/-! Global self-incidence has an exact obstruction on two reached
inputs. In the reverse direction the second coordinate is the
geometric product of these two inputs and need not itself be reached. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Opposite)
open PencilMoves (zero_axis product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c u v w j o : X}

variable (h : Three Q e f i)
include h

theorem path_of_loop (hit : Q x x) : PathZero Q e f i := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,pair⟩ := p.pairing_exists r s x x
  obtain ⟨o,ho,ez⟩ := (h.edge_pairing pair).mp hit
  obtain ⟨a,b,_,_,_,_,u,v,g,k,ca,cb,ma,mb,uv⟩ := pair
  obtain ⟨rfl,rfl⟩ := p.point_labels r g k
  have t : Balance Q e f e u v :=
    ⟨.inl rfl,product_axis ma,product_axis mb,fun oe => False.elim (p.unit_from_reflection r oe),
      _,o,uv,ez,ho⟩
  exact path_of_balance h t ⟨_,p.conj_unit r,p.times_one r (.inl rfl)⟩
    ⟨_,ca,h.drawing_comm ma⟩ ⟨_,cb,h.drawing_comm mb⟩

theorem loop_of_sum (sum : PathSum Q e f u v z) (ho : Origin Q z) : ∃ x, Q x x := by
  obtain ⟨_,p,_,_,_⟩ := h.ground
  obtain ⟨w,_,_,_,_,nu,nw,uw,total⟩ := sum
  have ur : Radial Q e u := by obtain ⟨_,cu,_⟩ := nu; exact cu.1
  have wr : Radial Q e w := by obtain ⟨_,cw,_⟩ := nw; exact cw.1
  obtain ⟨x,g⟩ := p.make u w ur wr
  exact ⟨x,(h.edge_pairing (h.norm_pairing g nu nw uw)).mpr ⟨z,ho,total⟩⟩

theorem loop_iff_path_zero : (∃ x, Q x x) ↔ PathZero Q e f i :=
  ⟨fun ⟨_,hit⟩ => path_of_loop h hit,
    fun ⟨_,_,_,_,_,sum,ho⟩ => loop_of_sum h sum ho⟩

theorem no_loop_iff_path :
    (∀ x, ¬ Q x x) ↔ ∀ u v z, PointReached Q e f i u → PointReached Q e f i v →
      PathSum Q e f u v z → ¬ Origin Q z := by
  constructor
  · intro clean _ _ _ _ _ sum ho
    obtain ⟨x,hit⟩ := loop_of_sum h sum ho
    exact clean x hit
  · intro test _ hit
    obtain ⟨u,v,z,hu,hv,sum,ho⟩ := path_of_loop h hit
    exact test u v z hu hv sum ho

#print axioms path_of_loop
#print axioms loop_of_sum
#print axioms loop_iff_path_zero
#print axioms no_loop_iff_path
end Concise.NativeIncidenceDiagram.LocalBook.Profile
