import NativeContinuityRows

/-! Axial incidence persists at the endpoints if each marked index
admits one incident pair. The streams need not share a generator. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Parameter End)
open Projective (Mark)
open NativeIncidencePlane (Radial)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q U V : X → X → Prop} {e f i j x y u : X}

variable (m : Mobile Q e f i)
include m

theorem param_sample_axis (h : Parameter Q e i U x) (mj : Mark Q e j) (v : U j u) :
    Radial Q e u := by
  rcases h with a|⟨o|rfl,g⟩
  · exact map_sample_axis m a.2.1 mj v
  · exact (g j mj u).mp v ▸ zero_axis o
  · exact .inl ((g j mj u).mp v).symm

theorem pass_contact (turn : Basis.Turning Q e f i) (sep : Separated Q e f)
    (hx : Parameter Q e i U x) (hy : Parameter Q e i V y)
    (all : ∀ j, Mark Q e j → ∃ u v, U j u ∧ V j v ∧ Q u v) : Q x y := by
  have fx := param_finite m turn hx (fun j mj => by obtain ⟨_,_,a,_⟩ := all j mj; exact ⟨_,a⟩)
  have fy := param_finite m turn hy (fun j mj => by obtain ⟨_,_,_,b,_⟩ := all j mj; exact ⟨_,b⟩)
  obtain ⟨t,pt,n,b,⟨w,cy,ny⟩,rb,sum⟩ := fy
  have p := m.panel
  have fw : Finite Q e f w := ⟨t,pt,n,b,
    ⟨y,p.moves.conj_involutive p.reflection p.projection p.no_box cy,p.drawing_comm ny⟩,rb,sum⟩
  obtain ⟨z,mul⟩ := p.moves.product_exists p.reflection p.projection (finite_axis fx) cy.2.1
  have star := star_end m (identityRelabel Q) rfl (param_end m hy) cy
  have out := mul_end m (param_end m hx) star fx fw mul
  obtain ⟨d,neg,square⟩ := turn.square
  have fixed : End Q e (fun _ a => a=d) d :=
    fun _ _ => ⟨e,p.mark_unit,fun _ _ _ _ eq => .inl eq⟩
  have eq := endpoint_equal m sep (product_axis mul) (product_axis square) out fixed (by
    intro j mj
    obtain ⟨u,v,a,c,edge⟩ := all j mj
    obtain ⟨k,cv⟩ := p.moves.conjugate_exists p.reflection (param_sample_axis m hy mj c)
    obtain ⟨r,prod,opp⟩ := (cv.2.2 u (param_sample_axis m hx mj a)).mp edge
    exact ⟨r,⟨u,k,a,⟨v,c,cv⟩,prod⟩,turn.opposite_single opp neg⟩)
  exact (cy.2.2 x (finite_axis fx)).mpr ⟨d,eq ▸ mul,neg⟩

theorem intersection_contact (s : Settled Q e) (a : Source Q e U) (b : Source Q e V)
    (hx : Intersects Q e U x) (hy : Intersects Q e V y)
    (all : ∀ j, Mark Q e j → ∃ u v, U j u ∧ V j v ∧ Q u v) : Q x y := by
  obtain ⟨j,g,_⟩ := a.1
  have turn := (generator_iff m).mp g
  have mob := on_turn m turn
  have sep := separated_of_one mob turn (by
    intro W r t h k
    obtain ⟨src,hr⟩ := (run_intersection m turn).mpr h
    obtain ⟨_,_,one⟩ := settled_point m s src
    exact (one _ hr).trans (one _ ((run_intersection m turn).mpr k).2).symm)
  exact pass_contact mob turn sep (.inl ((run_intersection m turn).mp ⟨a,hx⟩).1)
    (.inl ((run_intersection m turn).mp ⟨b,hy⟩).1) all

#print axioms param_sample_axis
#print axioms pass_contact
#print axioms intersection_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
