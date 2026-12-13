import NativeContinuityPositive
import NativeContinuityBall

/-! Every marked index gives the reciprocal of its successor. These
radii are cofinal among positive ratios and bound the squared distances
along the corresponding tails of a fast graph. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (zero_axis cancel_factor product_axis)
variable {X : Type} {Q U : X → X → Prop} {e f i j a b c k r s x y t : X}

def Radius (Q : X → X → Prop) (e j a : X) :=
  ∃ k, Projective.plus Q e j e k ∧ Projective.inverse Q e k a

variable (m : Mobile Q e f i)
include m

theorem radius_positive (mj : Mark Q e j) (rad : Radius Q e j a) : Positive Q e a := by
  obtain ⟨k,g,u⟩ := rad
  exact ⟨k,e,⟨mj.step g,m.panel.no_return m.bootstrap.clean mj g⟩,
    ⟨m.panel.mark_unit,m.tests.unit⟩,u⟩

theorem radius_exists (mj : Mark Q e j) : ∃ a, Radius Q e j a ∧ Positive Q e a := by
  have p := m.panel
  obtain ⟨k,mk,step⟩ := p.mark_next mj
  obtain ⟨a,_,u,_⟩ :=
    p.moves.divide p.projection mk.radial (p.no_return m.bootstrap.clean mj step) (.inl rfl)
  have g : Radius Q e j a := ⟨k,step,(p.inverse_iff _ _).mpr u⟩
  exact ⟨a,g,radius_positive m mj g⟩

theorem radius_unique (mj : Mark Q e j) (ra : Radius Q e j a) (rb : Radius Q e j b) :
    a=b := by
  have p := m.panel
  obtain ⟨_,ga,ia⟩ := ra
  obtain ⟨_,gb,ib⟩ := rb
  obtain ⟨_,_,_,one⟩ := p.ring.plus _ _ mj.radial p.ring.one
  obtain rfl := (one _ ga).trans (one _ gb).symm
  exact cancel_factor m.tests.rays (p.no_return m.bootstrap.clean mj ga)
    ((p.inverse_iff _ _).mp ia) ((p.inverse_iff _ _).mp ib)

theorem radius_extend (rr : Represented Q e f b) (sum : Plus Q e f a b t)
    (v : Ball Q e x y a) : Ball Q e x y t := by
  rcases v with eq|⟨d,n,w,u,sub,⟨_,cj,h⟩,⟨_,ck,g⟩,add⟩
  · exact .inl eq
  have p := m.panel
  obtain ⟨hb,l,r,s⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have norm : NormGraph Q e f d n := ⟨_,(p.star_iff _ _).mp cj,(p.times_iff _ _ _).mp h⟩
  have rem : Represented Q e f u := ⟨w,_,(p.star_iff _ _).mp ck,(p.times_iff _ _ _).mp g⟩
  obtain ⟨_,bu⟩ := l.sum_exists ho add.2.1 ((p.plus_iff _ _ _).mpr sum).2.1
  exact ball_from m ((p.plus_iff _ _ _).mp sub) ⟨_,_,norm,m.bootstrap.norms _ _ _ rem rr bu,
    l.regroup r s hb ((p.plus_iff _ _ _).mp add) bu sum⟩

theorem radius_cofinal (ht : Positive Q e t) : ∃ j a, Mark Q e j ∧ Radius Q e j a ∧
    ∀ {x y}, Ball Q e x y a → Ball Q e x y t := by
  have p := m.panel
  obtain ⟨hb,l,r,s⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨d,n,md,mn,mul⟩ := ht
  obtain ⟨j,mj,step⟩ := (Seed.mark_cases md.1).resolve_left md.2
  obtain ⟨k,mk,inc⟩ := (Seed.mark_cases mn.1).resolve_left mn.2
  obtain ⟨a,ra,inv,_⟩ := l.divide s md.1.radial md.2 (z:=e) (.inl rfl)
  have rad : Radius Q e j a := ⟨d,step,(p.inverse_iff _ _).mpr inv⟩
  obtain ⟨_,an⟩ := l.product_exists r s ra mn.1.radial
  obtain ⟨_,ak⟩ := l.product_exists r s ra mk.radial
  have eq := l.undo r s hb (p.drawing_comm inv) ((p.times_iff _ _ _).mp mul) an
  have sum := l.left_dist r s hb ((p.plus_iff _ _ _).mp inc) ak (l.times_one r ra) (eq.symm ▸ an)
  have rem := norm_prod p (pos_rep m (radius_positive m mj rad)) (pos_mark_rep m mk) ak
  exact ⟨j,a,mj,rad,fun near => radius_extend m rem (l.commute ho sum) near⟩

theorem radius_near (mj : Mark Q e j) (step : Projective.plus Q e j e k)
    (inv : Projective.inverse Q e k a) (v : Flow.Near Q e x y k) : Ball Q e x y a := by
  have p := m.panel
  obtain ⟨hb,l,r,s⟩ := p.toPanel
  obtain ⟨d,n,b,u,sub,⟨_,cj,g⟩,mul,hu,sum⟩ := v
  have na := radius_positive m mj (show Radius Q e j a from ⟨k,step,inv⟩)
  have ra := pos_axis m na
  have norm : NormGraph Q e f d n := ⟨_,(p.star_iff _ _).mp cj,(p.times_iff _ _ _).mp g⟩
  obtain ⟨_,ab⟩ := l.product_exists r s ra mul.2.2.1
  obtain ⟨_,au⟩ := l.product_exists r s ra (pos_axis m hu)
  have eq := l.undo r s hb (p.drawing_comm ((p.inverse_iff _ _).mp inv))
    (p.drawing_comm ((p.times_iff _ _ _).mp mul)) ab
  have total := l.left_dist r s hb ((p.plus_iff _ _ _).mp sum) (eq.symm ▸ ab) au (l.times_one r ra)
  exact ball_from m ((p.plus_iff _ _ _).mp sub) ⟨_,_,norm,pos_rep m (pos_mul m na hu au),total⟩

theorem radius_fast (g : Flow.FastGraph Q e U) (mj : Mark Q e j) (rad : Radius Q e j a)
    (mr : Mark Q e r) (ms : Mark Q e s) (jr : Later Q e j r) (js : Later Q e j s)
    (rx : U r x) (sy : U s y) : Ball Q e x y a := by
  obtain ⟨_,step,inv⟩ := rad
  exact radius_near m mj step inv (g _ _ _ mj mr ms jr js _ _ rx sy _ step)

#print axioms radius_positive
#print axioms radius_exists
#print axioms radius_unique
#print axioms radius_extend
#print axioms radius_cofinal
#print axioms radius_near
#print axioms radius_fast
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
