import NativeLocalSolution

/-! Equal point codes give a rapid alternating drawing. Each
retained adjacent pair contains both readings, hence separation
forces agreement. Positive denominator products are constructed
by the successor motion, without evaluating the integer syntax. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Origin Radial Plus Times Opposite Numeral)
open PencilMoves (zero_axis numeral_axis literal_axis drawn_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y o : X} {n m : Nat} {c : GaussianCode}

private theorem positive_sum (p : PencilMoves Q e f) (ho : Origin Q o)
    (hx : Numeral Q e f n.succ x) (hy : Numeral Q e f m y) :
    ∃ (k : Nat) (z : X), Numeral Q e f k.succ z ∧ Plus Q e f x y z := by
  induction m generalizing y with
  | zero => exact ⟨n,x,hx,p.plus_zero (numeral_axis hx) hy⟩
  | succ m ih =>
    obtain ⟨a,ha,hb⟩ := hy
    obtain ⟨k,z,hz,hs⟩ := ih ha
    obtain ⟨w,hw⟩ := p.sum_exists ho hs.1 (.inl rfl)
    exact ⟨k.succ,w,⟨z,hz,hw⟩,p.transport ho hs hb hw⟩

private theorem positive_product (p : PencilMoves Q e f) (ho : Origin Q o)
    (hx : Numeral Q e f n.succ x) (hy : Numeral Q e f m.succ y) :
    ∃ (k : Nat) (z : X), Numeral Q e f k.succ z ∧ Times Q e f x y z := by
  induction m generalizing y with
  | zero =>
    obtain ⟨a,ha,hs⟩ := hy
    have xr := numeral_axis hx
    have zero : Times Q e f x a a := ⟨x,e,p.on_axis xr ha,p.on_axis (.inl rfl) ha,xr⟩
    exact ⟨n,x,hx,p.transport_ray ho hs (p.plus_zero xr ha) zero⟩
  | succ m ih =>
    obtain ⟨a,ha,hb⟩ := hy
    obtain ⟨k,z,hz,ht⟩ := ih ha
    obtain ⟨l,w,hw,hs⟩ := positive_sum p ho hx hz
    exact ⟨l,w,hw,p.transport_ray ho hb hs ht⟩

private theorem den_draw (hx : Numeral Q e f n.succ x) :
    IntegerTerm.Draw Q e f (.add (.nat n) .one) x := by
  obtain ⟨z,hz,hp⟩ := hx
  exact ⟨z,hz,e,rfl,hp⟩

variable (h : Three Q e f i)
include h

theorem self_near (c : GaussianCode) (n : Nat) : PointNear Q e f c c n := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨a,ha⟩ := p.numeral ho c.den.succ
  obtain ⟨_,b,hb,t⟩ := positive_product p ho ha ha
  obtain ⟨k,w,hw,u⟩ := positive_product p ho hb hb
  let d := IntegerTerm.denominator c
  have hd : IntegerTerm.Draw Q e f d a := den_draw ha
  have hq : IntegerTerm.Draw Q e f (.mul d d) b := ⟨a,hd,a,hd,t⟩
  have vanish (m : Int) :
      let v : IntegerTerm := .mul (.lit m) d
      IntegerTerm.Draw Q e f (.mul (.sub v v) (.sub v v)) o := by
    obtain ⟨z,hz⟩ := p.draw ho m
    obtain ⟨j,hj⟩ := p.product_exists r pr (literal_axis ⟨m,hz⟩) (numeral_axis ha)
    have hv : IntegerTerm.Draw Q e f (.mul (.lit m) d) j := ⟨z,hz,a,hd,hj⟩
    have hg := p.on_axis (zero_axis ho) ho
    have times : Times Q e f o o o := ⟨o,e,hg,p.on_axis (.inl rfl) ho,zero_axis ho⟩
    have dz := p.plus_zero (PencilMoves.product_axis hj) ho
    exact ⟨o,⟨j,hv,j,hv,dz⟩,o,⟨j,hv,j,hv,dz⟩,times⟩
  obtain ⟨v,hv⟩ := p.numeral ho n.succ
  obtain ⟨z,hz⟩ := p.make e v (.inl rfl) (numeral_axis hv)
  have zero : Times Q e f o v o := ⟨o,z,p.on_axis (zero_axis ho) ho,hz,zero_axis ho⟩
  exact ⟨o,⟨o,⟨o,vanish c.re,o,vanish c.im,p.plus_zero (zero_axis ho) ho⟩,
    v,den_draw hv,zero⟩,w,⟨b,hq,b,hq,u⟩,k,w,hw,p.commute ho (p.plus_zero (numeral_axis hw) ho)⟩

omit h in
private def phase : Nat → Bool
  | .zero => true
  | .succ k => !(phase k)

private theorem encoded_zero (ho : Origin Q o) :
    PointEncoded Q e f i ⟨0,0,0⟩ o := by
  have p := h.ground.2.moves
  have t := p.times_one h.ground.2.reflection (zero_axis ho)
  have he := p.commute ho (p.plus_zero (.inl rfl) ho)
  have hz : IntegerTerm.Equal Q e f (.mul (.lit 0) .one)
      (.mul (.nat 0) (.add (.nat 0) .one)) :=
    ⟨o,⟨o,ho,e,rfl,t⟩,o,ho,e,⟨o,ho,e,rfl,he⟩,t⟩
  exact ⟨.zero,⟨hz,hz⟩,ho⟩

theorem code_unique (hx : PointEncoded Q e f i c x) (hy : PointEncoded Q e f i c y) : x=y := by
  obtain ⟨_,p,r,_,s⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have rapid {a : GaussianCode} {u : Nat → X} (hu : ∀ n, PointEncoded Q e f i a (u n)) :
      PointRapid Q e f i u := ⟨fun _ => a,hu,fun n _ _ _ _ => h.self_near a n⟩
  have zr : PointRapid Q e f i (fun _ => o) := rapid (fun _ => h.encoded_zero ho)
  let u (n : Nat) := if phase n then x else y
  have fast : PointRapid Q e f i u := rapid (a:=c) (fun n => by
    unfold u
    cases phase n
    · exact hy
    · exact hx)
  obtain ⟨φ,z,_,hz⟩ := s.thin fast
  have common (a : X) (ha : PointEncoded Q e f i c a) (alt : a=x ∨ a=y) : a=z := by
    have hr : PointRapid Q e f i (fun _ => a) := rapid (fun _ => ha)
    have ht : PointTends Q e f i (fun _ => a) z := by
      intro b hb
      obtain ⟨m,hm⟩ := hz b hb
      obtain ⟨v,hv⟩ := p.numeral ho m
      obtain ⟨l,k⟩ := hm m ⟨v,hv,v,hv,.inl rfl⟩
      have occ : a=u (φ m) ∨ a=u (φ m).succ := by
        unfold u
        rw [phase]
        cases phase (φ m) with
        | true => exact alt
        | false => exact alt.symm
      exact ⟨m,fun _ _ => occ.elim (fun t => t.symm ▸ l) (fun t => t.symm ▸ k)⟩
    obtain ⟨t,_,ha⟩ := ha
    exact (s.separate p ho zr ⟨hr,fun _ _ => ⟨0,fun _ _ => .inl rfl⟩⟩ ht
      (fun _ => drawn_axis r ⟨t,ha⟩)).2
  exact (common _ hx (.inl rfl)).trans (common _ hy (.inr rfl)).symm

#print axioms self_near
#print axioms code_unique
end Concise.NativeIncidenceDiagram.LocalBook.Three
