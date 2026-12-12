import NativeLocalSolution

/-! Equal point codes give a rapid alternating drawing. Each
retained adjacent pair contains both readings, hence separation
forces agreement. Positive denominator products are constructed
by the successor motion, without evaluating the integer syntax. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Origin Radial Plus Times Opposite Numeral)
open PencilMoves (zero_axis drawn_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y o : X} {n m : Nat} {c : GaussianCode}

private theorem axis (hx : Numeral Q e f n.succ x) : Radial Q e x := by
  obtain ⟨_,_,hp⟩ := hx
  exact hp.1

/-- Retain radial membership with each successor witness. -/
private theorem numeral (p : PencilMoves Q e f) (ho : Origin Q o) (m : Nat) :
    ∃ z, Numeral Q e f m z ∧ Radial Q e z := by
  refine Nat.rec (motive := fun k => ∃ z, Numeral Q e f k z ∧ Radial Q e z)
    ⟨o,ho,zero_axis ho⟩ ?_ m
  rintro _ ⟨z,hz,hr⟩
  obtain ⟨w,hw⟩ := p.sum_exists ho hr (.inl rfl)
  exact ⟨w,⟨z,hz,hw⟩,hw.1⟩

private theorem literal (p : PencilMoves Q e f) (ho : Origin Q o) (l : Int) :
    ∃ z, IntegerReading Q e f l z ∧ Radial Q e z := by
  cases l with
  | ofNat m => exact numeral p ho m
  | negSucc m =>
    obtain ⟨a,ha,hr⟩ := numeral p ho m.succ
    obtain ⟨z,hz⟩ := p.solve ho hr (zero_axis ho)
    exact ⟨z,⟨a,ha,o,ho,hz⟩,((p.vertical ho).mpr hz).axes.2.1⟩

private theorem successor (hx : Numeral Q e f n x) (hp : Plus Q e f x e y) :
    Numeral Q e f n.succ y := ⟨x,hx,hp⟩

private theorem predecessor (hx : Numeral Q e f n.succ y) :
    ∃ x, Numeral Q e f n x ∧ Plus Q e f x e y := hx

private theorem positive_sum (p : PencilMoves Q e f) (ho : Origin Q o)
    (hx : Numeral Q e f n.succ x) (hy : Numeral Q e f m y) :
    ∃ (k : Nat) (z : X), Numeral Q e f k.succ z ∧ Plus Q e f x y z := by
  refine Nat.rec (motive := fun m => ∀ y, Numeral Q e f m y →
    ∃ (k : Nat) (z : X), Numeral Q e f k.succ z ∧ Plus Q e f x y z) ?_ ?_ m y hy
  · exact fun _ hz => ⟨n,x,hx,p.plus_zero (axis hx) hz⟩
  · intro _ ih _ hnext
    obtain ⟨a,ha,hb⟩ := predecessor hnext
    obtain ⟨k,z,hz,hs⟩ := ih a ha
    obtain ⟨w,hw⟩ := p.sum_exists ho hs.1 (.inl rfl)
    exact ⟨k.succ,w,successor (n:=k.succ) hz hw,p.transport ho hs hb hw⟩

private theorem positive_product (p : PencilMoves Q e f) (ho : Origin Q o)
    (hx : Numeral Q e f n.succ x) (hy : Numeral Q e f m.succ y) :
    ∃ (k : Nat) (z : X), Numeral Q e f k.succ z ∧ Times Q e f x y z := by
  refine Nat.rec (motive := fun m => ∀ y, Numeral Q e f m.succ y →
    ∃ (k : Nat) (z : X), Numeral Q e f k.succ z ∧ Times Q e f x y z) ?_ ?_ m y hy
  · rintro _ ⟨a,ha,hs⟩
    have xr := axis hx
    have zero : Times Q e f x a a := ⟨x,e,p.on_axis xr ha,p.on_axis (.inl rfl) ha,xr⟩
    exact ⟨n,x,hx,p.transport_ray ho hs (p.plus_zero xr ha) zero⟩
  · intro m' ih _ hnext
    obtain ⟨a,ha,hb⟩ := predecessor (n:=m'.succ) hnext
    obtain ⟨k,z,hz,ht⟩ := ih a ha
    obtain ⟨l,w,hw,hs⟩ := positive_sum (n:=n) (m:=k.succ) p ho hx hz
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
  obtain ⟨a,ha,ar⟩ := numeral p ho c.den.succ
  obtain ⟨_,b,hb,t⟩ := positive_product p ho ha ha
  obtain ⟨k,w,hw,u⟩ := positive_product p ho hb hb
  let d := IntegerTerm.denominator c
  have hd : IntegerTerm.Draw Q e f d a := den_draw ha
  have hq : IntegerTerm.Draw Q e f (.mul d d) b := ⟨a,hd,a,hd,t⟩
  have vanish (m : Int) :
      let v : IntegerTerm := .mul (.lit m) d
      IntegerTerm.Draw Q e f (.mul (.sub v v) (.sub v v)) o := by
    obtain ⟨z,hz,zr⟩ := literal p ho m
    obtain ⟨j,hj⟩ := p.product_exists r pr zr ar
    have hv : IntegerTerm.Draw Q e f (.mul (.lit m) d) j := ⟨z,hz,a,hd,hj⟩
    have hg := p.on_axis (zero_axis ho) ho
    have times : Times Q e f o o o := ⟨o,e,hg,p.on_axis (.inl rfl) ho,zero_axis ho⟩
    have dz := p.plus_zero (PencilMoves.product_axis hj) ho
    exact ⟨o,⟨j,hv,j,hv,dz⟩,o,⟨j,hv,j,hv,dz⟩,times⟩
  obtain ⟨v,hv,vr⟩ := numeral p ho n.succ
  obtain ⟨z,hz⟩ := p.make e v (.inl rfl) vr
  have zero : Times Q e f o v o := ⟨o,z,p.on_axis (zero_axis ho) ho,hz,zero_axis ho⟩
  exact ⟨o,⟨o,⟨o,vanish c.re,o,vanish c.im,p.plus_zero (zero_axis ho) ho⟩,
    v,den_draw hv,zero⟩,w,⟨b,hq,b,hq,u⟩,k,w,hw,p.commute ho (p.plus_zero (axis hw) ho)⟩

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
      obtain ⟨v,hv,_⟩ := numeral p ho m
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

/-- The unit-denominator codes of the two terms agree by the point
graphs for zero, one and the opposite unit. -/
theorem square : ∃ j, Opposite Q e f e j ∧ Times Q e f i i j := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have er : Radial Q e e := .inl rfl
  have oe := p.commute ho (p.plus_zero er ho)
  obtain ⟨j,hj⟩ := p.solve ho er (zero_axis ho)
  have opp : Opposite Q e f e j := ⟨o,ho,hj⟩
  have jr := ((p.vertical ho).mpr hj).axes.2.1
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  obtain ⟨k,hk⟩ := p.product_exists r pr ir ir
  have one : Numeral Q e f 1 e := ⟨o,ho,oe⟩
  have den : IntegerTerm.Draw Q e f (.add (.nat 0) .one) e := den_draw one
  have oo : Times Q e f o o o :=
    ⟨o,e,p.on_axis (zero_axis ho) ho,p.on_axis er ho,zero_axis ho⟩
  have eo : Times Q e f e o o := ⟨e,e,p.on_axis er ho,p.on_axis er ho,er⟩
  have ot := p.times_one r (zero_axis ho)
  have et := p.times_one r er
  have jt := p.times_one r jr
  let c : GaussianCode := ⟨Int.negSucc 0,0,0⟩
  have imag : PointCode.Imag Q e f ⟨0,1,0⟩ :=
    ⟨⟨o,⟨o,ho,e,rfl,ot⟩,o,ho,e,den,ot⟩,⟨e,⟨e,one,e,rfl,et⟩,e,rfl,e,den,et⟩⟩
  have unit : PointCode.One Q e f ⟨1,0,0⟩ := ⟨imag.2,imag.1⟩
  have minus : IntegerReading Q e f (.negSucc 0) j := ⟨e,one,opp⟩
  have zero := p.plus_zero (zero_axis ho) ho
  have neg : PointCode.Neg Q e f ⟨1,0,0⟩ c :=
    ⟨⟨j,⟨j,minus,e,den,jt⟩,j,⟨e,one,opp⟩,e,den,jt⟩,
      ⟨o,⟨o,ho,e,den,ot⟩,o,⟨o,ho,o,ho,zero⟩,e,den,ot⟩⟩
  have mul : PointCode.Mul Q e f ⟨0,1,0⟩ ⟨0,1,0⟩ c :=
    ⟨⟨j,⟨j,minus,e,⟨e,den,e,den,et⟩,jt⟩,
      j,⟨o,⟨o,ho,o,ho,oo⟩,e,⟨e,one,e,one,et⟩,hj⟩,e,den,jt⟩,
      ⟨o,⟨o,ho,e,⟨e,den,e,den,et⟩,ot⟩,
      o,⟨o,⟨o,ho,e,one,ot⟩,o,⟨e,one,o,ho,eo⟩,zero⟩,e,den,ot⟩⟩
  have code_j : PointEncoded Q e f i c j :=
    ⟨.neg .one,⟨_,unit,neg⟩,e,rfl,opp⟩
  have code_k : PointEncoded Q e f i c k :=
    ⟨.mul .imag .imag,⟨_,_,imag,imag,mul⟩,i,rfl,i,rfl,hk⟩
  exact ⟨j,opp,h.code_unique code_k code_j ▸ hk⟩

#print axioms self_near
#print axioms code_unique
#print axioms square
end Concise.NativeIncidenceDiagram.LocalBook.Three
