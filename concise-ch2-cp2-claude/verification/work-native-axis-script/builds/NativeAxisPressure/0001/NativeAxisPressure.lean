import NativeAxisMarks

/-! A returning unit step would make a denominator vanish. The same
code would then describe both the origin and the unit, and every
alternating sequence of these points would pass the rapidity tests.
Convergence and the test for addition force the two points to agree. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times Numeral)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i o : X}

/-- Build the index and its immediate successor together on the axis. -/
private theorem consecutive (p : PencilMoves Q e f) (ho : Origin Q o) (m : Nat) :
    ∃ x y, Numeral Q e f m x ∧ Plus Q e f x e y := by
  refine Nat.rec (motive := fun k => ∃ x y, Numeral Q e f k x ∧ Plus Q e f x e y)
    ⟨o,e,ho,p.commute ho (p.plus_zero (.inl rfl) ho)⟩ ?_ m
  rintro k ⟨x,y,hx,s⟩
  obtain ⟨_,t⟩ := p.sum_exists ho s.1 (.inl rfl)
  exact ⟨y,_,⟨x,hx,s⟩,t⟩

private theorem rapid_pair (p : PencilMoves Q e f) (r : Reflection Q e f i)
    {n : Nat} (g : Numeral Q e f n.succ o) (ho : Origin Q o)
    (a : Nat → X) (ha : ∀ m, a m=o ∨ a m=e) : PointRapid Q e f i a := by
  let c : GaussianCode := ⟨0,0,n⟩
  have unit : Radial Q e e := .inl rfl
  have plus := p.plus_zero (zero_axis ho) ho
  have mul : Times Q e f o o o :=
    ⟨o,e,p.on_axis (zero_axis ho) ho,p.on_axis unit ho,zero_axis ho⟩
  have den : IntegerTerm.Draw Q e f (PointCode.den c) o := by
    obtain ⟨x,hx,s⟩ := g
    exact ⟨x,hx,e,rfl,s⟩
  have z : IntegerTerm.Draw Q e f (.mul (.lit 0) .one) o :=
    ⟨o,ho,e,rfl,p.times_one r (zero_axis ho)⟩
  have test : IntegerTerm.Equal Q e f (.mul (.lit 0) .one) (.mul (.nat 0) (PointCode.den c)) :=
    ⟨o,z,o,ho,o,den,mul⟩
  refine ⟨fun _ => c,fun m => ?_,fun m _ _ _ _ => ?_⟩
  · rcases ha m with eq|eq
    · exact ⟨.zero,⟨test,test⟩,eq.symm ▸ ho⟩
    · exact ⟨.one,⟨⟨o,z,e,rfl,o,den,p.one_times (zero_axis ho)⟩,test⟩,eq⟩
  · let t : IntegerTerm := .mul (.lit 0) (PointCode.den c)
    have v : IntegerTerm.Draw Q e f t o := ⟨o,ho,o,den,mul⟩
    have d : IntegerTerm.Draw Q e f (.sub t t) o := ⟨o,v,o,v,plus⟩
    have s : IntegerTerm.Draw Q e f (.mul (.sub t t) (.sub t t)) o := ⟨o,d,o,d,mul⟩
    have q : IntegerTerm.Draw Q e f (.mul (PointCode.den c) (PointCode.den c)) o :=
      ⟨o,den,o,den,mul⟩
    obtain ⟨x,y,hx,inc⟩ := consecutive p ho m
    obtain ⟨w,hw⟩ := p.make e y unit inc.1
    have vanish : Times Q e f o y o := ⟨o,w,p.on_axis (zero_axis ho) ho,hw,zero_axis ho⟩
    exact ⟨o,⟨o,⟨o,s,o,s,plus⟩,y,⟨x,hx,e,rfl,inc⟩,vanish⟩,o,⟨o,q,o,q,mul⟩,n,o,g,plus⟩

private def phase : Nat → Bool := Nat.rec true (fun _ b => !b)

theorem no_return (h : Pressure Q e f i) : NoReturn Q e f := by
  intro x o mx inc ho
  have p := h.moves
  obtain ⟨n,hx⟩ := mx.numeral
  have rapid := rapid_pair p h.reflection (n:=n) ⟨x,hx,inc⟩ ho
  let seq := fun m => if phase m then o else e
  obtain ⟨z,hz⟩ := h.limits.finish (rapid seq (fun m => by
    unfold seq
    split
    · exact .inl rfl
    · exact .inr rfl))
  have stable (a : X) (alt : a=o ∨ a=e) : PointRapidTo Q e f i (fun _ => a) a :=
    ⟨rapid _ (fun _ => alt),fun _ _ => ⟨0,fun _ _ => .inl rfl⟩⟩
  have common (a : X) (alt : a=o ∨ a=e) (ra : Radial Q e a) : a=z := by
    have tends : PointTends Q e f i (fun _ => a) z := by
      intro c hc
      obtain ⟨m,hm⟩ := hz c hc
      obtain ⟨u,v,hu,step⟩ := consecutive p ho m
      have first := hm m ⟨u,hu,u,hu,.inl rfl⟩
      have one := p.commute ho (p.plus_zero (.inl rfl) ho)
      have second := hm m.succ ⟨u,hu,v,⟨u,hu,step⟩,.inr ⟨0,e,⟨o,ho,one⟩,step⟩⟩
      have occ : a=seq m ∨ a=seq m.succ := by
        change a=(if phase m then o else e) ∨ a=(if !phase m then o else e)
        cases phase m
        · exact alt.symm
        · exact alt
      exact ⟨m,fun _ _ => occ.elim (fun eq => eq.symm ▸ first) (fun eq => eq.symm ▸ second)⟩
    have plus := p.plus_zero ra ho
    have moved := h.limits.plus (stable a alt) (stable o (.inl rfl))
      ⟨(stable a alt).1,tends⟩ (fun _ => plus)
    exact p.single ho plus moved
  have eq := (common o (.inl rfl) (zero_axis ho)).trans (common e (.inr rfl) (.inl rfl)).symm
  exact p.unit_from_reflection h.reflection (eq ▸ ho)

theorem from_pressure (h : Pressure Q e f i) : Frame Q e f i :=
  ⟨h.no_box,h.moves,h.reflection,h.projection,no_return h⟩

#print axioms consecutive
#print axioms rapid_pair
#print axioms phase
#print axioms no_return
#print axioms from_pressure
end Concise.NativeIncidenceDiagram.LocalBook.Axis
