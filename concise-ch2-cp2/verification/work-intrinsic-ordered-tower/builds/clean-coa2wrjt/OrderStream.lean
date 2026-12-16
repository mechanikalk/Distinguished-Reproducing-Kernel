import OrderDraw

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Mesh

open NativeIncidencePlane (Numeral)
open NativeIncidenceDiagram (GaussianCode PointEncoded IntegerReading)
variable {F : Type} [Fld F]

open NativeIncidenceDiagram (PositiveMark)
open ContactsTest (paired_of_twin)

theorem stream_times (fix : ∀ x : F, x†=x) (a b : F) :
    letI := Cplx.field fix
    ∀ P : Pt (Cplx F) → Pt (Cplx F) → Prop, Equivalent Q P →
      Times P pe pf (Cplx.ofReal a,𝟘) (Cplx.ofReal b,𝟘) (Cplx.ofReal (a*b),𝟘) := by
  letI := Cplx.field fix
  intro P eq
  have t := ray_times eq (Cplx.ofReal a) (Cplx.mk b 𝟘)
  rw [draw_scalar fix,mul_zero] at t
  exact t

/- A strictly positive rational residual in the field gives exactly
   the two positive marks required by the relational speed test. -/
theorem stream_near (fix : ∀ x : F, x†=x)
    {x y : F} {n a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (gap : count F b * ((x + -y)*(x + -y)*count F (n+1)) + count F a = count F b) :
    letI := Cplx.field fix
    ∀ P : Pt (Cplx F) → Pt (Cplx F) → Prop, Equivalent Q P →
    Basis.Basic P pe pf (Cplx.i F,𝟘) →
      Flow.Near P pe (Cplx.ofReal x,𝟘) (Cplx.ofReal y,𝟘) (Cplx.ofReal (count F (n+1)),𝟘) := by
  letI := Cplx.field fix
  intro P eq h
  let t := x + -y
  let w := t*t*count F (n+1)
  let r := 𝟙 + -w
  have diff : y+t=x := by unfold t; rw [add_left_comm,addN,add0]
  have last : w+r=𝟙 := by unfold r; rw [add_left_comm,addN,add0]
  have den : count F b * r = count F a := by
    apply add_cancel (a:=count F b*w)
    rw [← mulD,last,mul1]
    exact gap.symm
  have p := (move_tests (model_tests (Cplx F)) eq).1.geometry.spine
  have plus := p.incidence.projective_plus p.moves
  have times := p.incidence.projective_times p.moves
  have sub := draw_plus fix y t P eq
  rw [diff] at sub
  have endAdd := draw_plus fix w r P eq
  rw [last] at endAdd
  have mul := stream_times fix (count F b) r P eq
  rw [den] at mul
  have sq := ray_norm eq (Cplx.ofReal t)
  have same : Cplx.ofReal t * (Cplx.ofReal t)† = Cplx.ofReal (t*t) := by
    have cn : Cplx.ofReal t * (Cplx.ofReal t)† =
        Cplx.ofReal (Cplx.norm (Cplx.ofReal t)) := Cplx.norm_eq _
    rw [cn]
    change Cplx.ofReal (t*t + 𝟘*𝟘) = Cplx.ofReal (t*t)
    rw [mul_zero,add0]
  rw [same] at sq
  have mark {k : Nat} (hk : 0 < k) : PositiveMark P pe pf (Cplx.ofReal (count F k),𝟘) := by
    refine ⟨k.pred,?_⟩
    rw [Nat.succ_pred_eq_of_pos hk]
    exact draw_count fix k P eq
  exact ⟨_,_,_,_,(plus _ _ _).mpr sub,sq,
    (times _ _ _).mpr (stream_times fix (t*t) (count F (n+1)) P eq),
    (h.positive_iff _).mpr ⟨_,_,mark hb,mark ha,mul⟩,(plus _ _ _).mpr endAdd⟩

#print axioms stream_times
#print axioms stream_near

/- The numerator and denominator sequences determine all the actual
   outputs. No choice of witnesses for the successive marks is needed. -/
theorem rational_run (fix : ∀ x : F, x†=x) :
    letI := Cplx.field fix
    ∀ {P : Pt (Cplx F) → Pt (Cplx F) → Prop}, Equivalent Q P →
    ∀ (p d : Nat → Nat), (∀ n, 0 < d n) →
    ∀ (u : Nat → F), (∀ n, count F (d n)*u n = count F (p n)) →
    (∀ n r s : Nat, n ≤ r → n ≤ s → ∃ a b : Nat, 0<a ∧ 0<b ∧
      count F b * ((u r + -u s)*(u r + -u s)*count F (n+1)) + count F a = count F b) →
    ∃ U, PairedRun P pe pf U ∧ ∀ n, U (Cplx.ofReal (count F n),𝟘) (Cplx.ofReal (u n),𝟘) := by
  letI := Cplx.field fix
  intro P eq p d hd u hu fast
  have tests := model_tests (Cplx F)
  have dp := move_tests tests eq
  have twin := gap_twin tests eq (model_twin (Cplx F))
  have gen := ray_generator eq (Cplx.i F) (Cplx.i_sq fix) (Cplx.i_conj fix)
  have turn := (generator_iff (twin_mobile dp twin)).mp gen
  have g := dp.1.geometry
  have h : Basis.Basic P pe pf (Cplx.i F,𝟘) :=
    ⟨turn.panel,Polar.no_return g.spine g.anchor,turn.turn⟩
  let C : Nat → GaussianCode := fun n => ⟨.ofNat (p n),0,(d n).pred⟩
  let pt := fun n => (Cplx.ofReal (u n),(𝟘 : Cplx F))
  have vals : Realizes P pe pf (Cplx.i F,𝟘) C pt := by
    intro n
    have real_part : count F ((d n).pred+1) * u n = signed F (.ofNat (p n)) := by
      rw [show (d n).pred+1 = d n from Nat.succ_pred_eq_of_pos (hd n)]
      exact hu n
    exact draw_gaussian fix (k:=0) (v:=𝟘) real_part (mul_zero _) P eq h
  obtain ⟨U,pr,idx⟩ := Basis.trace_of_stream h C
  have disp : Basis.Displays P pe pf pt U := (Basis.displays_iff h idx).mpr vals
  refine ⟨U,⟨_,gen,pr,?_,paired_of_twin twin (Basis.printed_live h idx vals)⟩,
    fun n => (disp (draw_count fix n P eq) _).mpr rfl⟩
  intro j v w mj mv mw jv jw x y vx wy k step
  obtain ⟨n,hj⟩ := (Basis.mark_iff_numeral h j).mp mj
  obtain ⟨r,hv⟩ := (Basis.mark_iff_numeral h v).mp mv
  obtain ⟨s,hw⟩ := (Basis.mark_iff_numeral h w).mp mw
  have hk : Numeral P pe pf (n+1) k := ⟨_,hj,(h.panel.plus_iff _ _ _).mp step⟩
  have key := (Axis.numeral_iff h.frame hk (draw_count fix (n+1) P eq)).mpr rfl
  obtain ⟨_,_,ha,hb,gap⟩ :=
    fast n r s ((Basis.later_iff h hj hv).mp jv) ((Basis.later_iff h hj hw).mp jw)
  rw [key,← (disp hv x).mp vx,← (disp hw y).mp wy]
  exact stream_near fix ha hb gap P eq h

#print axioms rational_run

end Mesh
end Concise.FieldModel
