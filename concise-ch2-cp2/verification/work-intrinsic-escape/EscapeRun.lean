import EscapeRunBase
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
namespace Escape

open NativeIncidencePlane (Numeral)
open NativeIncidenceDiagram (GaussianCode PointEncoded PositiveMark)
open ContactsTest (paired_of_twin)
variable {P : Pt Extension → Pt Extension → Prop} {i : Pt Extension}

theorem positive_num (eq : Equivalent Q P) {n : Nat} (hn : 0 < n) :
    PositiveMark P pe pf (realPt (num n)) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k => exact ⟨k,real_numeral eq k.succ⟩

/- The residual speed bound is a positive rational. Its denominator
   and numerator already occur as marks on the same ray. -/
theorem real_near (eq : Equivalent Q P) (b₀ : Basis.Basic P pe pf i)
    {x y : Ground} {n a b : Nat} (ha : 0<a) (hb : 0<b)
    (gap : num b * ((x + -y)*(x + -y)*num (n+1)) + num a = num b) :
    Flow.Near P pe (realPt x) (realPt y) (realPt (num (n+1))) := by
  let t := x + -y
  let w := t*t*num (n+1)
  let r := 𝟙 + -w
  have diff : y+t=x := by unfold t; rw [add_left_comm,addN,add0]
  have last : w+r=𝟙 := by unfold r; rw [add_left_comm,addN,add0]
  have den : num b * r = num a := by
    apply add_cancel (a:=num b*w)
    rw [← mulD,last,mul1]
    exact gap.symm
  have p := real_spine eq
  have plus := p.incidence.projective_plus p.moves
  have times := p.incidence.projective_times p.moves
  have sub := real_plus eq y t
  rw [diff] at sub
  have endAdd := real_plus eq w r
  rw [last] at endAdd
  have mul := real_times eq (num b) r
  rw [den] at mul
  have star := (projective_star_iff p).mpr (adjoint_conjugate p
    (move_tests (model_tests Extension) eq).1.geometry.anchor (real_adjoint eq t))
  exact ⟨realPt t,realPt (t*t),realPt w,realPt r,(plus _ _ _).mpr sub,
    ⟨_,star,(times _ _ _).mpr (real_times eq t t)⟩,
    (times _ _ _).mpr (real_times eq (t*t) (num (n+1))),
    (b₀.positive_iff _).mpr ⟨_,_,positive_num eq hb,positive_num eq ha,mul⟩,
    (plus _ _ _).mpr endAdd⟩

theorem rational_encoded (eq : Equivalent Q P) (b₀ : Basis.Basic P pe pf i)
    {p d : Nat} {x : Ground} (hd : 0 < d) (hx : num d*x = num p) :
    PointEncoded P pe pf i ⟨.ofNat p,0,d.pred⟩ (realPt x) := by
  have h := real_spine eq
  have den : Numeral P pe pf d.pred.succ (realPt (num d)) := by
    rw [Nat.succ_pred_eq_of_pos hd]
    exact real_numeral eq d
  have product := real_times eq (num d) x
  rw [hx] at product
  obtain ⟨_,ci,_⟩ := b₀.imag_unit
  exact Basis.complete b₀ ⟨realPt (num p),po,realPt (num d),po,realPt (num p),
    real_numeral eq p,h.origin,den,b₀.times_zero ci.1 h.origin,
    b₀.panel.moves.plus_zero (real_adjoint eq (num p)).radial h.origin,product⟩

theorem rational_speed (eq : Equivalent Q P) (b₀ : Basis.Basic P pe pf i)
    {u : Nat → Ground} {U : Pt Extension → Pt Extension → Prop}
    (disp : Basis.Displays P pe pf (fun n => realPt (u n)) U)
    (fast : ∀ n r s : Nat, n ≤ r → n ≤ s → ∃ a b : Nat, 0<a ∧ 0<b ∧
      num b * ((u r + -u s)*(u r + -u s)*num (n+1)) + num a = num b) :
    Flow.FastGraph P pe U := by
  intro j v w mj mv mw jv jw x y vx wy k step
  obtain ⟨n,hj⟩ := (Basis.mark_iff_numeral b₀ j).mp mj
  obtain ⟨r,hv⟩ := (Basis.mark_iff_numeral b₀ v).mp mv
  obtain ⟨s,hw⟩ := (Basis.mark_iff_numeral b₀ w).mp mw
  have hk : Numeral P pe pf (n+1) k := ⟨_,hj,(b₀.panel.plus_iff _ _ _).mp step⟩
  have key := (Axis.numeral_iff b₀.frame hk (real_numeral eq (n+1))).mpr rfl
  obtain ⟨_,_,ha,hb,gap⟩ :=
    fast n r s ((Basis.later_iff b₀ hj hv).mp jv) ((Basis.later_iff b₀ hj hw).mp jw)
  rw [key,← (disp hv x).mp vx,← (disp hw y).mp wy]
  exact real_near eq b₀ ha hb gap

theorem rational_run (eq : Equivalent Q P) (p d : Nat → Nat) (hd : ∀ n, 0 < d n)
    (u : Nat → Ground) (hu : ∀ n, num (d n)*u n = num (p n))
    (fast : ∀ n r s : Nat, n ≤ r → n ≤ s → ∃ a b : Nat, 0<a ∧ 0<b ∧
      num b * ((u r + -u s)*(u r + -u s)*num (n+1)) + num a = num b) :
    ∃ U, PairedRun P pe pf U ∧ ∀ n, U (realPt (num n)) (realPt (u n)) := by
  obtain ⟨i,gen,b₀⟩ := real_basic eq
  let C : Nat → GaussianCode := fun n => ⟨.ofNat (p n),0,(d n).pred⟩
  have vals : Realizes P pe pf i C (fun n => realPt (u n)) :=
    fun n => rational_encoded eq b₀ (hd n) (hu n)
  obtain ⟨U,pr,idx⟩ := Basis.trace_of_stream b₀ C
  have disp : Basis.Displays P pe pf (fun n => realPt (u n)) U :=
    (Basis.displays_iff b₀ idx).mpr vals
  have twin := gap_twin (model_tests Extension) eq (model_twin Extension)
  exact ⟨U,⟨i,gen,pr,rational_speed eq b₀ disp fast,
    paired_of_twin twin (Basis.printed_live b₀ idx vals)⟩,
    fun n => (disp (real_numeral eq n) _).mpr rfl⟩

#print axioms positive_num
#print axioms real_near
#print axioms rational_encoded
#print axioms rational_speed
#print axioms rational_run
end Escape
end Concise.FieldModel

