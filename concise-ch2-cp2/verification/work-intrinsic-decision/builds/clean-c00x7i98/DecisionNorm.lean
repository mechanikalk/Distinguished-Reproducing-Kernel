import DecisionThree

/- The local norm test at the third mark forces a missing finite
   drawing. Clear the actual denominator read on the axis. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral)
open PencilMoves (drawn_axis product_axis)

theorem literal_square_index (h : Three Q e f i) (lit : LiteralPoint Q e f x) :
    ∃ n u, Numeral Q e f (n*n) u ∧ Times Q e f x x u := by
  have b := Basis.basic_of_three h
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  rcases h.signed_cases lit with ox|⟨n,nx⟩|⟨a,⟨n,na⟩,_,ho,op⟩
  · exact ⟨0,x,ox,b.times_zero (zero_axis ox) ox⟩
  · exact ⟨n.succ,b.numeral_mul nx nx⟩
  have rx := h.signed_axis lit
  have ra := NativeIncidenceDiagram.numeral_radial na
  obtain ⟨_,xx⟩ := p.product_exists r pr rx rx
  obtain ⟨_,xa⟩ := p.product_exists r pr rx ra
  obtain ⟨_,num,aa⟩ := b.numeral_mul na na
  have l := p.left_dist r pr h.no_box op xx xa (b.times_zero rx ho)
  have k := p.left_dist r pr h.no_box op (h.drawing_comm xa) aa (b.times_zero ra ho)
  exact ⟨n.succ,_,num,p.cancel ho (p.commute ho l) k ▸ xx⟩

theorem code_norm_equation (h : Three Q e f i) {C : GaussianCode} {n : Nat}
    (view : Basis.CodeView Q e f i C x) (norm : NormGraph Q e f x z)
    (num : Numeral Q e f n z) :
    ∃ a b, a*a + b*b = n * (C.den.succ * C.den.succ) := by
  have base := Basis.basic_of_three h
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,_,d,_,s,rr,ii,den,ib,sum,dx⟩ := view
  obtain ⟨a,_,ua,aa⟩ := literal_square_index h ⟨_,rr⟩
  obtain ⟨b,_,ub,bb⟩ := literal_square_index h ⟨_,ii⟩
  obtain ⟨_,lhs,ab⟩ := base.numeral_add ua ub
  have ns := h.imag_norm (h.signed_fixed ⟨_,rr⟩) (h.signed_fixed ⟨_,ii⟩) ib sum aa bb ab
  obtain ⟨w,ww,dd⟩ := base.numeral_mul den den
  have nd : NormGraph Q e f d w := ⟨d,h.mark_conj ⟨C.den,den⟩,dd⟩
  have scaled := norm_times h norm nd ns (h.drawing_comm dx)
  obtain ⟨_,rhs,nw⟩ := base.numeral_mul num ww
  exact ⟨a,b,(Axis.numeral_iff base.frame lhs rhs).mp ((p.full_rays r pr).single scaled nw)⟩

theorem outside_codes (h : Three Q e f i) (num : Numeral Q e f 3 z)
    (nx : NormGraph Q e f x z) (C : GaussianCode) : ¬ Basis.CodeView Q e f i C x := by
  intro view
  obtain ⟨a,b,bad⟩ := code_norm_equation h view nx num
  exact no_norm_three a b _ (Nat.succ_pos _) bad

#print axioms literal_square_index
#print axioms code_norm_equation
#print axioms outside_codes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
