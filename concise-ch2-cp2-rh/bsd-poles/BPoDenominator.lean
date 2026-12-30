import BPoOddSquare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- At a pole the odd row H = b³y² from the cleared equation
    also reads a rational square, bH = (b²y)². -/
theorem bpo_denominator (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (live : BULive Q e o A B x) (hb : Whole Q e o b) (eb : BPEven Q e o n b)
    (bx : am_mul Q e o b x a) (ha : Whole Q e o a) (oa : ¬ BPEven Q e o n a) :
    ∃ H s, Whole Q e o H ∧ ¬ BPEven Q e o n H ∧ am_mul Q e o b H s ∧ BPSquare Q e o s := by
  obtain ⟨y,pt⟩ := live
  obtain ⟨L,C,Y,H,bb,bL,yy,CY,hH,oH,_⟩ := bpo_tangent_scale w prime hA hB pt hb eb bx ha oa
  have rb := ad_axis w bx
  obtain ⟨R,bC,_⟩ := am_total w rb C
  obtain ⟨s,bH,_⟩ := am_total w rb H
  obtain ⟨r,Ly,_⟩ := am_total w (am_closed w bb rb) y
  exact ⟨H,s,hH,oH,bH,r,zr_mul w (zr_whole w (whole_mul w hb hb bb)) pt.2.1 Ly,
    rr_square_product w (am_compose w bb bL bC) yy Ly (am_compose w bC CY bH)⟩

/-- Multiplying the two square readings cancels the initial
    denominator squared. The remaining factor on d is odd. -/
theorem bpo_ratio_square (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (live : BULive Q e o A B x) (hd : rc_count Q e o d)
    (hit : BPoRatio Q e o A B n x d) :
    ∃ m p, Whole Q e o m ∧ ¬ BPEven Q e o n m ∧ am_mul Q e o d m p ∧ BPSquare Q e o p := by
  obtain ⟨z,b,a,c,t,u,v,xz,hb,eb,bx,ha,oa,hc,oc,bd,tc,uz,hv,ov⟩ := hit
  have atZ := xz _ (bu_live_closed w) (fun _ h => h.elim) live
  have hu := whole_mul w (whole_mul w hb (.inl hd) bd) hc tc
  have eu := bp_even_times w (bp_even_times w eb (.inl hd) bd) hc tc
  obtain ⟨H,s,hH,oH,bH,y,ry,yy⟩ := bpo_denominator w prime hA hB live hb eb bx ha oa
  obtain ⟨J,l,hJ,oJ,uJ,r,rr,rr'⟩ := bpo_denominator w prime hA hB atZ hu eu uz hv ov
  have rb := ad_axis w bx
  have rd := cd_axis w hd
  have rh := am_star_axis w (whole_real w hH)
  obtain ⟨j,cJ,_⟩ := am_total w (am_star_axis w (whole_real w hc)) J
  obtain ⟨m,Hj,_⟩ := am_total w rh j
  obtain ⟨q,dj,_⟩ := am_total w rd j
  obtain ⟨p,Hq,_⟩ := am_total w rh q
  have dm := packet_commute w Hj dj Hq
  have hj := whole_mul w hc hJ cJ
  have oj := bp_odd_product w prime hc hJ oc oJ cJ
  have bq := bhc_assoc w bd dj (bhc_assoc w tc cJ uJ)
  obtain ⟨B,bb,_⟩ := am_total w rb b
  obtain ⟨S,sl,_⟩ := am_total w (am_closed w yy (ad_axis w yy)) l
  obtain ⟨U,yr,_⟩ := am_total w (zr_axis w ry) r
  have UU := rr_square_product w yy rr' yr sl
  have nb : ¬ SameRow Q b o := fun bo => oa
    (bhc_signed (cd_zero w prime.1 ((am_zero w bx).mpr (.inl bo))))
  exact ⟨m,p,whole_mul w hH hj Hj,bp_odd_product w prime hH hj oH oj Hj,dm,
    bp_square_distance w (zr_whole w hb) (zr_mul w ry rr yr) nb bb
      (aq_quad w bH bq bb Hq sl) UU⟩

#print axioms bpo_denominator
#print axioms bpo_ratio_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
