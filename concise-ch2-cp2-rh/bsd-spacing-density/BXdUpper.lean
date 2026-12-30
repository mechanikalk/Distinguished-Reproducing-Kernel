import BXdRaw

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- Multiplication by the actual survivor count bounds both parts of
    the scan. The first uses disjointness and the second uses the number
    of divisors met through this endpoint. -/
theorem bxd_upper (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hn : rc_count Q e o n)
    (hc : rc_count Q e o c) (hb : rc_count Q e o b) (hi : rc_count Q e o i)
    (base : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m)
    (scan : BOScan Q e o (BXdPrice Q e o t) o n h)
    (cnt : BOScan Q e o (BXdDiv Q e o t) o n s)
    (save : ∀ x y z q, am_mul Q e o c s x → am_mul Q e o m x y →
      am_mul Q e o t i q → am_mul Q e o q n z → Within Q e o y z)
    (sq : am_mul Q e o n n a) (cn : am_mul Q e o c n d) (td : am_mul Q e o t d g)
    (tb : am_mul Q e o t b p) (ia : am_mul Q e o i a j) (tj : am_mul Q e o t j q)
    (hb' : am_mul Q e o h b A) (sg : am_mul Q e o s g B) (AB : IntrinsicSum Q A B E)
    (pq : IntrinsicSum Q p q J) (mE : am_mul Q e o m E x) (tJ : am_mul Q e o t J y) :
    Within Q e o x y := by
  have hm := (bge_scan w ht nt base).1
  have hh : rc_count Q e o h := by
    refine bsz_div_scan w ?_ scan
    rintro _ _ _ _ (⟨_,hq,_⟩|⟨_,qo⟩)
    · exact hq
    exact rc_null qo
  have hs : rc_count Q e o s := by
    refine bsz_div_scan w ?_ cnt
    rintro _ _ _ _ (⟨_,ze⟩|⟨_,zo⟩)
    · exact count_move w (count_one w) (am_rev ze)
    exact rc_null zo
  obtain ⟨u,_,mh⟩ := cd_mul w hm hh
  obtain ⟨v,_,tt⟩ := cd_mul w ht ht
  obtain ⟨X₁,mA,_⟩ := am_total w (cd_axis w hm) A
  obtain ⟨X₂,mB,_⟩ := am_total w (cd_axis w hm) B
  obtain ⟨Y₁,tp,_⟩ := am_total w (cd_axis w ht) p
  obtain ⟨Y₂,tq,_⟩ := am_total w (cd_axis w ht) q
  have first := be_mono w hb (bxd_price w ht nt hn base scan mh tt)
    (aq_comm w (am_compose w mh hb' mA) (cd_axis w hb))
    (aq_comm w (am_compose w tt tb tp) (cd_axis w hb))
  obtain ⟨l,hl,cs⟩ := cd_mul w hc hs
  obtain ⟨r,_,ml⟩ := cd_mul w hm hl
  obtain ⟨k,hk,ti⟩ := cd_mul w ht hi
  obtain ⟨z,_,kn⟩ := cd_mul w hk hn
  obtain ⟨N,hN,tn⟩ := cd_mul w ht hn
  have cg := packet_commute w tn cn td
  have lN := am_compose w (aq_comm w cs (cd_axis w hs)) cg sg
  have ka := am_compose w ti ia tj
  obtain ⟨D',_,tk⟩ := cd_mul w ht hk
  have second := be_mono w hN (save l r z k cs ml ti kn)
    (aq_comm w (am_compose w ml lN mB) (cd_axis w hN))
    (bop_grid w tk sq tn kn (am_compose w tk ka tq))
  exact bds_harmonic_add w first second (ag_distrib w AB mA mB mE) (ag_distrib w pq tp tq tJ)

#print axioms bxd_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
