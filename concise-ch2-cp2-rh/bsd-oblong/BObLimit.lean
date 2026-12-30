import BObBase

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

/-- The edge and the signed double total differ, after a common
    scaling, by at most twice the scaled first sum of magnitudes.
    The same cutoff for that first sum suffices in both directions. -/
theorem bob_limit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o (BSmSize Q e o G))
    (balance : ∀ r c z y h u v, rc_count Q e o r → ¬ SameRow Q r o →
      BObEdge Q e o G r c z → BOTotal Q e o G r y →
      BOScan Q e o (BSmSize Q e o G) o r h → am_mul Q e o c y u →
      am_mul Q e o c h v → ∀ j, IntrinsicSum Q v v j → BCnGap Q e o u z j)
    (supply : ∀ r, rc_count Q e o r → ¬ SameRow Q r o → ∃ c z, BObEdge Q e o G r c z)
    (valid : ∀ r c z, rc_count Q e o r → ¬ SameRow Q r o → BObEdge Q e o G r c z →
      rc_count Q e o c ∧ ¬ SameRow Q c o ∧ Whole Q e o z) :
    BOThin Q e o G ↔ BObSmall Q e o G := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have same : ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ m a, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ rc_count Q e o a ∧
        ∀ r c z y Y Z R b, rc_count Q e o r → ¬ SameRow Q r o → Within Q e o a r →
          BObEdge Q e o G r c z → BOTotal Q e o G r y →
          am_mul Q e o m y Y → am_mul Q e o m z Z → am_mul Q e o r r R →
          am_mul Q e o c R b →
          (Box Q e o Y R → ∀ u, am_mul Q e o k z u → Box Q e o u b) ∧
          (Box Q e o Z b → ∀ u, am_mul Q e o k y u → Box Q e o u R) := by
    intro k hk nk
    obtain ⟨m,hm,pk⟩ := cd_mul w hp hk
    have nm := aq_live w pk np nk
    obtain ⟨q,hq,pm⟩ := cd_mul w hp hm
    obtain ⟨a,ha,late⟩ := small q hq (aq_live w pm np nm)
    refine ⟨m,a,hm,nm,ha,?_⟩
    intro r c z y Y Z R b hr nr ar edge read my mz rr cR
    obtain ⟨hc,nc,hz⟩ := valid r c z hr nr edge
    have hR := count_mul w hr hr rr
    have hb := count_mul w hc hR cR
    have hy := bo_signed w (bo_sum_data w data) read
    obtain ⟨h,scan⟩ := bo_exists w (bmag_size_data w data) (rc_null am_refl) hr
    obtain ⟨u,cy,_⟩ := am_total w (cd_axis w hc) y
    obtain ⟨v,ch,_⟩ := am_total w (cd_axis w hc) h
    obtain ⟨j,vv⟩ := plus v v
    have gap := balance r c z y h u v hr nr edge read scan cy ch j vv
    obtain ⟨H,qh,_⟩ := am_total w (cd_axis w hq) h
    obtain ⟨J,cH,_⟩ := am_total w (cd_axis w hc) H
    have qv := packet_commute w ch qh cH
    have mj := bhc_assoc w (aq_comm w pm (cd_axis w hm)) ((ri_double w two).mpr vv) qv
    have Jb := bk_upper w (bq_box_mul w (be_self w hc) (late r h H R hr nr ar scan qh rr) cH cR)
    obtain ⟨U,cY,_⟩ := am_total w (cd_axis w hc) Y
    have mu := packet_commute w cy my cY
    obtain ⟨g,Zg,err⟩ := bcn_gap_scale w gap (be_self w hm) mu mz mj
    have cost := be_extent w Jb err
    constructor
    · intro smallY t kz
      have smallU := bq_box_mul w (be_self w hc) smallY cY cR
      exact bb_middle_half w two hk pk hz hb kz mz (fun _ bb =>
        bq_box_diff w smallU cost Zg bb)
    intro smallZ t ky
    obtain ⟨T,ct,_⟩ := am_total w (cd_axis w hc) t
    exact be_drop w hc nc hR (whole_mul w (.inl hk) hy ky) ct cR
      (bb_middle_half w two hk pk (whole_mul w (.inl hc) hy cy) hb
        (packet_commute w cy ky ct) mu (fun _ bb => be_plus w smallZ cost Zg bb))
  constructor
  · intro thin k hk nk
    obtain ⟨m,a,hm,nm,ha,pass⟩ := same k hk nk
    obtain ⟨d,hd,early⟩ := thin m hm nm
    obtain ⟨i,hi,after⟩ := bb_middle_after w ha hd
    refine ⟨i,hi,?_⟩
    intro r c z u R b hr nr ir edge kz rr cR
    obtain ⟨ar,dr,_⟩ := after r ir
    obtain ⟨y,read⟩ := (bo_sum_data w (bo_sum_data w data)).1 r hr nr
    obtain ⟨Y,my,_⟩ := am_total w (cd_axis w hm) y
    obtain ⟨Z,mz,_⟩ := am_total w (cd_axis w hm) z
    exact (pass r c z y Y Z R b hr nr ar edge read my mz rr cR).1
      (early r y Y R hr nr dr read my rr) u kz
  intro thin k hk nk
  obtain ⟨m,a,hm,nm,ha,pass⟩ := same k hk nk
  obtain ⟨d,hd,early⟩ := thin m hm nm
  obtain ⟨i,hi,after⟩ := bb_middle_after w ha hd
  refine ⟨i,hi,?_⟩
  intro r y u R hr nr ir read ky rr
  obtain ⟨ar,dr,_⟩ := after r ir
  obtain ⟨c,z,edge⟩ := supply r hr nr
  obtain ⟨b,_,cR⟩ := cd_mul w (valid r c z hr nr edge).1 (count_mul w hr hr rr)
  obtain ⟨Y,my,_⟩ := am_total w (cd_axis w hm) y
  obtain ⟨Z,mz,_⟩ := am_total w (cd_axis w hm) z
  exact (pass r c z y Y Z R b hr nr ar edge read my mz rr cR).2
    (early r c z Z R b hr nr dr edge mz rr cR) u ky

#print axioms bob_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
