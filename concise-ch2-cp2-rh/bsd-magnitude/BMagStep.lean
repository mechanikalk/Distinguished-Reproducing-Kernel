import BMagDouble
import BMagUpper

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
variable {u' v' : X}

/-- On a doubled harmonic interval and the corresponding quadrupled
    interval, compare the two gains at the same clearing. -/
theorem bmag_step (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (hh : BOData Q e o H) (hv : BOData Q e o V)
    (hl : rc_count Q e o l) (hr : rc_count Q e o r)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hRule : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i y →
      H i a → rc_count Q e o a ∧ am_mul Q e o i a l)
    (vRule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      V i y → rc_count Q e o y ∧ ∃ a, G i a ∧ ∀ b, am_mul Q e o r a b → am_mul Q e o i y b)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (qs : am_mul Q e o q s g) (qg : am_mul Q e o q g k) (sl : am_mul Q e o s l r)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xx : IntrinsicSum Q x x y)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (qm : am_mul Q e o q m n)
    (raw : BOScan Q e o G o n a) (ka : am_mul Q e o k a b) (bn : Within Q e o b n)
    (old : BOScan Q e o H o x u) (all : BOScan Q e o H o y v)
    (prev : BOScan Q e o V o m u') (scan : BOScan Q e o V o n v') :
    ∃ d c z t j, rc_count Q e o d ∧ rc_count Q e o c ∧
      IntrinsicSum Q u d v ∧ IntrinsicSum Q u' c v' ∧
      am_mul Q e o q d z ∧ am_mul Q e o q c t ∧ IntrinsicSum Q l l j ∧
      Within Q e o j z ∧ Within Q e o t l := by
  have hp := rc_succ (count_one w) two
  have hq := count_mul w hp hp four
  have nq := aq_live w four (ri_two_live w two) (ri_two_live w two)
  have hg := count_mul w hq hs qs
  have ha := (biv_seen w raw (fun i a hi ni _ => pos i a hi ni)).1
  obtain ⟨i,hi,ga⟩ := cd_mul w hg ha
  have im := be_order w hq nq hi hm (bhc_assoc w qg ga ka) qm bn
  have mn := divisor_within w hm (aq_live w qm nq nm) ⟨q,hq,aq_comm w qm (cd_axis w hm)⟩
  obtain ⟨c,h,hc,uc,gc,bound⟩ := bmag_upper w data pos hv hr vRule hm nm mn prev scan hg raw ga im
  obtain ⟨d,a₁,b₁,hd,ud,xl,yd,ab⟩ :=
    bds_harmonic_block w hh hx (count_add w hx hx xx) hl hRule old hx xx (bo_inside w) all
  obtain ⟨z,_,qd⟩ := cd_mul w hq hd
  obtain ⟨t,ht,qc⟩ := cd_mul w hq hc
  obtain ⟨j,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  exact ⟨d,c,z,t,j,hd,hc,ud,uc,qd,qc,ll,bmag_rise w two hx nx hl hd xx xl yd ab four qd ll,
    be_order w hs ns ht hl (bhc_assoc w (aq_comm w qs (cd_axis w hs)) qc gc) sl bound⟩

#print axioms bmag_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
