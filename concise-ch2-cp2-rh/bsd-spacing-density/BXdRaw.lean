import BXdCost
import BXdPeel
import BXdDifference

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

/-- The unit term stays on the left of the inequality. Its cost is
    unavailable for bounding the change at the present endpoint. -/
theorem bxd_raw (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (hc : rc_count Q e o c)
    (test : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o i n →
      BOTotal Q e o (BODiv Q e o F) i u → BEBox Q e o k r i u ∨
        ∀ y, am_mul Q e o k u y → Box Q e o y c)
    (tk : am_mul Q e o t k j) (sq : am_mul Q e o n n a) (ra : am_mul Q e o r a b)
    (cn : am_mul Q e o c n d) (td : am_mul Q e o t d g) (tb : am_mul Q e o t b p)
    (scan : BOScan Q e o (BXdPrice Q e o t) o n h)
    (cnt : BOScan Q e o (BXdDiv Q e o t) o n s)
    (hb' : am_mul Q e o h b A) (sg : am_mul Q e o s g B) (AB : IntrinsicSum Q A B E)
    (orig : BOTotal Q e o (BODiv Q e o F) n u)
    (hit : BOTotal Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n v)
    (sub : IntrinsicSum Q v z u) (jz : am_mul Q e o j z x) :
    ∃ l y, rc_count Q e o l ∧ Box Q e o x l ∧ IntrinsicSum Q p l y ∧ Within Q e o y E := by
  have hb := count_mul w hr (count_mul w hn hn sq) ra
  have hg := count_mul w ht (count_mul w hc hn cn) td
  have mixed := bxd_mix w ht hb hg scan cnt hb' sg AB
  obtain ⟨q,l,_,pq,ql,rest⟩ := bxd_peel w nn
    (fun _ _ _ _ _ row => bxd_cost w ht hb hg tb row) mixed
  have pay : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      BFsKeep Q o (fun i => ¬ SameRow Q i e) (BXdMix Q e o t b g) i y →
      rc_count Q e o y ∧ (¬ SameRow Q i e → CountDvd Q e o i t →
        ∀ v x, BKAt Q e o (BODiv Q e o F) n i v → am_mul Q e o j v x → Box Q e o x y) := by
    rintro i y hi ni lim (⟨ne,row⟩|⟨fail,yo⟩)
    · exact ⟨(bxd_cost w ht hb hg tb row).1,fun _ it _ _ read jv =>
        bxd_pay w (bo_repeat_data w data) hn nn hk hr hc test tk sq ra cn td
          hi ni lim ne it row read jv⟩
    exact ⟨rc_null yo,fun ne => (fail ne).elim⟩
  obtain ⟨y,pl⟩ := (an_group w).reversible.toProbeSum.total p l
  exact ⟨l,y,(biv_seen w rest (fun i y hi ni lim iy => (pay i y hi ni lim iy).1)).1,
    bxd_difference w data hn (count_mul w ht hk tk) ht nt pay rest orig hit sub jz,pl,
    bds_harmonic_add w pq ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ pl ql⟩

#print axioms bxd_raw
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
