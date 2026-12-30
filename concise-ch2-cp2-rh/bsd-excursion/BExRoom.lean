import BExPower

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

/-- b = 2k - 1 and r ≥ k^k 8^k (c+1). These are just products,
    sums and powers on the existing count rows. -/
def BExRoom (Q : X → X → Prop) (e o k b c r : X) : Prop :=
  ∃ l p q t g h d m s, rc_count Q e o l ∧ IntrinsicSum Q l e k ∧ IntrinsicSum Q l k b ∧
    IntrinsicSum Q e e p ∧ IntrinsicSum Q p p q ∧ IntrinsicSum Q q q t ∧
    rpow_at Q e o k k g ∧ rpow_at Q e o t k h ∧ rc_count Q e o c ∧ IntrinsicSum Q c e d ∧
    am_mul Q e o h d m ∧ am_mul Q e o g m s ∧ Within Q e o s r

/-- Choose the cutoff before the equation, the depth, the marks,
    the signed multiplier and the prime. -/
theorem bex_room (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k)
    (nk : ¬ SameRow Q k o) (hc : rc_count Q e o c) :
    ∃ b s, rc_count Q e o b ∧ rc_count Q e o s ∧
      ∀ r, Within Q e o s r → BExRoom Q e o k b c r := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,hl,lk⟩ := (rc_cases hk).resolve_left nk
  obtain ⟨b,sum⟩ := plus l k
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨q,four⟩ := plus p p
  obtain ⟨t,eight⟩ := plus q q
  have hp := rc_succ (count_one w) two
  have hq := count_add w hp hp four
  obtain ⟨g,kg,hg⟩ := bmo_pow w hk hk
  obtain ⟨h,th,hh⟩ := bmo_pow w (count_add w hq hq eight) hk
  obtain ⟨d,cd⟩ := plus c e
  obtain ⟨m,hm,hd⟩ := cd_mul w hh (rc_succ hc cd)
  obtain ⟨s,hs,gm⟩ := cd_mul w hg hm
  exact ⟨b,s,count_add w hl hk sum,hs,fun _ sr =>
    ⟨l,p,q,t,g,h,d,m,s,hl,lk,sum,two,four,eight,kg,th,hc,cd,hd,gm,sr⟩⟩

/-- Use any active coefficient beyond the cutoff. The same omission
    count and the same two slices work for every later passing depth
    and every signed multiplier. -/
theorem bex_gap (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dy : G d y) (ny : ¬ SameRow Q y o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (dt : CountDvd Q e o d t)
    (ne : ¬ SameRow Q d e) (hr : rc_count Q e o r) (rd : Smaller Q e o r d)
    (cover : BACovers Q e o r t)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o) (ij : IntrinsicSum Q i j m)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) m)
    (ha : Whole Q e o a) (room : BExRoom Q e o k b c r) :
    BExGap Q e o (BSlSlice Q e o d t G) (BSlSlice Q e o e t G) r a c k b := by
  obtain ⟨l,p,q,T,g,H,D,U,s,hl,lk,sum,two,four,eight,kg,th,hc,cd,HD,gU,sr⟩ := room
  have hp := rc_succ (count_one w) two
  have hq := count_add w hp hp four
  have hU := count_mul w (bmo_count w (count_add w hq hq eight) th) (rc_succ hc cd) HD
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  exact bex_power w (bsl_data w data hd nd ht nt)
    (bsl_data w data (count_one w) (am_one_live w) ht nt) ha two four eight hl lk sum th hc cd HD
    (bex_slices w hA hB mask path hd nd dy ny ht nt dt ne hr rd cover hj nj ij fade ha
      two ((ri_double w two).mpr four) hl lk sum kg hU gU sr)

#print axioms BExRoom
#print axioms bex_room
#print axioms bex_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
