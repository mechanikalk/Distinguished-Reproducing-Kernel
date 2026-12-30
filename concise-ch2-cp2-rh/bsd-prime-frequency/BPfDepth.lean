import BPfThin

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

/-- If only primes dividing t can pass, every index avoiding t
    has no passing prime at all. These indices cannot fade. -/
theorem bpf_dense (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rare : BVOutside Q e o (fun p => ¬ C p)) :
    ¬ BOThin Q e o (BPfFew Q e o C r) := by
  obtain ⟨t,ht,nt,miss⟩ := rare
  have lift : ∀ a y, BSpRough Q e o t (BAOnes Q e) a y → BPfFew Q e o C r a y := by
    rintro a y (⟨_,yo⟩|⟨avoid,ye⟩)
    · exact .inl yo
    refine .inr ⟨ye,?_⟩
    intro b x _ _ all read
    rcases bpf_save_prime w read with xo|⟨p,hp,pb,pa⟩
    · exact ⟨r,hr,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
    exact (miss p hp (avoid p hp pa) (all p ⟨hp,pb⟩ pa)).elim
  intro thin
  refine bpy_dense w (ba_ones w) ht nt ?_ ?_
  · intro a x _ _ _ xe
    exact ⟨count_move w (count_one w) (am_rev xe),fun xo =>
      am_one_live w (am_trans (am_rev xe) xo)⟩
  intro k hk nk
  obtain ⟨b,hb,late⟩ := thin k hk nk
  refine ⟨b,hb,?_⟩
  intro n u v z hn nn bn total ku sq
  exact late n u v z hn nn bn (bsx_scan
    (F:=BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o)
    (G:=BOScan Q e o (BPfFew Q e o C r) o) (fun _ _ read => bsx_scan lift read) total) ku sq

/-- For a genuine cube of length j, use the table at any depth i.
    An arbitrary fixed cap r on the number of matching prime divisors
    cuts out a fading family exactly at depth j. -/
theorem bpf_depth (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (corners : BCuCorners Q e o A B j C F R) (hr : rc_count Q e o r) :
    BOThin Q e o (BPfFew Q e o (BEnMatch Q e o A B q R (BOTotal Q e o G)) r) ↔ SameRow Q i j := by
  have nodes := ben_nodes w hA hB mask nh two prime corners
  constructor
  · intro thin
    refine (hs_row_cases w i j).resolve_right ?_
    intro ne
    exact bpf_dense w hr (bv_map nodes (fun _ _ good hit =>
      ne ((good.2 i G path).1.mp hit))) thin
  intro ij
  exact bpf_thin w (bpf_flat w ((bu_mask w hA hB).2 h mask).1 nh hr
    (bv_map nodes (fun _ _ good => (good.2 i G path).1.mpr ij)))

/-- The input table and span stay fixed. Each witness has to be a
    cube of actual successive choices, with its length unconstrained. -/
theorem bpf_chain (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (hr : rc_count Q e o r) :
    BUChain Q e o A B i C ↔ ∃ j F R, BCuCorners Q e o A B j C F R ∧
      BOThin Q e o (BPfFew Q e o (BEnMatch Q e o A B q R (BOTotal Q e o G)) r) := by
  constructor
  · intro chain
    obtain ⟨F,pick⟩ := bv_pick chain
    obtain ⟨R,_,_,corners,_⟩ := bcu_count w hA hB mask nh two pick
    exact ⟨i,F,R,corners,(bpf_depth w hA hB mask nh two prime path corners hr).mpr am_refl⟩
  rintro ⟨_,_,_,corners,thin⟩
  exact bu_index w (bv_forget w (bcu_pick corners)).1
    (am_rev ((bpf_depth w hA hB mask nh two prime path corners hr).mp thin))

#print axioms bpf_dense
#print axioms bpf_depth
#print axioms bpf_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
