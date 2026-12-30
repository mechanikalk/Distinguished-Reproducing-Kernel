import BSzReturn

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

/-- Compare the slice at t=nd with the slice at d, placing the
    latter at spacing n first. Both slices use the very same mask t. -/
def BMoGap (Q : X → X → Prop) (e o n d t : X) (G : X → X → Prop) (m v : X) : Prop :=
  ∃ x y, BKStride Q e o (BSlSlice Q e o d t G) n m x ∧ BSlSlice Q e o t t G m y ∧
    IntrinsicSum Q x v y

theorem bmo_gap_data (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o) (hd : rc_count Q e o d)
    (nd : ¬ SameRow Q d o) (nt : am_mul Q e o n d t) :
    BOData Q e o (BMoGap Q e o n d t G) := by
  have ht := count_mul w hn hd nt
  have live := aq_live w nt nz nd
  have src := bk_stride w (bsl_data w data hd nd ht live) hn nz
  have out := bsl_data w data ht live ht live
  have grp := an_group w
  refine ⟨?_,?_,?_⟩
  · intro m hm nm
    obtain ⟨x,mx⟩ := src.1 m hm nm
    obtain ⟨y,my⟩ := out.1 m hm nm
    obtain ⟨v,xv⟩ := grp.reversible.onto x y
    exact ⟨v,x,y,mx,my,xv⟩
  · rintro m v hm nm ⟨x,y,mx,my,xv⟩
    obtain ⟨r,xr⟩ := grp.reversible.onto x o
    exact whole_add w (whole_neg w (src.2.1 m x hm nm mx) xr) (out.2.1 m y hm nm my)
      (az_rotate w (an_swap w xr) xv (grp.reversible.toProbeSum.zero (ra_origin w) v).1)
  rintro i j u v hi ni ij ⟨x,y,ix,iy,xu⟩ ⟨r,s,jr,js,rv⟩
  exact grp.cancel ((ag_rows w (src.2.2 i j x r hi ni ij ix jr) am_refl
    (out.2.2 i j y s hi ni ij iy js)).mp xu) rv am_refl

theorem bmo_align (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hd : rc_count Q e o d) (nt : am_mul Q e o n d t)
    (hm : rc_count Q e o m) (start : BKStride Q e o F t m x) :
    BKStride Q e o (BKStride Q e o F d) n m x := by
  rcases start with ⟨q,hq,tq,hit⟩|⟨miss,xo⟩
  · obtain ⟨u,hu,dq⟩ := cd_mul w hd hq
    exact .inl ⟨u,hu,bhc_assoc w nt dq tq,.inl ⟨q,hq,dq,hit⟩⟩
  rcases cd_decide w hn hm with ⟨u,hu,nu⟩|no
  · refine .inl ⟨u,hu,nu,.inr ⟨?_,xo⟩⟩
    rintro ⟨q,hq,dq⟩
    exact miss ⟨q,hq,am_compose w nt dq nu⟩
  exact .inr ⟨no,xo⟩

/-- The aligned difference has the same rough cofactor at every
    index. Its multiplier is the old value at t before the last pass. -/
theorem bmo_value (w : rw_marked Q e o f M D P)
    (old : BOData Q e o H) (one : BODiv Q e o H e e) (fac : BBFactors Q e o (BODiv Q e o H))
    (prime : CountPrime Q e o n) (pow : rpow_at Q e o n k d) (nt : am_mul Q e o n d t)
    (tu : H t u) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (start : BKStride Q e o (BSpRough Q e o t (BODiv Q e o H)) t m x)
    (hit : BMoGap Q e o n d t (BODiv Q e o H) m v) : am_mul Q e o u x v := by
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w prime pow n).1 am_refl)
  have ht := count_mul w prime.1 hd nt
  have live := aq_live w nt prime.2.1 nd
  have data := bo_repeat_data w old
  obtain ⟨a,da⟩ := data.1 d hd nd
  obtain ⟨b,tb⟩ := data.1 t ht live
  have au := bv_power w old prime pow nt da tu tb
  obtain ⟨r,s,mr,ms,rv⟩ := hit
  have dt : CountDvd Q e o d t := ⟨n,prime.1,aq_comm w nt (cd_axis w hd)⟩
  have ax := bsl_column (F:=BKStride Q e o (BSpRough Q e o t (BODiv Q e o H)) d) w
    (bsl_data w data hd nd ht live) (am_star_axis w (whole_real w (data.2.1 d a hd nd da)))
    (fun _ _ _ => bsl_value w data one fac hd nd ht live dt da)
    prime.1 prime.2.1 hm nm (bmo_align w prime.1 hd nt hm start) mr
  have bx := bsl_value w data one fac ht live ht live (cd_self w ht) tb hm nm start ms
  obtain ⟨y,ux,_⟩ := am_total w (am_star_axis w (whole_real w (old.2.1 t u ht live tu))) x
  have eq := (an_group w).cancel (ad_right w (an_group w) au ax ux bx) rv am_refl
  exact am_move w ux am_refl am_refl eq

#print axioms BMoGap
#print axioms bmo_gap_data
#print axioms bmo_align
#print axioms bmo_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
