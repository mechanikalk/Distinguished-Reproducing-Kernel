import ScalarMeasurements

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## Opposites -/
section
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b n u v x y : X}

theorem hs_negate_pair (w : rw_marked Q e o f M D P)
    (xv : IntrinsicSum Q x v o) (ab : IntrinsicSum Q a b o)
    (xy : ap_value Q e o x y a) : ap_value Q e o v y b := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  exact ap_linear w xy ((an_left w en).mpr xv) ((an_left w en).mpr ab)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b n u v x y : X}

/-- The opposite of the unit is self-adjoint, so negating both
    points preserves the pairing even for a nonreal output. -/
theorem hs_two_negatives (w : rw_marked Q e o f M D P)
    (xu : IntrinsicSum Q x u o) (yv : IntrinsicSum Q y v o)
    (xy : ap_value Q e o x y a) : ap_value Q e o u v a := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  have uy := hs_negate_pair w xu ab xy
  exact ah_right w uy (an_self w en) ((an_left w en).mpr yv)
    ((an_right w en uy.1).mpr (an_swap w ab))

end

end

/-! ## Selection -/
section
open Concise.NativeIncidencePlane (Origin Radial)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}

theorem hs_shift_move (w : rw_marked Q e o f M D P)
    (h : ac_shift Q e o a r) (ab : SameRow Q a b) (rs : SameRow Q r s) :
    ac_shift Q e o b s := by
  obtain ⟨i,j,ei,ii,ij⟩ := h
  exact ⟨i,j,(ag_rows w am_refl ab am_refl).mp ei,ii,am_move w ij am_refl am_refl rs⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {H J R : X → X → Prop}

/-- Swapping the contact arguments changes the negated column.
    The paired opposite supplies the required row. -/
theorem hs_flip_symm (w : rw_marked Q e o f M D P) :
    ∀ x y, po_flip Q o x y → po_flip Q o y x := by
  rintro x y ⟨z,yz,xz⟩
  have p := (an_map w).1
  obtain ⟨t,xt⟩ := p.1.1 x
  exact ⟨t,xt,w.1 _ _ ((p.2.2 xt (an_swap w yz)).mp xz)⟩

theorem hs_flip_ray (w : rw_marked Q e o f M D P)
    (rt : Radial Q k t) (xt : Q x t) :
    ∃ u, Radial (po_flip Q o) k u ∧ po_flip Q o x u := by
  have p := (an_map w).1
  obtain ⟨v,tv⟩ := p.1.1 t
  obtain ⟨u,ru,uv⟩ := (p.1.2.2 tv k).mp (rw_align rt)
  exact ⟨u,(mi_ray w.1 p).mpr ru,t,
    (ag_rows w (am_rev uv) am_refl am_refl).mp (an_swap w tv),xt⟩

theorem hs_flip_quiet (w : rw_marked Q e o f M D P)
    (q : sx_quiet Q k x) : sx_quiet (po_flip Q o) k x := by
  rintro t rt ⟨v,tv,xv⟩
  have p := (an_map w).1
  obtain ⟨u,ru,uv⟩ := (p.1.2.2 tv k).mp (rw_align ((mi_ray w.1 p).mp rt))
  exact q u ru ((mi_col w.1 uv x).mpr xv)

/-- Precompose the old displacement by the intrinsic opposite. This
    leaves the image of zero in place and changes the incoming contact. -/
theorem hs_flip_displacement (w : rw_marked Q e o f M D P) :
    pmx_map (po_flip Q o) (Chain (po_neg Q o) M) ∧
    Chain (po_neg Q o) M o e ∧
    rw_step (po_flip Q o) e f (Chain (po_neg Q o) M) := by
  have p := (an_map w).1
  have m := pmx_join (rs_pair w (ra_origin w) p) w.2.1
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  refine ⟨⟨m.1,m.2.1,?_⟩,⟨o,oo,w.2.2.1⟩,?_⟩
  · intro k x y u v live xu yv same
    exact (mi_parallel w.1 p).mpr
      (m.2.2 (fun z => live ((mi_origin p).mpr z)) xu yv ((mi_parallel w.1 p).mp same))
  rintro x u ⟨z,xz,zu⟩
  rcases w.2.2.2.2.2.2.1 z u zu with ⟨t,rt,ut⟩|⟨ze,h⟩
  · exact .inl (hs_flip_ray w rt ut)
  refine .inr ⟨hs_flip_symm w e x ⟨z,xz,w.1 _ _ ze⟩,?_⟩
  rcases h with rz|⟨t,_,_,rt,ut,_⟩
  · exact .inl ((mi_align w.1 p).mpr ((p.1.2.2 xz e).mpr rz))
  obtain ⟨b,V,d,xb,rb⟩ := rs_turns w (ra_origin w) x
  obtain ⟨s,rs,us⟩ := hs_flip_ray w rt ut
  exact .inr ⟨s,b,V,rs,us,((an_flip w).2.2.2 V).mpr d,xb,(mi_align w.1 p).mpr rb⟩

/-- Each member of a paired motion carries opposites to opposites.
    Consequently its original partner works for the reversed polarity. -/
theorem hs_flip_motion (w : rw_marked Q e o f M D P)
    (h : pmv_pair Q H J) : pmv_pair (po_flip Q o) H J := by
  have p := (an_map w).1
  have back := am_exact w (pmv_swap w.1 h)
  obtain ⟨i,ei⟩ := back.1.1 e
  have ri := (back.1.2.2 ei e).mp am_unit
  refine ⟨(mi_line w.1 p).mpr h.1,(mi_line w.1 p).mpr h.2.1,?_⟩
  rintro x y u v xu yv ⟨z,yz,xz⟩
  obtain ⟨b,zb⟩ := back.1.1 z
  exact ⟨b,ag_distrib w yz (am_of back ei yv) (am_of back ei zb) (am_zero_right w ri),
    h.2.2 xu zb xz⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m p r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {H J R : X → X → Prop}

/-- If an aligned name meets the marked axis in the flipped relation,
    its opposite meets the old axis. The original period law squares
    that opposite to the unit, and distributivity squares the name too. -/
theorem hs_flip_axis_square (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (ae : po_flip Q o a e) : am_mul Q e o a a e := by
  obtain ⟨b,ab,eb⟩ := hs_flip_symm w a e ae
  have rb := ((an_map w).1.1.2.2 ab e).mp ra
  rcases ra_axis w rb with bo|⟨H,J,h,be⟩
  · exact (ra_origin w e ((bo e).mp (w.1 _ _ eb))).elim
  obtain ⟨c,bc⟩ := h.1.1 b
  have ec := (rt_contact w h be (w.1 _ _ eb)).2.2 be bc
  have bb := am_move w (am_of h be bc) am_refl am_refl (am_rev ec)
  obtain ⟨_,ba,_⟩ := am_total w rb a
  obtain ⟨_,aa,_⟩ := am_total w ra a
  have first := ag_distrib w ab ba bb (am_zero_right w rb)
  have second := ad_right w (an_group w) ab aa ba am_zero_left
  exact am_move w aa am_refl am_refl (an_unique w (an_swap w second) first)

/-- A square in the scalar action fixes the endpoint row. Enlarge the
    motion only by equivalent names to hit the actual marked endpoint. -/
theorem hs_flip_cycle (w : rw_marked Q e o f M D P)
    (h : sc_pair Q H J) (ei : H e i) (ia : H i a)
    (ra : Aligned Q e a) (ae : po_flip Q o a e) :
    ∃ u v, H a u ∧ H u v ∧ SameRow Q v e := by
  obtain ⟨u,au⟩ := h.1.1 a
  obtain ⟨v,uv⟩ := h.1.1 u
  have aa := am_compose w (am_of h ei ia) (am_of h ei au) (am_of h ei uv)
  exact ⟨u,v,au,uv,am_congr w aa (hs_flip_axis_square w ra ae) am_refl am_refl⟩

theorem hs_flip_grid (w : rw_marked Q e o f M D P) :
    rw_grid (po_flip Q o) e o D P := by
  have p := (an_map w).1
  obtain ⟨⟨T,i,j,h,ei,je,ne⟩,grid⟩ := w.2.2.2.2.2.2.2
  refine ⟨⟨T,i,j,hs_flip_motion w h,ei,je,fun r => ne ((mi_rows w.1 p).mp r)⟩,?_⟩
  intro a axis
  have ra := (mi_align w.1 p).mp axis
  rcases grid a ra with z|⟨H,J,k,u,v,hk,ek,ka,eu,kv,uv,_,path⟩
  · exact .inl ((mi_rows w.1 p).mpr z)
  have old := am_exact w hk
  obtain ⟨A,full,extend⟩ := am_full old
  have keep {x y : X} (xy : H x y) : A x y := extend _ _ _ _ xy am_refl am_refl
  refine .inr ⟨A,J,k,u,v,hs_flip_motion w (pmv_of full),keep ek,keep ka,eu,kv,keep uv,?_,?_⟩
  · intro ae
    obtain ⟨b,c,ab,bc,ce⟩ := hs_flip_cycle w old ek ka ra ae
    exact ⟨b,keep ab,extend _ _ _ _ bc am_refl ce⟩
  obtain ⟨b,c,d,z,be,bc,⟨t,ct,tz⟩,da,dz⟩ := path
  exact ⟨b,c,d,z,be,bc,⟨t,keep ct,keep tz⟩,da,dz⟩

/-- The complete marked return condition survives the change of polarity.
    The second axis, turn and phase relation are unchanged. -/
theorem hs_flip_marked (w : rw_marked Q e o f M D P) :
    rw_marked (po_flip Q o) e o f (Chain (po_neg Q o) M) D P := by
  obtain ⟨m,oe,step⟩ := hs_flip_displacement w
  exact ⟨hs_flip_symm w,m,oe,hs_flip_quiet w w.2.2.2.1,
    ((an_flip w).2.2.2 D).mpr w.2.2.2.2.1,w.2.2.2.2.2.1,step,hs_flip_grid w⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m p r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {H J R : X → X → Prop}

theorem hs_flip_product (w : rw_marked Q e o f M D P)
    (h : am_mul Q e o a x y) : am_mul (po_flip Q o) e o a x y := by
  rcases h with ⟨ao,yo⟩|⟨H,J,m,ea,xy⟩
  · have p := (an_map w).1
    exact .inl ⟨(mi_rows w.1 p).mpr ao,(mi_rows w.1 p).mpr yo⟩
  exact .inr ⟨H,J,hs_flip_motion w m,ea,xy⟩

/-- Negate the scalar probe and its image together. Both contacts in
    the defining test for the pairing change columns in the same way. -/
theorem hs_flip_value (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x y a) : ap_value (po_flip Q o) e o x y a := by
  have p := (an_map w).1
  refine ⟨(mi_align w.1 p).mpr h.1,?_⟩
  intro t b ty
  have m := au_mul (an_flip w).2.1 (hs_flip_product (hs_flip_marked w) ty)
  obtain ⟨s,ts⟩ := p.1.1 t
  obtain ⟨c,sy,_⟩ := am_total w ((p.1.2.2 ts e).mp (ad_axis w m)) y
  have bc := ad_right w (an_group w) ts m sy am_zero_left
  exact (rb_hit w.1 p bc x).trans ((h.2 sy).trans (rb_hit w.1 p ts a).symm)

theorem hs_flip_shift (w : rw_marked Q e o f M D P)
    (h : ac_shift Q e o a z) : ac_shift (po_flip Q o) e o a z := by
  obtain ⟨b,c,s,u,v⟩ := h
  exact ⟨b,c,((an_flip w).2.2.1 _ _ _).mpr s,hs_flip_product w u,hs_flip_product w v⟩

theorem hs_flip_compact (w : rw_marked Q e o f M D P)
    (h : ac_compact Q e o x y z) : ac_compact (po_flip Q o) e o x y z := by
  obtain ⟨a,v,s⟩ := h
  exact ⟨a,hs_flip_value w v,hs_flip_shift w s⟩

theorem hs_flip_partner (w : rw_marked Q e o f M D P)
    (h : ac_partner Q e o x y z) : ac_partner (po_flip Q o) e o x y z := by
  obtain ⟨a,b,c,v,s,g,r⟩ := h
  have p := (an_map w).1
  refine ⟨a,b,c,hs_flip_value w v,((an_flip w).2.2.1 _ _ _).mpr s,hs_flip_shift w g,?_⟩
  rcases r with ⟨co,zo⟩|cz
  · exact .inl ⟨(mi_rows w.1 p).mpr co,(mi_rows w.1 p).mpr zo⟩
  exact .inr (hs_flip_product w cz)

/-- The incoming contact changes polarity but both ordered output
    predicates are unchanged, including at their exceptional rows. -/
theorem hs_flip_fixed (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : au_fixed (po_flip Q o) e K L := by
  have r := hs_flip_marked w
  have d := (an_flip w).2.1
  exact ⟨o,f,_,D,P,r,
    fun x y z => (first x y z).trans
      ⟨hs_flip_compact w,fun h => au_compact d (hs_flip_compact r h)⟩,
    fun x y z => (second x y z).trans
      ⟨hs_flip_partner w,fun h => au_partner d (hs_flip_partner r h)⟩⟩

/-- Replace the disjunction of possible starting faces by two valid
    runs of the return rule, each recovering the same ordered pair. -/
theorem hs_both_inputs (sol : rax_solution Q e K L) :
    rax_solution (Links K) e K L ∧ rax_solution (Links L) e K L := by
  have h := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨o,f,M,D,P,w,first,second⟩ := h
  have orig : au_fixed Q e K L := ⟨o,f,M,D,P,w,first,second⟩
  have other := hs_flip_fixed w first second
  have back {R : X → X → Prop} (p : au_fixed R e K L) : rax_solution R e K L :=
    rax_solution_iff.mpr (au_criterion.mpr p)
  rcases au_pair w first second with ⟨d,t⟩|⟨d,t⟩
  · exact ⟨back (au_transfer d orig),back (au_transfer t other)⟩
  exact ⟨back (au_transfer t other),back (au_transfer d orig)⟩

/-- For fixed output tables and a valid mark, the possible input
    relations are exactly the two readings. -/
theorem hs_input_faces (sol : rax_solution Q e K L) :
    rax_solution R e K L ↔ Equivalent R (Links K) ∨ Equivalent R (Links L) := by
  obtain ⟨k,l⟩ := hs_both_inputs sol
  constructor
  · rintro (⟨d,_⟩|⟨d,_⟩)
    · exact .inl d
    exact .inr d
  rintro (d|d)
  · exact .inl ⟨d,rax_recover.mp k⟩
  exact .inr ⟨d,rax_recover.mp l⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l s x y z : X}
variable {U V : X → X → Prop} {R : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- For arbitrary candidate tables, the intrinsic observation test,
    the pair of formulas and agreement with the solution coincide.
    The exponents can be tested independently on the two faces. -/
theorem hs_exact_equations (s : rax_solution Q e K L) :
    ∃ o b c, Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      (∀ U V, Concise.ContactInput.observe Q e U V ↔
        (∀ x y z, U x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, V x y z ↔ ac_partner Q e o x y z)) ∧
      (∀ U V, Concise.ContactInput.observe Q e U V ↔
        (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
      (∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        SameRow Q i c ∧ SameRow Q j c) ∧
      (∀ i, rd_height Q e o i ↔ SameRow Q i c) := by
  obtain ⟨⟨o,f,M,D,P,w⟩,obs⟩ := rax_recover.mp s
  obtain ⟨b,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.toProbeSum.total b e
  refine ⟨o,b,c,ra_origin w,ee,be,fun _ _ => (rax_literal w).trans (rax_formula w),?_,?_,
    fun _ => rd_height_iff w ee be⟩
  · intro U V
    refine ⟨fun a => rax_rigid w ((rax_literal w).mp a) obs,?_⟩
    rintro ⟨left,right⟩
    obtain ⟨k,l⟩ := (rax_formula w).mp obs
    exact ((rax_literal w).trans (rax_formula w)).mpr ⟨fun x y z => (left x y z).trans (k x y z),
      fun x y z => (right x y z).trans (l x y z)⟩
  intro i j
  have a := rd_terminal_iff (a := i) w ee be
  have d := rd_terminal_iff (a := j) w ee be
  exact ((rax_literal w).trans (rax_degree w)).trans ⟨fun h => ⟨a.mp h.1,d.mp h.2⟩,fun h => ⟨a.mpr h.1,d.mpr h.2⟩⟩

/-- Decoding either table and applying the literal test again
    recovers the same ordered outputs, at every entry. -/
theorem hs_exact_repeat (s : rax_solution Q e K L) :
    ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
      ∀ U V, Concise.ContactInput.observe R e U V ↔
        (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z) := by
  intro R side
  obtain ⟨_,_,_,_,_,_,_,only,_⟩ := hs_exact_equations ((hs_input_faces s).mpr side)
  exact only

end

end

/-! ## Arithmetic -/
section
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b k l r s t u z : X}
variable {K L : X → X → X → Prop}

/-- Both outputs carry a true reading. This uses no choice of a
    representative of a row, and does not require distinct names. -/
theorem hs_exact_verified (s : rax_solution Q e K L) (Z : Prop) :
    (VerifiedBit K Z ↔ Z) ∧ (VerifiedBit L Z ↔ Z) := by
  have verify {F : X → X → X → Prop} (h : AtUnit F e) : VerifiedBit F Z ↔ Z :=
    ⟨fun ⟨_,r,u⟩ => r.2.mpr u,fun z => ⟨e,⟨.inr h,⟨fun _ => h,fun _ => z⟩⟩,h⟩⟩
  obtain ⟨sk,sl⟩ := hs_both_inputs s
  obtain ⟨a,_,_,_,_,r,k,_⟩ := au_criterion.mp (rax_solution_iff.mp sk)
  obtain ⟨b,_,_,_,_,t,_,l⟩ := au_criterion.mp (rax_solution_iff.mp sl)
  exact ⟨verify ⟨a,ra_origin r,(k a a e).mpr (ac_unit r (ap_zero r a)).1⟩,
    verify ⟨b,ra_origin t,(l b b e).mpr (ac_unit t (ap_zero t b)).2⟩⟩

end

end

/-! ## Recording -/
section
section
variable {X : Type}
variable {s v : X}
variable {G U V : X → X → Prop} {T : X → X → Prop}

/-- Apply the recording rule to the whole proved statement, including
    any implications, then verify its endpoint on both tables. -/
theorem hs_exact_register (Z : Prop) (proof : Z) :
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      rax_solution G E U V → ∀ T, pure_chain U V Z T → VerifiedBit U T ∧ VerifiedBit V T := by
  intro Y G E U V s T chain
  have h := rax_register Z proof Y G E U V s T chain
  have v := hs_exact_verified s T
  exact ⟨v.1.mpr h,v.2.mpr h⟩

end

end

/-! ## Fold -/
section
variable {X : Type} {Q : X → X → Prop} {e : X} {K L : X → X → X → Prop}

/-- A joint record with verified readings at every finite endpoint. -/
def hs_member (K L : X → X → X → Prop) (Z : Prop) : Prop :=
  pure_record K (pure_record L Z) ∧
  ∀ T, pure_chain K L Z T → VerifiedBit K T ∧ VerifiedBit L T

/-- Reading the two records requires no prior hypothesis about the tables. -/
theorem hs_member_read {Z : Prop} (h : hs_member K L Z) : Z :=
  pure_record_read (pure_record_read h.1)

/-- The hypothesis is a proof of the entire proposition, including any
    conditions in it. This rule does not decide arbitrary propositions. -/
theorem hs_member_write (Z : Prop) (p : Z) :
    ∀ (Y : Type) (R : Y → Y → Prop) (i : Y) (A B : Y → Y → Y → Prop),
      rax_solution R i A B → hs_member A B Z := by
  intro Y R i A B s
  exact ⟨(au_both (rax_solution_iff.mp s)).mpr p, hs_exact_register Z p Y R i A B s⟩

/-- Fold the rule for producing and reading arbitrary records back into
    the very same solution. Quantification over Z includes the rule. -/
theorem hs_member_rule (s : rax_solution Q e K L) :
    ∀ Z, Z ↔ hs_member K L Z :=
  fun Z => ⟨fun h => hs_member_write Z h X Q e K L s,hs_member_read⟩

end

/-! ## Signs -/
section
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d j k : X}
variable {sign : Bool}

/-- Positive and negative signs are read as row equality and additive inversion. -/
def hs_sign (Q : X → X → Prop) (o : X) (sign : Bool) (a b : X) : Prop :=
  match sign with
  | true => SameRow Q a b
  | false => IntrinsicSum Q a b o

theorem hs_sign_star (w : rw_marked Q e o f M D P) (st : am_star Q e o a c)
    (h : hs_sign Q o sign a b) (g : hs_sign Q o sign c d) : am_star Q e o b d := by
  cases sign with
  | true => exact am_star_move w st h g
  | false =>
    obtain ⟨j,_,bj,_⟩ := am_star_total w (az_diff_axis w (am_star_axis w st) (am_null w) h)
    obtain ⟨k,sum⟩ := (an_group w).reversible.toProbeSum.total c j
    have ko := am_star_congr w (ap_star_add w st bj h sum) am_star_zero am_refl
    exact am_star_move w bj am_refl (an_unique w ((ag_rows w am_refl am_refl ko).mp sum) g)

end

end

/-! ## Geometry -/
section
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Equal readings against a common probe kill the difference. -/
theorem hs_probe_difference (w : rw_marked Q e o f M D P)
    (xd : IntrinsicSum Q x d z) (xy : ap_value Q e o x y a) (zy : ap_value Q e o z y a) :
    ap_value Q e o d y o := by
  obtain ⟨b,dy,_⟩ := ap_total w d y
  have g := an_group w
  obtain ⟨_,ab⟩ := g.reversible.toProbeSum.total a b
  have eq := ap_unique w (ap_add w xy dy xd ab) zy
  exact ap_compat w dy am_refl am_refl (g.cancel ab (g.reversible.toProbeSum.zero g.origin a).2 eq)

/-- A repeated Gram row determines the same point, by anisotropy of
    the plane. There is no nonzero requirement on either point. -/
theorem hs_probe_identify (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yx : ap_value Q e o y x a)
    (xy : ap_value Q e o x y b) (yy : ap_value Q e o y y b) : SameRow Q x y := by
  have g := an_group w
  obtain ⟨d,xd⟩ := g.reversible.onto x y
  have dx := hs_probe_difference w xd xx yx
  have dy := hs_probe_difference w xd xy yy
  have dd := hs_probe_difference w xd (ap_swap w dx am_star_zero) (ap_swap w dy am_star_zero)
  have eq := (ah_anisotropic w dd).mp am_refl
  exact g.single (g.reversible.toProbeSum.zero g.origin x).2 ((ag_rows w am_refl eq am_refl).mp xd)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Division on recovered scalars. The zero denominator uses the convention
    of the reciprocal table. It is excluded from geometric normalization. -/
def hs_div (Q : X → X → Prop) (e o a b t : X) :=
  ∃ i, ac_recip Q e o b i ∧ am_mul Q e o a i t

theorem hs_sign_total (w : rw_marked Q e o f M D P) (sign : Bool) (a : X) :
    ∃ b, hs_sign Q o sign a b := by
  cases sign with
  | true => exact ⟨a,am_refl⟩
  | false =>
    obtain ⟨b,h,_⟩ := (an_group w).inverse a
    exact ⟨b,h⟩

theorem hs_sign_unique (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign a b) (g : hs_sign Q o sign c d)
    (ac : SameRow Q a c) : SameRow Q b d := by
  cases sign with
  | true => exact am_trans (am_rev h) (am_trans ac g)
  | false => exact an_unique w ((ag_rows w ac am_refl am_refl).mp h) g

theorem hs_sign_zero (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign a b) : SameRow Q b o ↔ SameRow Q a o := by
  cases sign with
  | true => exact ⟨am_trans h,am_trans (am_rev h)⟩
  | false =>
    have z := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
    exact ⟨fun r => an_unique w (an_swap w ((ag_rows w am_refl r am_refl).mp h)) z,
      fun r => an_unique w ((ag_rows w r am_refl am_refl).mp h) z⟩

theorem hs_sign_axis (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (h : hs_sign Q o sign a b) : Aligned Q e b := by
  cases sign with
  | true => exact am_along ra h
  | false => exact az_diff_axis w ra (am_null w) h

/-- Homogeneous pairing on a scalar and a plane row in each argument.
    At the unit this reads 1 + h(x,y) or 1 − h(x,y). -/
def hs_pair (Q : X → X → Prop) (e o : X) (sign : Bool) (a x b y r : X) :=
  ∃ i u v t, am_star Q e o b i ∧ am_mul Q e o a i u ∧ ap_value Q e o x y v ∧
    hs_sign Q o sign v t ∧ IntrinsicSum Q u t r

theorem hs_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (x y : X) :
    ∃ r, hs_pair Q e o sign a x b y r := by
  obtain ⟨i,_,bi,_⟩ := am_star_total w rb
  obtain ⟨u,ai,_⟩ := am_total w ra i
  obtain ⟨v,xy,_⟩ := ap_total w x y
  obtain ⟨t,vt⟩ := hs_sign_total w sign v
  obtain ⟨r,ut⟩ := (an_group w).reversible.toProbeSum.total u t
  exact ⟨r,i,u,v,t,bi,ai,xy,vt,ut⟩

theorem hs_axis (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) : Aligned Q e r := by
  obtain ⟨_,_,_,_,bi,ai,xy,vt,ut⟩ := h
  exact an_sum_axis w (am_closed w ai (am_star_axis w (am_star_rev w bi)))
    (hs_sign_axis w xy.1 vt) ut

theorem hs_unique (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) (k : hs_pair Q e o sign a x b y s) :
    SameRow Q r s := by
  obtain ⟨_,_,_,_,bi,ai,xy,vt,ut⟩ := h
  obtain ⟨_,_,_,_,bj,aj,yx,ls,sum⟩ := k
  have first := am_congr w ai aj am_refl (am_star_congr w bi bj am_refl)
  have last := hs_sign_unique w vt ls (ap_unique w xy yx)
  exact (an_group w).single ((ag_rows w first last am_refl).mp ut) sum

theorem hs_zero (w : rw_marked Q e o f M D P) (h : hs_pair Q e o sign a x b y r) :
    SameRow Q r o ↔ hs_pair Q e o sign a x b y o := by
  refine ⟨?_,hs_unique w h⟩
  intro zero
  obtain ⟨i,u,v,t,bi,ai,xy,vt,ut⟩ := h
  exact ⟨i,u,v,t,bi,ai,xy,vt,(ag_rows w am_refl am_refl zero).mp ut⟩

theorem hs_adjoint (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) (k : hs_pair Q e o sign b y a x s) :
    am_star Q e o r s := by
  obtain ⟨_,_,_,_,bi,ai,xy,vt,ut⟩ := h
  obtain ⟨_,_,_,_,aj,bj,yx,ls,sum⟩ := k
  exact ap_star_add w (am_anti w aj (am_star_rev w bi) ai bj)
    (hs_sign_star w (aq_star w xy yx) vt ls) ut sum

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {b' : X}

theorem hs_sign_scale (w : rw_marked Q e o f M D P) (h : hs_sign Q o sign a b)
    (la : am_mul Q e o l a x) (lb : am_mul Q e o l b y) : hs_sign Q o sign x y := by
  cases sign with
  | true => exact am_congr w la lb am_refl h
  | false => exact ag_distrib w h la lb (am_zero_right w (ad_axis w la))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {b' d' k' u' v' : X}

theorem hs_reverse_sign (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign a b) : hs_sign Q o sign b a := by
  cases sign with
  | true => exact am_rev h
  | false => exact an_swap w h

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Evaluate the homogeneous form at the affine unit, retaining its sign. -/
theorem hs_affine (w : rw_marked Q e o f M D P) :
    hs_pair Q e o sign e x e y r ↔
      ∃ a b, ap_value Q e o x y a ∧ hs_sign Q o sign a b ∧ IntrinsicSum Q e b r := by
  constructor
  · rintro ⟨_,_,a,b,ei,m,xy,ab,sum⟩
    have ie := am_star_congr w ei am_star_one am_refl
    have ue := am_congr w m am_one_left am_refl ie
    exact ⟨a,b,xy,ab,(ag_rows w ue am_refl am_refl).mp sum⟩
  rintro ⟨a,b,xy,ab,sum⟩
  exact ⟨e,e,a,b,am_star_one,am_one_left,xy,ab,sum⟩

def hs_cube (Q : X → X → Prop) (e o r z : X) :=
  ∃ t, am_mul Q e o r r t ∧ am_mul Q e o r t z

theorem hs_cube_zero (w : rw_marked Q e o f M D P) (h : hs_cube Q e o r z) :
    SameRow Q z o ↔ SameRow Q r o := by
  obtain ⟨_,sq,p⟩ := h
  exact ⟨fun zero => ((am_zero w p).mp zero).elim id
    (fun s => ((am_zero w sq).mp s).elim id id),
    fun zero => (am_zero w p).mpr (.inl zero)⟩

theorem hs_partner (w : rw_marked Q e o f M D P) :
    ac_partner Q e o x y z ↔
      ∃ r t, hs_pair Q e o false e x e y r ∧ hs_cube Q e o r t ∧ ac_recip Q e o t z := by
  constructor
  · rintro ⟨a,b,t,xy,ab,⟨r,u,eb,sq,p⟩,inv⟩
    exact ⟨r,t,(hs_affine w).mpr ⟨a,b,xy,ab,eb⟩,⟨u,sq,p⟩,inv⟩
  rintro ⟨r,t,h,⟨u,sq,p⟩,inv⟩
  obtain ⟨a,b,xy,ab,eb⟩ := (hs_affine w).mp h
  exact ⟨a,b,t,xy,ab,⟨r,u,eb,sq,p⟩,inv⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Quadrance q and point-line spread t. A null diagonal has no normalized
    reading, even though the reciprocal table still has a value at zero. -/
def hs_read (Q : X → X → Prop) (e o : X) (sign : Bool) (a x b y q t : X) :=
  ∃ i j c d r s, hs_pair Q e o sign a x a x i ∧ hs_pair Q e o sign b y b y j ∧
    hs_pair Q e o sign a x b y c ∧ hs_pair Q e o sign b y a x d ∧
    am_mul Q e o i j r ∧ am_mul Q e o c d s ∧ ¬ SameRow Q r o ∧
    hs_div Q e o s r t ∧ IntrinsicSum Q q t e

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- Three scalar rows, compared coordinate by coordinate. -/
def hp_axes (Q : X → X → Prop) (e : X) (A : X × X × X) :=
  Aligned Q e A.1 ∧ Aligned Q e A.2.1 ∧ Aligned Q e A.2.2

def hp_same (Q : X → X → Prop) (A B : X × X × X) :=
  SameRow Q A.1 B.1 ∧ SameRow Q A.2.1 B.2.1 ∧ SameRow Q A.2.2 B.2.2

/-- The last two coordinates are the coefficients of e and f. -/
def hp_coords (Q : X → X → Prop) (e o f : X) (A : X × X × X) (x : X) :=
  hp_axes Q e A ∧ ∃ z, am_mul Q e o A.2.2 f z ∧ IntrinsicSum Q A.2.1 z x

theorem hp_coords_total (w : rw_marked Q e o f M D P) (h : hp_axes Q e A) :
    ∃ x, hp_coords Q e o f A x := by
  obtain ⟨z,bf,_⟩ := am_total w h.2.2 f
  obtain ⟨x,sum⟩ := (an_group w).reversible.toProbeSum.total A.2.1 z
  exact ⟨x,h,z,bf,sum⟩

theorem hp_resolve (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) (x : X) :
    ∃ b c, hp_coords Q e o f (a,b,c) x := by
  obtain ⟨b,c,z,rb,rc,cf,sum⟩ := av_coordinates w x
  exact ⟨b,c,⟨ra,rb,rc⟩,z,cf,sum⟩

/-- r = a*y - b*x. -/
def hp_minor (Q : X → X → Prop) (e o a b x y r : X) :=
  ∃ p q, am_mul Q e o a y p ∧ am_mul Q e o b x q ∧ IntrinsicSum Q q r p

def hp_wedge (Q : X → X → Prop) (e o : X) (A B C : X × X × X) :=
  hp_minor Q e o A.2.1 A.2.2 B.2.1 B.2.2 C.1 ∧
  hp_minor Q e o A.2.2 A.1 B.2.2 B.1 C.2.1 ∧
  hp_minor Q e o A.1 A.2.1 B.1 B.2.1 C.2.2

theorem hp_minor_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (x y : X) :
    ∃ r, hp_minor Q e o a b x y r := by
  obtain ⟨p,ay,_⟩ := am_total w ra y
  obtain ⟨q,bx,_⟩ := am_total w rb x
  obtain ⟨r,sum⟩ := (an_group w).reversible.onto q p
  exact ⟨r,p,q,ay,bx,sum⟩

theorem hp_minor_axis (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (ry : Aligned Q e y)
    (h : hp_minor Q e o a b x y r) : Aligned Q e r := by
  obtain ⟨_,_,ay,bx,sum⟩ := h
  exact az_diff_axis w (am_closed w bx rx) (am_closed w ay ry) sum

theorem hp_minor_unique (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) (g : hp_minor Q e o a b x y s) : SameRow Q r s := by
  obtain ⟨_,_,ay,bx,sum⟩ := h
  obtain ⟨_,_,ay',bx',sum'⟩ := g
  exact (an_group w).cancel ((ag_rows w (am_congr w bx bx' am_refl am_refl)
    am_refl am_refl).mp sum) sum' (am_congr w ay ay' am_refl am_refl)

theorem hp_total (w : rw_marked Q e o f M D P) (h : hp_axes Q e A) (B : X × X × X) :
    ∃ C, hp_wedge Q e o A B C := by
  obtain ⟨i,u⟩ := hp_minor_total w h.2.1 h.2.2 B.2.1 B.2.2
  obtain ⟨j,v⟩ := hp_minor_total w h.2.2 h.1 B.2.2 B.1
  obtain ⟨k,t⟩ := hp_minor_total w h.1 h.2.1 B.1 B.2.1
  exact ⟨(i,j,k),u,v,t⟩

theorem hp_wedge_axes (w : rw_marked Q e o f M D P) (b' : hp_axes Q e B)
    (h : hp_wedge Q e o A B C) : hp_axes Q e C :=
  ⟨hp_minor_axis w b'.2.1 b'.2.2 h.1,hp_minor_axis w b'.2.2 b'.1 h.2.1,
   hp_minor_axis w b'.1 b'.2.1 h.2.2⟩

/-- Conjugate the three minors and apply the sign on the last two entries. -/
def hp_correct (Q : X → X → Prop) (e o : X) (sign : Bool) (C T : X × X × X) :=
  ∃ i j, am_star Q e o C.1 T.1 ∧ am_star Q e o C.2.1 i ∧ am_star Q e o C.2.2 j ∧
    hs_sign Q o sign i T.2.1 ∧ hs_sign Q o sign j T.2.2

theorem hp_correct_total (w : rw_marked Q e o f M D P) (sign : Bool) (h : hp_axes Q e C) :
    ∃ T, hp_correct Q e o sign C T ∧ hp_axes Q e T := by
  obtain ⟨a,ra,ca,_⟩ := am_star_total w h.1
  obtain ⟨i,ri,di,_⟩ := am_star_total w h.2.1
  obtain ⟨j,rj,ej,_⟩ := am_star_total w h.2.2
  obtain ⟨b,ib⟩ := hs_sign_total w sign i
  obtain ⟨c,jc⟩ := hs_sign_total w sign j
  exact ⟨(a,b,c),⟨i,j,ca,di,ej,ib,jc⟩,ra,hs_sign_axis w ri ib,hs_sign_axis w rj jc⟩

theorem hp_zero (w : rw_marked Q e o f M D P) (h : hp_correct Q e o sign C T) :
    hp_same Q T (o,o,o) ↔ hp_same Q C (o,o,o) := by
  obtain ⟨_,_,ca,di,ej,ib,jc⟩ := h
  have l := aq_star_zero w ca
  have m' := (hs_sign_zero w ib).trans (aq_star_zero w di)
  have r' := (hs_sign_zero w jc).trans (aq_star_zero w ej)
  exact ⟨fun z => ⟨l.mp z.1,m'.mp z.2.1,r'.mp z.2.2⟩,
    fun z => ⟨l.mpr z.1,m'.mpr z.2.1,r'.mpr z.2.2⟩⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Distinct scalars with equal cubes satisfy c² + cd + d² = 0.
    Express the result as (c+d)² = cd to compare it with the ball bound. -/
theorem hs_equal_cubes (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o c r) (g : hs_cube Q e o d s)
    (ne : ¬ SameRow Q c d) (rs : SameRow Q r s)
    (sum : IntrinsicSum Q c d k) (cd : am_mul Q e o c d p) :
    am_mul Q e o k k p := by
  obtain ⟨a,cc,ca⟩ := h
  obtain ⟨b,dd,db⟩ := g
  have rc := ad_axis w cc
  have rd := ad_axis w dd
  have dc := aq_comm w cd rd
  have rk := an_sum_axis w rc rd sum
  obtain ⟨u,ck,_⟩ := am_total w rc k
  obtain ⟨v,dk,_⟩ := am_total w rd k
  have ap := ag_distrib w sum cc cd ck
  have pb := ag_distrib w sum dc dd dk
  obtain ⟨t,ut⟩ := (an_group w).reversible.toProbeSum.total u b
  have rt := an_sum_axis w (am_closed w ck rk) (am_closed w dd rd) ut
  obtain ⟨m,da,_⟩ := am_total w rd a
  obtain ⟨n,dp,_⟩ := am_total w rd p
  obtain ⟨_,cp,_⟩ := am_total w rc p
  obtain ⟨_,cb,_⟩ := am_total w rc b
  have pm := az_actions w (ap_star_add w) dc cp cc da
  have bn := az_actions w (ap_star_add w) dd cb cd dp
  obtain ⟨_,cu,_⟩ := am_total w rc u
  obtain ⟨_,du,_⟩ := am_total w rd u
  obtain ⟨_,ct,_⟩ := am_total w rc t
  obtain ⟨_,dt,_⟩ := am_total w rd t
  have rm := ag_distrib w ap ca (am_move w cp am_refl am_refl pm) cu
  have mn := ag_distrib w ap da dp du
  have cn := ag_distrib w ut cu (am_move w cb am_refl am_refl bn) ct
  have eq := (an_group w).single
    ((ag_rows w rs am_refl am_refl).mp (az_rotate w rm mn cn))
    (an_swap w (ag_distrib w ut du db dt))
  have zero := (ro_cases w t).resolve_right (fun nt => ne
    ((am_cancel w nt (aq_comm w ct rt) (aq_comm w dt rt)).mpr eq))
  have uv := az_rotate w ((ag_rows w am_refl am_refl zero).mp ut) (an_swap w pb)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) p).1
  obtain ⟨_,kk,_⟩ := am_total w rk k
  exact am_move w kk am_refl am_refl
    ((an_group w).single (ad_right w (an_group w) sum ck dk kk) uv)

theorem hs_inverse_flip (w : rw_marked Q e o f M D P)
    (h : ac_recip Q e o a b) : ac_recip Q e o b a := by
  rcases h with ⟨ao,bo⟩|mul
  · exact .inl ⟨bo,ao⟩
  exact .inr (am_reverse w mul)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- A minor vanishes when its two products have a common output row. -/
theorem hp_balance (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) :
    SameRow Q r o ↔ ∃ p, am_mul Q e o a y p ∧ am_mul Q e o b x p := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  have g := an_group w
  have qo := (g.reversible.toProbeSum.zero g.origin q).2
  constructor
  · intro z
    have pq := g.single ((ag_rows w am_refl z am_refl).mp sum) qo
    exact ⟨q,am_move w ay am_refl am_refl pq,bx⟩
  rintro ⟨u,au,bu⟩
  have pu := am_congr w ay au am_refl am_refl
  have qu := am_congr w bx bu am_refl am_refl
  exact g.cancel sum qo (am_trans pu (am_rev qu))

theorem hp_pivot (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o)
    (ka : am_mul Q e o k a x) (ay : am_mul Q e o a y p) (bx : am_mul Q e o b x p) :
    am_mul Q e o k b y := by
  obtain ⟨t,kt,_⟩ := am_total w (ad_axis w ka) b
  obtain ⟨u,au,_⟩ := am_total w ra t
  have xb := am_compose w (aq_comm w ka ra) kt au
  have up := am_congr w xb (aq_comm w bx (am_closed w ka ra)) am_refl am_refl
  exact am_move w kt am_refl am_refl ((am_cancel w na au ay).mpr up)

theorem hp_multiple (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (ka : am_mul Q e o k a x) (kb : am_mul Q e o k b y)
    (h : hp_minor Q e o a b x y r) : SameRow Q r o := by
  obtain ⟨p,ay,_⟩ := am_total w ra y
  have xb := am_compose w (aq_comm w ka ra) kb ay
  apply (hp_balance w h).mpr
  obtain ⟨_,_,_,bx,_⟩ := h
  exact ⟨p,ay,aq_comm w xb (ad_axis w bx)⟩

theorem hp_blank (w : rw_marked Q e o f M D P)
    (na : SameRow Q a o) (nb : SameRow Q b o) (h : hp_minor Q e o a b x y r) :
    SameRow Q r o :=
  (hp_balance w h).mpr ⟨o,.inl ⟨na,am_refl⟩,.inl ⟨nb,am_refl⟩⟩

/-- Any nonzero coordinate suffices as a pivot. The disjunction includes
    the case in which the entire first triple is zero. -/
theorem hp_dependence (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (h : hp_wedge Q e o A B C) :
    hp_same Q C (o,o,o) ↔ hp_same Q A (o,o,o) ∨
      ∃ k, am_mul Q e o k A.1 B.1 ∧ am_mul Q e o k A.2.1 B.2.1 ∧
        am_mul Q e o k A.2.2 B.2.2 := by
  constructor
  · intro z
    obtain ⟨p,bz,cy⟩ := (hp_balance w h.1).mp z.1
    obtain ⟨q,cx,az⟩ := (hp_balance w h.2.1).mp z.2.1
    obtain ⟨r,ay,bx⟩ := (hp_balance w h.2.2).mp z.2.2
    rcases ro_cases w A.1 with a0|na
    · rcases ro_cases w A.2.1 with b0|nb
      · rcases ro_cases w A.2.2 with c0|nc
        · exact .inl ⟨a0,b0,c0⟩
        obtain ⟨k,kc⟩ := ap_divide w ha.2.2 hb.2.2 nc
        exact .inr ⟨k,hp_pivot w ha.2.2 nc kc cx az,hp_pivot w ha.2.2 nc kc cy bz,kc⟩
      obtain ⟨k,kb⟩ := ap_divide w ha.2.1 hb.2.1 nb
      exact .inr ⟨k,hp_pivot w ha.2.1 nb kb bx ay,kb,hp_pivot w ha.2.1 nb kb bz cy⟩
    obtain ⟨k,ka⟩ := ap_divide w ha.1 hb.1 na
    exact .inr ⟨k,ka,hp_pivot w ha.1 na ka ay bx,hp_pivot w ha.1 na ka az cx⟩
  rintro (zero|⟨_,ka,kb,kc⟩)
  · exact ⟨hp_blank w zero.2.1 zero.2.2 h.1,hp_blank w zero.2.2 zero.1 h.2.1,
      hp_blank w zero.1 zero.2.1 h.2.2⟩
  exact ⟨hp_multiple w ha.2.1 kb kc h.1,hp_multiple w ha.2.2 kc ka h.2.1,
    hp_multiple w ha.1 ka kb h.2.2⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- Alternating minors are additive in each row. The output representatives
    are specified by the same intrinsic sum used for the inputs. -/
theorem hp_minor_left (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) (g : hp_minor Q e o c d x y s)
    (ac : IntrinsicSum Q a c i) (bd : IntrinsicSum Q b d j)
    (rs : IntrinsicSum Q r s t) : hp_minor Q e o i j x y t := by
  obtain ⟨_,_,ay,bx,qr⟩ := h
  obtain ⟨_,_,cy,dx,vs⟩ := g
  obtain ⟨p,iy,_⟩ := am_total w (an_sum_axis w (ad_axis w ay) (ad_axis w cy) ac) y
  obtain ⟨q,jx,_⟩ := am_total w (an_sum_axis w (ad_axis w bx) (ad_axis w dx) bd) x
  exact ⟨p,q,iy,jx,raq_medial w qr vs (ad_right w (an_group w) bd bx dx jx) rs
    (ad_right w (an_group w) ac ay cy iy)⟩

theorem hp_minor_right (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) (g : hp_minor Q e o a b u v s)
    (xu : IntrinsicSum Q x u i) (yv : IntrinsicSum Q y v j)
    (rs : IntrinsicSum Q r s t) : hp_minor Q e o a b i j t := by
  obtain ⟨_,_,ay,bx,qr⟩ := h
  obtain ⟨_,_,av,bu,vs⟩ := g
  obtain ⟨p,aj,_⟩ := am_total w (ad_axis w ay) j
  obtain ⟨q,bi,_⟩ := am_total w (ad_axis w bx) i
  exact ⟨p,q,aj,bi,raq_medial w qr vs (ag_distrib w xu bx bu bi) rs
    (ag_distrib w yv ay av aj)⟩

theorem hp_minor_scale (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) (lk : am_mul Q e o l k m)
    (la : am_mul Q e o l a i) (lb : am_mul Q e o l b j)
    (kx : am_mul Q e o k x u) (ky : am_mul Q e o k y v)
    (mr : am_mul Q e o m r t) : hp_minor Q e o i j u v t := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  obtain ⟨s,mp,_⟩ := am_total w (ad_axis w mr) p
  obtain ⟨z,mq,_⟩ := am_total w (ad_axis w mr) q
  exact ⟨s,z,aq_quad w lk ay la ky mp,aq_quad w lk bx lb kx mq,
    ag_distrib w sum mq mr mp⟩

theorem hp_minor_self (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b)
    (la : am_mul Q e o l a i) (lb : am_mul Q e o l b j)
    (ka : am_mul Q e o k a u) (kb : am_mul Q e o k b v) :
    hp_minor Q e o i j u v o := by
  obtain ⟨p,ab,_⟩ := am_total w ra b
  obtain ⟨m,lk,_⟩ := am_total w (ad_axis w la) k
  have g := an_group w
  have zero : hp_minor Q e o a b a b o :=
    ⟨p,p,ab,aq_comm w ab rb,(g.reversible.toProbeSum.zero g.origin p).2⟩
  exact hp_minor_scale w zero lk la lb ka kb (am_zero_right w (am_closed w lk (ad_axis w ka)))

theorem hp_transpose (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (h : hp_minor Q e o a b x y r) :
    hp_minor Q e o a x b y r := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  exact ⟨p,q,ay,aq_comm w bx rx,sum⟩

/-- Pair the two off-diagonal terms of a determinant expansion. The
    negative contribution is obtained by reversing the two rows. -/
theorem hp_cross_pair (w : rw_marked Q e o f M D P)
    {a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ : X}
    (rs : Aligned Q e s) (rt : Aligned Q e t)
    (ha : hp_minor Q e o a b x y m) (hu : hp_minor Q e o u v s t n)
    (au : am_mul Q e o a u a₀) (as' : am_mul Q e o a s a₁)
    (bv : am_mul Q e o b v b₀) (bt : am_mul Q e o b t b₁)
    (xu : am_mul Q e o x u x₀) (xs : am_mul Q e o x s x₁)
    (yv : am_mul Q e o y v y₀) (yt : am_mul Q e o y t y₁)
    (mn : am_mul Q e o m n r) :
    ∃ i j, hp_minor Q e o a₀ a₁ y₀ y₁ i ∧ hp_minor Q e o b₀ b₁ x₀ x₁ j ∧
      IntrinsicSum Q i j r := by
  obtain ⟨p,q,ay,bx,sum⟩ := ha
  obtain ⟨c,d,ut,vs,dn⟩ := hu
  obtain ⟨i,pn,_⟩ := am_total w (am_closed w ay (ad_axis w yt)) n
  obtain ⟨k,qn,_⟩ := am_total w (am_closed w bx (ad_axis w xu)) n
  obtain ⟨l,nl,_⟩ := (an_group w).inverse n
  obtain ⟨j,ql,_⟩ := am_total w (ad_axis w qn) l
  have forward : hp_minor Q e o u s v t n := ⟨c,d,ut,aq_comm w vs rs,dn⟩
  have back : hp_minor Q e o v t u s l := ⟨d,c,vs,aq_comm w ut rt,ro_back w dn nl⟩
  have kj := ag_distrib w nl qn ql (am_zero_right w (ad_axis w qn))
  exact ⟨i,j,hp_minor_scale w forward ay au as' yv yt pn,
    hp_minor_scale w back bx bv bt xu xs ql,
    ro_back w (an_swap w (ad_right w (an_group w) sum qn mn pn)) kj⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- Three successive differences on a closed cycle add to zero. -/
theorem hp_cycle (w : rw_marked Q e o f M D P)
    (qi : IntrinsicSum Q q i p) (pj : IntrinsicSum Q p j r)
    (rk : IntrinsicSum Q r k q) (jk : IntrinsicSum Q j k t) :
    IntrinsicSum Q i t o := by
  have g := an_group w
  have pt := az_rotate w pj jk rk
  obtain ⟨z,iz⟩ := g.reversible.toProbeSum.total i t
  have qz := az_rotate w qi iz pt
  have zo := g.cancel qz (g.reversible.toProbeSum.zero g.origin q).2 am_refl
  exact (ag_rows w am_refl am_refl zo).mp iz

/-- Multiply the minors by the coordinates of the first input.
    The adjacent cubic terms agree by commutation of the scalar actions. -/
theorem hp_first_dot (w : rw_marked Q e o f M D P)
    (h : hp_wedge Q e o A B C)
    (ai : am_mul Q e o A.1 C.1 i) (bj : am_mul Q e o A.2.1 C.2.1 j)
    (ck : am_mul Q e o A.2.2 C.2.2 k) (jk : IntrinsicSum Q j k t) :
    IntrinsicSum Q i t o := by
  obtain ⟨⟨p,q,bz,cy,s₀⟩,⟨r,s,cx,az,s₁⟩,u,v,ay,bx,s₂⟩ := h
  obtain ⟨p',ap,_⟩ := am_total w (ad_axis w ai) p
  obtain ⟨q',aq,_⟩ := am_total w (ad_axis w ai) q
  obtain ⟨r',br,_⟩ := am_total w (ad_axis w bj) r
  obtain ⟨s',bs,_⟩ := am_total w (ad_axis w bj) s
  obtain ⟨u',cu,_⟩ := am_total w (ad_axis w ck) u
  obtain ⟨v',cv,_⟩ := am_total w (ad_axis w ck) v
  have ps := az_actions w (ap_star_add w) bz ap az bs
  have rv := az_actions w (ap_star_add w) cx br bx cv
  have uq := az_actions w (ap_star_add w) ay cu cy aq
  exact hp_cycle w (ag_distrib w s₀ aq ai ap)
    (ag_distrib w s₁ (am_move w bs am_refl am_refl (am_rev ps)) bj br)
    (ag_distrib w s₂ (am_move w cv am_refl am_refl (am_rev rv)) ck
      (am_move w cu am_refl am_refl uq)) jk

theorem hp_reflect_minor (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (ry : Aligned Q e y)
    (h : hp_minor Q e o a b x y r) : hp_minor Q e o y x b a r := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  exact ⟨p,q,aq_comm w ay ry,aq_comm w bx rx,sum⟩

/-- Exchanging the two inputs and the final two axes preserves the
    orientation. Thus the first dot calculation also gives the second. -/
theorem hp_second_dot (w : rw_marked Q e o f M D P)
    (axes : hp_axes Q e B) (h : hp_wedge Q e o A B C)
    (ai : am_mul Q e o B.1 C.1 i) (bj : am_mul Q e o B.2.1 C.2.1 j)
    (ck : am_mul Q e o B.2.2 C.2.2 k) (jk : IntrinsicSum Q j k t) :
    IntrinsicSum Q i t o := by
  have flip : hp_wedge Q e o (B.1,B.2.2,B.2.1) (A.1,A.2.2,A.2.1) (C.1,C.2.2,C.2.1) :=
    ⟨hp_reflect_minor w axes.2.1 axes.2.2 h.1,
     hp_reflect_minor w axes.1 axes.2.1 h.2.2,
     hp_reflect_minor w axes.2.2 axes.1 h.2.1⟩
  exact hp_first_dot w flip ai ck bj (an_swap w jk)

theorem hp_sign_sum (w : rw_marked Q e o f M D P)
    (ax : hs_sign Q o sign a x) (by' : hs_sign Q o sign b y) (ab : IntrinsicSum Q a b t) :
    ∃ z, IntrinsicSum Q x y z ∧ hs_sign Q o sign z t := by
  cases sign with
  | true => exact ⟨t,(ag_rows w ax by' am_refl).mp ab,am_refl⟩
  | false =>
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    obtain ⟨z,nz,_⟩ := am_total w (an_axis w en).1 t
    exact ⟨z,ag_distrib w ab ((an_left w en).mpr ax) ((an_left w en).mpr by') nz,
      an_swap w ((an_left w en).mp nz)⟩

/-- Evaluate the signed pairing against a corrected triple. The two sign
    changes cancel, leaving the original three-term determinant expansion. -/
theorem hp_expansion (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (zt : hp_coords Q e o f T z)
    (ct : hp_correct Q e o sign C T)
    (ai : am_mul Q e o A.1 C.1 i) (bj : am_mul Q e o A.2.1 C.2.1 j)
    (ck : am_mul Q e o A.2.2 C.2.2 k) (jk : IntrinsicSum Q j k t)
    (sum : IntrinsicSum Q i t r) : hs_pair Q e o sign A.1 x T.1 z r := by
  obtain ⟨ha,_,af,ax⟩ := xa
  obtain ⟨_,_,tf,tz⟩ := zt
  obtain ⟨_,_,ca,di,ej,ib,jc⟩ := ct
  obtain ⟨u,du⟩ := hs_sign_total w sign C.2.1
  obtain ⟨v,ev⟩ := hs_sign_total w sign C.2.2
  have bu := hs_sign_star w (am_star_rev w di) ib du
  have cv := hs_sign_star w (am_star_rev w ej) jc ev
  obtain ⟨p,bp,_⟩ := am_total w ha.2.1 u
  obtain ⟨q,cq,_⟩ := am_total w ha.2.2 v
  obtain ⟨h,pq,ht⟩ := hp_sign_sum w (hs_sign_scale w du bj bp) (hs_sign_scale w ev ck cq) jk
  exact ⟨C.1,i,h,t,am_star_rev w ca,ai,ap_formula w ax af tz tf bu cv bp cq pq,ht,sum⟩

theorem hp_incidence (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y) (zt : hp_coords Q e o f T z)
    (h : hp_wedge Q e o A B C) (ct : hp_correct Q e o sign C T) :
    hs_pair Q e o sign A.1 x T.1 z o ∧ hs_pair Q e o sign B.1 y T.1 z o := by
  have eval {U : X × X × X} {v : X} (vu : hp_coords Q e o f U v)
      (zero : ∀ {i j k t : X}, am_mul Q e o U.1 C.1 i → am_mul Q e o U.2.1 C.2.1 j →
        am_mul Q e o U.2.2 C.2.2 k → IntrinsicSum Q j k t → IntrinsicSum Q i t o) :
      hs_pair Q e o sign U.1 v T.1 z o := by
    obtain ⟨i,ai,_⟩ := am_total w vu.1.1 C.1
    obtain ⟨j,bj,_⟩ := am_total w vu.1.2.1 C.2.1
    obtain ⟨k,ck,_⟩ := am_total w vu.1.2.2 C.2.2
    obtain ⟨t,jk⟩ := (an_group w).reversible.toProbeSum.total j k
    exact hp_expansion w vu zt ct ai bj ck jk (zero ai bj ck jk)
  exact ⟨eval xa (hp_first_dot w h),eval yb (hp_second_dot w yb.1 h)⟩

theorem hp_construct (w : rw_marked Q e o f M D P) (sign : Bool)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y) :
    ∃ C T z, hp_wedge Q e o A B C ∧ hp_correct Q e o sign C T ∧ hp_coords Q e o f T z ∧
      hs_pair Q e o sign A.1 x T.1 z o ∧ hs_pair Q e o sign B.1 y T.1 z o ∧
      (hp_same Q T (o,o,o) ↔ hp_same Q C (o,o,o)) := by
  obtain ⟨C,h⟩ := hp_total w xa.1 B
  obtain ⟨T,ct,axes⟩ := hp_correct_total w sign (hp_wedge_axes w yb.1 h)
  obtain ⟨z,zt⟩ := hp_coords_total w axes
  have both := hp_incidence w xa yb zt h ct
  exact ⟨C,T,z,h,ct,zt,both.1,both.2,hp_zero w ct⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Equality of two rows is decidable by testing their difference at
    the origin. The disjunction is local to the marked relation. -/
theorem hs_row_cases (w : rw_marked Q e o f M D P) (a b : X) :
    SameRow Q a b ∨ ¬ SameRow Q a b := by
  have g := an_group w
  obtain ⟨x,bx⟩ := g.reversible.onto b a
  have bo := (g.reversible.toProbeSum.zero g.origin b).2
  rcases ro_cases w x with xo|nx
  · exact .inl (g.single ((ag_rows w am_refl xo am_refl).mp bx) bo)
  exact .inr (fun h => nx (g.cancel bx bo h))

/-- If k and l have squares separated by the same difference as k and
    l themselves, their difference vanishes unless k + l is the unit. -/
theorem hs_square_gap (w : rw_marked Q e o f M D P)
    (kk : am_mul Q e o k k q) (ll : am_mul Q e o l l r)
    (lp : IntrinsicSum Q l p k) (rp : IntrinsicSum Q r p q)
    (sum : IntrinsicSum Q l k t) (ne : ¬ SameRow Q e t) : SameRow Q p o := by
  have g := an_group w
  have rk := ad_axis w kk
  have rl := ad_axis w ll
  have rt := an_sum_axis w rl rk sum
  have rp' := az_diff_axis w rl rk lp
  obtain ⟨_,lk,_⟩ := am_total w rl k
  obtain ⟨_,li,_⟩ := am_total w rl p
  obtain ⟨_,kj,_⟩ := am_total w rk p
  obtain ⟨_,tv,_⟩ := am_total w rt p
  have mid := ag_distrib w lp ll li lk
  have last := ag_distrib w lp (aq_comm w lk rk) kj kk
  have eq := g.cancel rp (az_rotate w mid (ad_right w g sum li kj tv) last) am_refl
  exact (ro_cases w p).resolve_right (fun np =>
    ne ((am_cancel w np (am_one_right w rp') (aq_comm w tv rp')).mpr eq))

/-- The factors on opposite faces sum to 2. If both pairs satisfy the
    nontrivial cubic collision equation, the two opposite factors agree. -/
theorem hs_opposite_factors (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (cu : IntrinsicSum Q c u t) (dv : IntrinsicSum Q d v t)
    (cd : am_mul Q e o c d q) (uv : am_mul Q e o u v r)
    (sum : IntrinsicSum Q c d k) (other : IntrinsicSum Q u v l)
    (kk : am_mul Q e o k k q) (ll : am_mul Q e o l l r)
    (rd : Aligned Q e d) (rv : Aligned Q e v) : SameRow Q c v := by
  have g := an_group w
  have rt := an_sum_axis w am_unit am_unit two
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨x,vx⟩ := g.reversible.onto v c
  have ux := az_difference w cu (an_swap w dv) vx
  obtain ⟨p,tx,_⟩ := am_total w rt x
  have xx := ad_right w g two am_one_left am_one_left tx
  have lp := raq_medial w ux vx other xx (an_swap w sum)
  obtain ⟨_,vx',_⟩ := am_total w rv x
  obtain ⟨_,dx,_⟩ := am_total w rd x
  obtain ⟨_,vd,_⟩ := am_total w rv d
  have mid := ag_distrib w ux (aq_comm w uv rv) vx' vd
  have last := ag_distrib w vx (aq_comm w vd rd) dx (aq_comm w cd rd)
  have rp := az_rotate w mid (ad_right w g (an_swap w dv) vx' dx tx) last
  obtain ⟨four,tt⟩ := g.reversible.toProbeSum.total t t
  have lk := raq_medial w (an_swap w cu) (an_swap w dv) other sum tt
  have et : ro_less Q e o e t := ⟨e,ro_unit w,two⟩
  have tf : ro_less Q e o t four := ⟨t,pt,tt⟩
  have po := hs_square_gap w kk ll lp rp lk (ro_strict w (ro_trans w et tf))
  have xo := ((am_zero w tx).mp po).resolve_left pt.2
  exact g.single ((ag_rows w am_refl xo am_refl).mp vx) (g.reversible.toProbeSum.zero g.origin v).2

/-- Compare both shifted cubes. A nonidentical pair must be opposite. -/
theorem hs_joint_opposite (w : rw_marked Q e o f M D P)
    (ai : IntrinsicSum Q a i o) (bj : IntrinsicSum Q b j o)
    (ar : ac_shift Q e o a r) (br : ac_shift Q e o b r)
    (is' : ac_shift Q e o i s) (js : ac_shift Q e o j s)
    (ne : ¬ SameRow Q a b) : IntrinsicSum Q a b o := by
  obtain ⟨c,_,ec,cc,cr⟩ := ar
  obtain ⟨d,_,ed,dd,dr⟩ := br
  obtain ⟨u,_,eu,uu,us⟩ := is'
  obtain ⟨v,_,ev,vv,vs⟩ := js
  have g := an_group w
  have nij : ¬ SameRow Q i j := fun h => ne (an_unique w
    (an_swap w ai) (an_swap w ((ag_rows w am_refl (am_rev h) am_refl).mp bj)))
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  have to' := (g.reversible.toProbeSum.zero g.origin t).2
  have cu := raq_medial w two ai ec eu to'
  have dv := raq_medial w two bj ed ev to'
  obtain ⟨k,sum⟩ := g.reversible.toProbeSum.total c d
  obtain ⟨l,other⟩ := g.reversible.toProbeSum.total u v
  obtain ⟨_,cd,_⟩ := am_total w (ad_axis w cc) d
  obtain ⟨_,uv,_⟩ := am_total w (ad_axis w uu) v
  have kk := hs_equal_cubes w ⟨_,cc,cr⟩ ⟨_,dd,dr⟩ (fun h => ne (g.cancel ec ed h)) am_refl sum cd
  have ll := hs_equal_cubes w ⟨_,uu,us⟩ ⟨_,vv,vs⟩ (fun h => nij (g.cancel eu ev h)) am_refl other uv
  have cv := hs_opposite_factors w two cu dv cd uv sum other kk ll (ad_axis w dd) (ad_axis w vv)
  exact an_swap w ((ag_rows w am_refl (am_rev (g.cancel ec ev cv)) am_refl).mp bj)

/-- At a collision between opposites, (1+a)(1+b) is both 4 and 1+ab. -/
theorem hs_trapped_product (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n)
    (ra : Aligned Q e a) (ab : IntrinsicSum Q a b o) (ne : ¬ SameRow Q a b)
    (ar : ac_shift Q e o a r) (br : ac_shift Q e o b r) : am_mul Q e o a b n := by
  obtain ⟨c,_,ec,cc,cr⟩ := ar
  obtain ⟨d,_,ed,dd,dr⟩ := br
  have g := an_group w
  have sum := raq_medial w two ab ec ed (g.reversible.toProbeSum.zero g.origin t).2
  obtain ⟨p,ap,_⟩ := am_total w ra b
  obtain ⟨_,au,_⟩ := am_total w ra d
  obtain ⟨_,cd,_⟩ := am_total w (ad_axis w cc) d
  have tt := hs_equal_cubes w ⟨_,cc,cr⟩ ⟨_,dd,dr⟩ (fun h => ne (g.cancel ec ed h)) am_refl sum cd
  have four := ad_right w g two am_one_left am_one_left tt
  have en := az_rotate w two (an_swap w three) four
  obtain ⟨z,ep⟩ := g.reversible.toProbeSum.total e p
  have du := ad_right w g ec am_one_left au cd
  have pu := an_swap w (ag_distrib w ed (am_one_right w ra) ap au)
  have zo := raq_medial w ed pu ep (an_swap w ab) du
  have eq := g.single (g.reversible.toProbeSum.zero g.origin z).2 zo
  exact am_move w ap am_refl am_refl (g.cancel ep en eq)

/-- This is the complete exceptional case needed for cancellation. -/
theorem hs_shift_ambiguity (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n) (ra : Aligned Q e a)
    (ai : IntrinsicSum Q a i o) (bj : IntrinsicSum Q b j o)
    (ar : ac_shift Q e o a r) (br : ac_shift Q e o b r)
    (is' : ac_shift Q e o i s) (js : ac_shift Q e o j s) :
    SameRow Q a b ∨ (IntrinsicSum Q a b o ∧ am_mul Q e o a b n) := by
  rcases hs_row_cases w a b with h|ne
  · exact .inl h
  have ab := hs_joint_opposite w ai bj ar br is' js ne
  exact .inr ⟨ab,hs_trapped_product w two three ra ab ne ar br⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- The recovered cone is pointed. A compact homogeneous null vector
    has zero leading coordinate and zero plane component. -/
theorem hs_anisotropic (w : rw_marked Q e o f M D P) :
    hs_pair Q e o true a x a x o ↔ SameRow Q a o ∧ SameRow Q x o := by
  constructor
  · rintro ⟨_,_,_,_,ai,prod,xx,vt,sum⟩
    have pos := ro_transport w (ro_diag w xx) vt
    have z := ro_proper w (rr_norm w ai prod) pos sum
    have ao := ((am_zero w prod).mp z.1).elim id (aq_star_zero w ai).mp
    exact ⟨ao,(ah_anisotropic w xx).mp (am_trans vt z.2)⟩
  rintro ⟨ao,xo⟩
  have z := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  exact ⟨o,o,o,o,.inl ⟨ao,am_refl⟩,.inl ⟨ao,am_refl⟩,
    ap_compat w (ap_zero w x) (am_rev xo) am_refl am_refl,am_refl,z⟩

theorem hp_compact_null (w : rw_marked Q e o f M D P) (xa : hp_coords Q e o f A x) :
    hs_pair Q e o true A.1 x A.1 x o ↔ hp_same Q A (o,o,o) := by
  obtain ⟨h,_,bf,sum⟩ := xa
  have z := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have eq := av_same w sum bf h.2.1 z am_zero_left (am_null w)
  exact (hs_anisotropic w).trans
    ⟨fun p => ⟨p.1,eq.mp p.2⟩,fun p => ⟨p.1,eq.mpr p.2⟩⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

theorem hp_correct_rev (w : rw_marked Q e o f M D P)
    (ct : hp_correct Q e o sign C T) : hp_correct Q e o sign T C := by
  obtain ⟨_,_,ca,di,ej,ib,jc⟩ := ct
  obtain ⟨u,du⟩ := hs_sign_total w sign C.2.1
  obtain ⟨v,ev⟩ := hs_sign_total w sign C.2.2
  exact ⟨u,v,am_star_rev w ca,hs_sign_star w (am_star_rev w di) ib du,
    hs_sign_star w (am_star_rev w ej) jc ev,hs_reverse_sign w du,hs_reverse_sign w ev⟩

theorem hp_epsilon (w : rw_marked Q e o f M D P)
    (el : hs_sign Q o sign e l) (ab : hs_sign Q o sign a b) : am_mul Q e o l a b := by
  cases sign with
  | true => exact am_move w am_one_left el am_refl ab
  | false => exact (an_left w el).mpr ab

theorem hp_minor_star (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r)
    (ai : am_star Q e o a i) (bj : am_star Q e o b j)
    (xu : am_star Q e o x u) (yv : am_star Q e o y v) (rt : am_star Q e o r t) :
    hp_minor Q e o i j u v t := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  obtain ⟨c,iv,_⟩ := am_total w (am_star_axis w (am_star_rev w ai)) v
  obtain ⟨d,ju,_⟩ := am_total w (am_star_axis w (am_star_rev w bj)) u
  obtain ⟨z,dt⟩ := (an_group w).reversible.toProbeSum.total d t
  have pc := ac_star_product w ai yv ay iv
  have pz := ap_star_add w (ac_star_product w bj xu bx ju) rt sum dt
  exact ⟨c,d,iv,ju,(ag_rows w am_refl am_refl (am_star_congr w pz pc am_refl)).mp dt⟩

theorem hp_columns (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (rj : Aligned Q e j)
    (h : hp_minor Q e o a b x y r) (lk : am_mul Q e o l k m)
    (la : am_mul Q e o l a i) (lx : am_mul Q e o l x u)
    (kb : am_mul Q e o k b j) (ky : am_mul Q e o k y v)
    (mr : am_mul Q e o m r t) : hp_minor Q e o i j u v t :=
  hp_transpose w rj (hp_minor_scale w (hp_transpose w rx h) lk la lx kb ky mr)

/-- The correction J applied to conjugate coordinates acts on the three
    alternating minors by the very same J. The first minor gets two signs. -/
theorem hp_correct_wedge (w : rw_marked Q e o f M D P)
    (au : hp_correct Q e o sign A U) (bv : hp_correct Q e o sign B V)
    (ct : hp_correct Q e o sign C T) (ab : hp_wedge Q e o A B C) :
    hp_wedge Q e o U V T := by
  obtain ⟨_,_,a₀,a₁,a₂,u₁,u₂⟩ := au
  obtain ⟨_,_,b₀,b₁,b₂,v₁,v₂⟩ := bv
  obtain ⟨_,_,c₀,c₁,c₂,t₁,t₂⟩ := ct
  obtain ⟨l,el⟩ := hs_sign_total w sign e
  have ll := hp_epsilon w el (hs_reverse_sign w el)
  have p₁ := hp_epsilon w el u₁
  have p₂ := hp_epsilon w el u₂
  have q₁ := hp_epsilon w el v₁
  have q₂ := hp_epsilon w el v₂
  have axis {a b : X} (h : am_star Q e o a b) := am_star_axis w (am_star_rev w h)
  exact ⟨hp_columns w (axis b₁) (am_closed w p₂ (axis a₂))
      (hp_minor_star w ab.1 a₁ a₂ b₁ b₂ c₀) ll p₁ q₁ p₂ q₂ am_one_left,
    hp_columns w (axis b₂) (axis a₀) (hp_minor_star w ab.2.1 a₂ a₀ b₂ b₀ c₁)
      (am_one_right w (ad_axis w ll)) p₂ q₂ am_one_left am_one_left (hp_epsilon w el t₁),
    hp_columns w (axis b₀) (am_closed w p₁ (axis a₁))
      (hp_minor_star w ab.2.2 a₀ a₁ b₀ b₁ c₂) am_one_left am_one_left am_one_left p₁ q₁
      (hp_epsilon w el t₂)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

/-- The three-term contraction before adjoint and signature correction. -/
def hp_dot (Q : X → X → Prop) (e o : X) (A U : X × X × X) (r : X) :=
  ∃ i j k t, am_mul Q e o A.1 U.1 i ∧ am_mul Q e o A.2.1 U.2.1 j ∧
    am_mul Q e o A.2.2 U.2.2 k ∧ IntrinsicSum Q j k t ∧ IntrinsicSum Q i t r

theorem hp_dot_total (w : rw_marked Q e o f M D P)
    (h : hp_axes Q e A) (U : X × X × X) : ∃ r, hp_dot Q e o A U r := by
  obtain ⟨i,ai,_⟩ := am_total w h.1 U.1
  obtain ⟨j,bj,_⟩ := am_total w h.2.1 U.2.1
  obtain ⟨k,ck,_⟩ := am_total w h.2.2 U.2.2
  obtain ⟨t,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  obtain ⟨r,it⟩ := (an_group w).reversible.toProbeSum.total i t
  exact ⟨r,i,j,k,t,ai,bj,ck,jk,it⟩

theorem hp_dot_swap (w : rw_marked Q e o f M D P)
    (h : hp_axes Q e U) (d' : hp_dot Q e o A U r) : hp_dot Q e o U A r := by
  obtain ⟨i,j,k,t,ai,bj,ck,jk,it⟩ := d'
  exact ⟨i,j,k,t,aq_comm w ai h.1,aq_comm w bj h.2.1,aq_comm w ck h.2.2,jk,it⟩

theorem hp_evaluate (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (zt : hp_coords Q e o f T z)
    (ct : hp_correct Q e o sign C T) (dot : hp_dot Q e o A C r) :
    hs_pair Q e o sign A.1 x T.1 z r := by
  obtain ⟨_,_,_,_,ai,bj,ck,jk,it⟩ := dot
  exact hp_expansion w xa zt ct ai bj ck jk it

/-- Cauchy-Binet for two rows in three coordinates. Each repeated index
    contributes zero. The six remaining terms pair into three products. -/
theorem hp_binet (w : rw_marked Q e o f M D P)
    (hu : hp_axes Q e U) (hv : hp_axes Q e V)
    (ab : hp_wedge Q e o A B C) (uv : hp_wedge Q e o U V W)
    (au : hp_dot Q e o A U i) (av : hp_dot Q e o A V j)
    (bu : hp_dot Q e o B U k) (bv : hp_dot Q e o B V l)
    (cw : hp_dot Q e o C W r) : hp_minor Q e o i j k l r := by
  obtain ⟨_,_,_,_,a₀,a₁,a₂,a₁₂,ai⟩ := au
  obtain ⟨_,_,_,_,b₀,b₁,b₂,b₁₂,bj⟩ := av
  obtain ⟨_,_,_,_,x₀,x₁,x₂,x₁₂,xk⟩ := bu
  obtain ⟨_,_,_,_,y₀,y₁,y₂,y₁₂,yl⟩ := bv
  obtain ⟨d₀,d₁,d₂,tail,c₀,c₁,c₂,dt,dr⟩ := cw
  have h₀ := hp_minor_self w hu.1 hv.1 a₀ b₀ x₀ y₀
  have h₁ := hp_minor_self w hu.2.1 hv.2.1 a₁ b₁ x₁ y₁
  have h₂ := hp_minor_self w hu.2.2 hv.2.2 a₂ b₂ x₂ y₂
  obtain ⟨m₁₂,m₂₁,h₁₂,h₂₁,s₀⟩ := hp_cross_pair w hv.2.1 hv.2.2 ab.1 uv.1
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ c₀
  obtain ⟨m₂₀,m₀₂,h₂₀,h₀₂,s₁⟩ := hp_cross_pair w hv.2.2 hv.1 ab.2.1 uv.2.1
    a₂ b₂ a₀ b₀ x₂ y₂ x₀ y₀ c₁
  obtain ⟨m₀₁,m₁₀,h₀₁,h₁₀,s₂⟩ := hp_cross_pair w hv.1 hv.2.1 ab.2.2 uv.2.2
    a₀ b₀ a₁ b₁ x₀ y₀ x₁ y₁ c₂
  have g := an_group w
  obtain ⟨r₀,row₀⟩ := g.reversible.toProbeSum.total m₀₁ m₀₂
  obtain ⟨r₁,row₁⟩ := g.reversible.toProbeSum.total m₁₀ m₁₂
  obtain ⟨r₂,row₂⟩ := g.reversible.toProbeSum.total m₂₀ m₂₁
  obtain ⟨v,col⟩ := g.reversible.toProbeSum.total m₁₀ m₂₀
  obtain ⟨z,last⟩ := g.reversible.toProbeSum.total v d₀
  have mid := raq_medial w col s₀ row₁ row₂ last
  have top := raq_medial w s₂ (an_swap w s₁) row₀ col (an_swap w dt)
  have all := az_rotate w top last (an_swap w dr)
  have p₀ := hp_minor_right w h₀ (hp_minor_right w h₀₁ h₀₂ x₁₂ y₁₂ row₀)
    xk yl (g.reversible.toProbeSum.zero g.origin r₀).1
  have p₁ := hp_minor_right w h₁₀
    (hp_minor_right w h₁ h₁₂ x₁₂ y₁₂ (g.reversible.toProbeSum.zero g.origin m₁₂).1) xk yl row₁
  have p₂ := hp_minor_right w h₂₀
    (hp_minor_right w h₂₁ h₂ x₁₂ y₁₂ (g.reversible.toProbeSum.zero g.origin m₂₁).2) xk yl row₂
  exact hp_minor_left w p₀ (hp_minor_left w p₁ p₂ a₁₂ b₁₂ mid) ai bj all

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Two positions have a common output on each of the ordered tables.
    This makes no demand on any other row. -/
def hs_match (K L : X → X → X → Prop) (x y u v : X) :=
  (∃ r, K x y r ∧ K u v r) ∧ (∃ s, L x y s ∧ L u v s)

/-- The inverse extended by zero is involutive. Thus a common reciprocal
    cell gives a common cube even at a pole. -/
theorem hs_match_ambiguity (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b) (h : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) :
    SameRow Q a b ∨ (IntrinsicSum Q a b o ∧ am_mul Q e o a b n) := by
  obtain ⟨⟨r,⟨_,xx,ar⟩,_,uu,br⟩,_,⟨_,i,s,yy,ai,is',sp⟩,_,j,_,vv,bj,js,jp⟩ := h
  have eq := ac_recip_unique w (hs_inverse_flip w jp) (hs_inverse_flip w sp) am_refl
  exact hs_shift_ambiguity w two three xy.1
    ((ag_rows w (ap_unique w yy xy) am_refl am_refl).mp ai)
    ((ag_rows w (ap_unique w vv uv) am_refl am_refl).mp bj)
    (hs_shift_move w ar (ap_unique w xx xy) am_refl)
    (hs_shift_move w br (ap_unique w uu uv) am_refl) is' (hs_shift_move w js am_refl eq)

/-- A second observation at twice the first argument removes the
    exceptional pair. An exceptional product would be both 3 and 4·3. -/
theorem hs_match_twice (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (xx : IntrinsicSum Q x x z) (uu : IntrinsicSum Q u u p)
    (h : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) (k' : hs_match (ac_compact Q e o) (ac_partner Q e o) z y p v) :
    ap_value Q e o u v a := by
  have g := an_group w
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨n,three⟩ := g.reversible.toProbeSum.total t e
  have rt := an_sum_axis w am_unit am_unit two
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pn := ro_rise w pt.1 (ro_unit w) three
  obtain ⟨b,uv,_⟩ := ap_total w u v
  rcases hs_match_ambiguity w two three xy uv h with eq|⟨_,ab⟩
  · exact ap_compat w uv am_refl am_refl (am_rev eq)
  obtain ⟨_,ta,_⟩ := am_total w rt a
  obtain ⟨_,tb,_⟩ := am_total w rt b
  have zy := ap_add w xy xy xx (ad_right w g two am_one_left am_one_left ta)
  have pv := ap_add w uv uv uu (ad_right w g two am_one_left am_one_left tb)
  rcases hs_match_ambiguity w two three zy pv k' with eq|⟨_,dbl⟩
  · exact ap_compat w uv am_refl am_refl (am_rev ((am_cancel w pt.2 ta tb).mpr eq))
  obtain ⟨four,tt,_⟩ := am_total w rt t
  have rf := am_closed w tt rt
  obtain ⟨_,fn',_⟩ := am_total w rf n
  have eq := am_congr w dbl (aq_quad w tt ab ta tb fn') am_refl am_refl
  have rn := an_sum_axis w rt am_unit three
  have ef := (am_cancel w pn.2 (am_one_right w rn) (aq_comm w fn' rn)).mpr eq
  have tf : ro_less Q e o t four := ⟨t,pt,ad_right w g two am_one_left am_one_left tt⟩
  have et : ro_less Q e o e t := ⟨e,ro_unit w,two⟩
  exact (ro_strict w (ro_trans w et tf) ef).elim

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

/-- The pole, with all three triples tied to their plane representatives. -/
def hp_polar (Q : X → X → Prop) (e o f : X) (sign : Bool)
    (A : X × X × X) (x : X) (B : X × X × X) (y : X) (T : X × X × X) (p : X) :=
  hp_coords Q e o f A x ∧ hp_coords Q e o f B y ∧ hp_coords Q e o f T p ∧
    ∃ C, hp_wedge Q e o A B C ∧ hp_correct Q e o sign C T

theorem hp_polar_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y) :
    ∃ T p, hp_polar Q e o f sign A x B y T p := by
  obtain ⟨C,T,p,ab,ct,tp,_⟩ := hp_construct w sign xa yb
  exact ⟨T,p,xa,yb,tp,C,ab,ct⟩

theorem hp_read_dot (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (zt : hp_coords Q e o f T z)
    (ct : hp_correct Q e o sign C T) (h : hs_pair Q e o sign A.1 x T.1 z r) :
    hp_dot Q e o A C r := by
  obtain ⟨_,dot⟩ := hp_dot_total w xa.1 C
  have eq := hs_unique w (hp_evaluate w xa zt ct dot) h
  obtain ⟨i,j,k,t,ai,bj,ck,jk,it⟩ := dot
  exact ⟨i,j,k,t,ai,bj,ck,jk,(ag_rows w am_refl am_refl eq).mp it⟩

/-- First argument linear. The determinant gives the pairing with the
    SECOND pole first. No independence or nonnull premise is needed. -/
theorem hp_lagrange_minor (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s)
    (af : hs_pair Q e o sign A.1 x F.1 u i) (ag : hs_pair Q e o sign A.1 x G.1 v j)
    (bf : hs_pair Q e o sign B.1 y F.1 u k) (bg : hs_pair Q e o sign B.1 y G.1 v l) :
    hp_minor Q e o i j k l r ↔ hs_pair Q e o sign Z.1 s T.1 p r := by
  obtain ⟨xa,yb,tp,C,ab,ct⟩ := left
  obtain ⟨uf,vg,zs,W,fg,wz⟩ := right
  obtain ⟨U,fu,hu⟩ := hp_correct_total w sign uf.1
  obtain ⟨V,gv,hv⟩ := hp_correct_total w sign vg.1
  have uv := hp_correct_wedge w fu gv wz fg
  have au := hp_read_dot w xa uf (hp_correct_rev w fu) af
  have av := hp_read_dot w xa vg (hp_correct_rev w gv) ag
  have bu := hp_read_dot w yb uf (hp_correct_rev w fu) bf
  have bv := hp_read_dot w yb vg (hp_correct_rev w gv) bg
  have hc := hp_wedge_axes w yb.1 ab
  have det := hp_binet w (r := r) hu hv ab uv au av bu bv
  constructor
  · intro h
    obtain ⟨_,dot⟩ := hp_dot_total w hc Z
    have eq := hp_minor_unique w (hp_binet w hu hv ab uv au av bu bv dot) h
    obtain ⟨i',j',k',t',ai,bj,ck,jk,it⟩ := dot
    have cz : hp_dot Q e o C Z r :=
      ⟨i',j',k',t',ai,bj,ck,jk,(ag_rows w am_refl am_refl eq).mp it⟩
    exact hp_evaluate w zs tp ct (hp_dot_swap w zs.1 cz)
  exact fun h => det (hp_dot_swap w hc (hp_read_dot w zs tp ct h))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k m p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R : X → X → Prop}

theorem hs_match_tables
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : hs_match K L x y u v) : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v := by
  obtain ⟨⟨r,xy,uv⟩,s,yx,vu⟩ := h
  exact ⟨⟨r,(first x y r).mp xy,(first u v r).mp uv⟩,
    s,(second x y s).mp yx,(second u v s).mp vu⟩

theorem hs_match_of_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : ∀ r, K x y r → K u v r) (g : ∀ s, L x y s → L u v s) : hs_match K L x y u v := by
  obtain ⟨⟨r,kr,_⟩,s,ls,_⟩ := ac_total w x y
  have xy := (first x y r).mpr kr
  have yx := (second x y s).mpr ls
  exact ⟨⟨r,xy,h r xy⟩,s,yx,g s yx⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k m p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R : X → X → Prop}

/-- A row of K that always admits the same output singles out the
    unit row of output names. It need not single out one name. -/
def hs_unit (K : X → X → X → Prop) (i : X) := ∃ u, ConstantRow K u i

theorem hs_unit_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    hs_unit K i ↔ SameRow Q e i := by
  constructor
  · rintro ⟨u,h⟩
    exact ac_compact_unique w (ac_unit w (ap_null w (ra_origin w) u)).1 ((first u o i).mp (h o))
  intro ei
  refine ⟨o,?_⟩
  intro x
  obtain ⟨a,p,s⟩ := (ac_unit w (ap_zero w x)).1
  exact (first o x i).mpr ⟨a,p,hs_shift_move w s am_refl ei⟩

theorem hs_scalar_named (w : rw_marked Q e o f M D P) (ei : SameRow Q e i)
    (ra : Aligned Q e a) : ap_value Q e o a i a :=
  ap_compat w (ap_scalar w ra) am_refl ei am_refl

/-- The comparison uses only the two tables, a mark, and the incidence
    relation read from one of the tables. It does not name an origin,
    pairing, product, adjoint, frame, or choice of cube root. -/
def hs_decode (R : X → X → Prop) (e : X) (K L : X → X → X → Prop) (x y a : X) :=
  Aligned R e a ∧ hs_match K L x y a e ∧
    ∃ z b, IntrinsicSum R x x z ∧ IntrinsicSum R a a b ∧ hs_match K L z y b e

theorem hs_value_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v a) : hs_match K L x y u v := by
  apply hs_match_of_cells w first second
  · intro r h
    obtain ⟨_,v',s⟩ := (first x y r).mp h
    exact (first u v r).mpr ⟨a,uv,hs_shift_move w s (ap_unique w v' xy) am_refl⟩
  intro r h
  obtain ⟨_,b,c,v',neg,s,inv⟩ := (second x y r).mp h
  exact (second u v r).mpr ⟨a,b,c,uv,
    (ag_rows w (ap_unique w v' xy) am_refl am_refl).mp neg,s,inv⟩

theorem hs_decode_pair (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ei : SameRow Q e i) : ap_value Q e o x y a ↔ hs_decode Q i K L x y a := by
  have axis := ir_aligned (dc_rows w.1) ei (am_refl (Q := Q) (x := a))
  constructor
  · intro xy
    have g := an_group w
    obtain ⟨z,xz⟩ := g.reversible.toProbeSum.total x x
    obtain ⟨b,ab⟩ := g.reversible.toProbeSum.total a a
    have ae := hs_scalar_named w ei xy.1
    have be := hs_scalar_named w ei (an_sum_axis w xy.1 xy.1 ab)
    exact ⟨axis.mp xy.1,hs_value_cells w first second xy ae,z,b,xz,ab,
      hs_value_cells w first second (ap_add w xy xy xz ab) be⟩
  rintro ⟨ra,h,z,b,xz,ab,k'⟩
  obtain ⟨_,xy,_⟩ := ap_total w x y
  have ae := hs_match_twice w xy xz ab (hs_match_tables first second h)
    (hs_match_tables first second k')
  exact ap_compat w xy am_refl am_refl (ap_unique w ae (hs_scalar_named w ei (axis.mpr ra)))

theorem hs_decode_move (d : Equivalent Q R) :
    hs_decode Q e K L x y a ↔ hs_decode R e K L x y a := by
  have axis := aligned_change d e a
  constructor
  · rintro ⟨ra,h,z,b,xz,ab,t⟩
    exact ⟨axis.mp ra,h,z,b,(d.sum _ _ _).mp xz,(d.sum _ _ _).mp ab,t⟩
  rintro ⟨ra,h,z,b,xz,ab,t⟩
  exact ⟨axis.mpr ra,h,z,b,(d.sum _ _ _).mpr xz,(d.sum _ _ _).mpr ab,t⟩

theorem hs_decode_flip (w : rw_marked Q e o f M D P) :
    hs_decode (po_flip Q o) i K L x y a ↔ hs_decode Q i K L x y a := by
  have axis : Aligned (po_flip Q o) i a ↔ Aligned Q i a := mi_align w.1 (an_map w).1
  have add := (an_flip w).2.2.1
  constructor
  · rintro ⟨ra,h,z,b,xz,ab,t⟩
    exact ⟨axis.mp ra,h,z,b,(add _ _ _).mp xz,(add _ _ _).mp ab,t⟩
  rintro ⟨ra,h,z,b,xz,ab,t⟩
  exact ⟨axis.mpr ra,h,z,b,(add _ _ _).mpr xz,(add _ _ _).mpr ab,t⟩

/-- Both faces give the very same graph on names, including at the
    zero-extended pole. Neither face needs a polarity tag. -/
theorem hs_decode_faces (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ui : hs_unit K i) :
    (ap_value Q e o x y a ↔ hs_decode (Links K) i K L x y a) ∧
    (ap_value Q e o x y a ↔ hs_decode (Links L) i K L x y a) := by
  have h := hs_decode_pair (x := x) (y := y) (a := a) w first second ((hs_unit_iff w first).mp ui)
  have g := h.trans (hs_decode_flip w).symm
  rcases au_pair w first second with ⟨d,t⟩|⟨d,t⟩
  · exact ⟨h.trans (hs_decode_move d),g.trans (hs_decode_move t)⟩
  exact ⟨g.trans (hs_decode_move t),h.trans (hs_decode_move d)⟩

/-- Equality of all pairing propositions, with no identification of
    either unit name, origin, second axis or contact relation required. -/
theorem hs_decode_unique {M' D' P' : X → X → Prop} {e' o' f' : X}
    (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (w' : rw_marked R e' o' f' M' D' P')
    (first' : ∀ x y z, K x y z ↔ ac_compact R e' o' x y z)
    (second' : ∀ x y z, L x y z ↔ ac_partner R e' o' x y z) :
    ap_value Q e o x y a ↔ ap_value R e' o' x y a := by
  have ue := (hs_unit_iff w first).mpr am_refl
  exact (hs_decode_faces w first second ue).1.trans (hs_decode_faces w' first' second' ue).1.symm

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k m p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R : X → X → Prop}

/-- Read the conjugate of an axis value from the reversed entry. -/
theorem hs_pair_star (w : rw_marked Q e o f M D P) (ei : SameRow Q e i) :
    am_star Q e o a b ↔ ap_value Q e o a i a ∧ ap_value Q e o i a b := by
  constructor
  · intro ab
    have ae := hs_scalar_named w ei (am_star_axis w ab)
    exact ⟨ae,ap_swap w ae ab⟩
  exact fun h => ah_symmetric w h.1 h.2

theorem hs_pair_product (w : rw_marked Q e o f M D P)
    (bd : am_star Q e o b d) (ab : am_mul Q e o a b c) : ap_value Q e o a d c :=
  ah_right w (ap_scalar w (ad_axis w ab)) (am_star_rev w bd)
    (am_one_right w (am_star_axis w (am_star_rev w bd))) ab

/-- Reconstruct the action on a point by testing against every direction.
    The agreement test in the converse only needs the two candidate images. -/
theorem hs_pair_action (w : rw_marked Q e o f M D P)
    (ei : SameRow Q e i) {H : X → X → X → Prop} (read : ∀ x y a, ap_value Q e o x y a ↔ H x y a) :
    am_mul Q e o a x y ↔ H a i a ∧
      ∀ t, ∃ b d c, H x t b ∧ H i b d ∧ H a d c ∧ H y t c := by
  constructor
  · intro xy
    have ra := ad_axis w xy
    refine ⟨(read _ _ _).mp (hs_scalar_named w ei ra),?_⟩
    intro t
    obtain ⟨b,xt,_⟩ := ap_total w x t
    obtain ⟨d,_,bd,_⟩ := am_star_total w xt.1
    obtain ⟨c,ab,_⟩ := am_total w ra b
    exact ⟨b,d,c,(read _ _ _).mp xt,(read _ _ _).mp ((hs_pair_star w ei).mp bd).2,
      (read _ _ _).mp (hs_pair_product w bd ab),(read _ _ _).mp (ap_linear w xt xy ab)⟩
  rintro ⟨ae,h⟩
  have ra := ((read _ _ _).mpr ae).1
  obtain ⟨u,xu,_⟩ := am_total w ra x
  have agree (t : X) : ∃ c, ap_value Q e o u t c ∧ ap_value Q e o y t c := by
    obtain ⟨b,d,c,xt,eb,ad,yt⟩ := h t
    have p := (read _ _ _).mpr xt
    have bd := ah_symmetric w (hs_scalar_named w ei p.1) ((read _ _ _).mpr eb)
    obtain ⟨_,ab,_⟩ := am_total w ra b
    have eq := ap_unique w (hs_pair_product w bd ab) ((read _ _ _).mpr ad)
    exact ⟨c,ap_linear w p xu (am_move w ab am_refl am_refl eq),(read _ _ _).mpr yt⟩
  obtain ⟨_,uu,yu⟩ := agree u
  obtain ⟨_,uy,yy⟩ := agree y
  exact am_move w xu am_refl am_refl (hs_probe_identify w uu yu uy yy)

/-- Addition can be read on either incidence relation. -/
theorem hs_sums_faces (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (IntrinsicSum Q x y z ↔ IntrinsicSum (Links K) x y z) ∧
    (IntrinsicSum Q x y z ↔ IntrinsicSum (Links L) x y z) := by
  have back := ((an_flip w).2.2.1 x y z).symm
  rcases au_pair w first second with ⟨d,t⟩|⟨d,t⟩
  · exact ⟨d.sum x y z,back.trans (t.sum x y z)⟩
  exact ⟨back.trans (t.sum x y z),d.sum x y z⟩

theorem hs_decoded_star (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ui : hs_unit K i) :
    am_star Q e o a b ↔ hs_decode (Links K) i K L a i a ∧ hs_decode (Links K) i K L i a b := by
  have left := (hs_decode_faces (x := a) (y := i) (a := a) w first second ui).1
  have right := (hs_decode_faces (x := i) (y := a) (a := b) w first second ui).1
  exact (hs_pair_star w ((hs_unit_iff w first).mp ui)).trans
    ⟨fun h => ⟨left.mp h.1,right.mp h.2⟩,fun h => ⟨left.mpr h.1,right.mpr h.2⟩⟩

theorem hs_decoded_action (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ui : hs_unit K i) :
    am_mul Q e o a x y ↔ hs_decode (Links K) i K L a i a ∧
      ∀ t, ∃ b d c, hs_decode (Links K) i K L x t b ∧ hs_decode (Links K) i K L i b d ∧
        hs_decode (Links K) i K L a d c ∧ hs_decode (Links K) i K L y t c :=
  hs_pair_action w ((hs_unit_iff w first).mp ui) (H := hs_decode (Links K) i K L) (fun _ _ _ => (hs_decode_faces w first second ui).1)

/-- The same two tables give the same arithmetic graphs even
    across different presentations of the input geometry. -/
theorem hs_arithmetic_unique {M' D' P' : X → X → Prop} {e' o' f' : X}
    (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (w' : rw_marked R e' o' f' M' D' P')
    (first' : ∀ x y z, K x y z ↔ ac_compact R e' o' x y z)
    (second' : ∀ x y z, L x y z ↔ ac_partner R e' o' x y z) :
    SameRow Q e e' ∧ SameRow Q o o' ∧
    (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
    (∀ a b, am_star Q e o a b ↔ am_star R e' o' a b) ∧
    (∀ a x y, am_mul Q e o a x y ↔ am_mul R e' o' a x y) ∧
    (∀ x y a, ap_value Q e o x y a ↔ ap_value R e' o' x y a) := by
  have unit := (hs_unit_iff w' first').mpr am_refl
  have sums (x y z : X) : IntrinsicSum Q x y z ↔ IntrinsicSum R x y z :=
    (hs_sums_faces w first second).1.trans (hs_sums_faces w' first' second').1.symm
  have g := an_group w
  have idem := (sums o' o' o').mpr (((an_group w').reversible.toProbeSum.zero (ra_origin w') o').2)
  have oo := g.cancel (g.reversible.toProbeSum.zero g.origin o').2 idem am_refl
  exact ⟨(hs_unit_iff w first).mp unit,oo,sums,
   fun _ _ => (hs_decoded_star w first second unit).trans (hs_decoded_star w' first' second' unit).symm,
   fun _ _ _ => (hs_decoded_action w first second unit).trans (hs_decoded_action w' first' second' unit).symm,
   fun _ _ _ => hs_decode_unique w first second w' first' second'⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k m p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R : X → X → Prop}

theorem hs_zero_translate (w : rw_marked Q e o f M D P) :
    SameRow Q x y ↔ IntrinsicSum Q x o y := by
  have g := an_group w
  have z := (g.reversible.toProbeSum.zero g.origin x).2
  exact ⟨fun h => (ag_rows w am_refl am_refl h).mp z,g.single z⟩

/-- Identical tables suffice even if both presentations use different
    names for zero and one. Ratios agree as relations, so the domain test
    and the excluded cases are also independent of the presentation. -/
theorem hs_comparison_unique {M' D' P' : X → X → Prop} {e' o' f' : X}
    (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (w' : rw_marked R e' o' f' M' D' P')
    (first' : ∀ x y z, K x y z ↔ ac_compact R e' o' x y z)
    (second' : ∀ x y z, L x y z ↔ ac_partner R e' o' x y z) :
    SameRow Q e e' ∧ SameRow Q o o' ∧
    (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
    (∀ a b, am_star Q e o a b ↔ am_star R e' o' a b) ∧
    (∀ a x y, am_mul Q e o a x y ↔ am_mul R e' o' a x y) ∧
    (∀ x y a, ap_value Q e o x y a ↔ ap_value R e' o' x y a) ∧
    (∀ x y, SameRow Q x y ↔ SameRow R x y) ∧
    (∀ a b, ac_recip Q e o a b ↔ ac_recip R e' o' a b) ∧
    (∀ sign a x b y r, hs_pair Q e o sign a x b y r ↔ hs_pair R e' o' sign a x b y r) ∧
    (∀ sign a x b y q t, hs_read Q e o sign a x b y q t ↔ hs_read R e' o' sign a x b y q t) := by
  obtain ⟨ee,oo,add,star,mul,pair⟩ := hs_arithmetic_unique w first second w' first' second'
  have rows (x y : X) : SameRow Q x y ↔ SameRow R x y :=
    (hs_zero_translate w).trans ((ag_rows w am_refl oo am_refl).trans
      ((add x o' y).trans (hs_zero_translate w').symm))
  have null (x : X) : SameRow Q x o ↔ SameRow R x o' :=
    Iff.trans ⟨fun h => am_trans h oo,fun h => am_trans h (am_rev oo)⟩ (rows x o')
  have unit (a b : X) : am_mul Q e o a b e ↔ am_mul R e' o' a b e' :=
    Iff.trans ⟨fun h => am_move w h am_refl am_refl ee,
      fun h => am_move w h am_refl am_refl (am_rev ee)⟩ (mul a b e')
  have inv (a b : X) : ac_recip Q e o a b ↔ ac_recip R e' o' a b := by
    constructor
    · rintro (⟨h,k⟩|m)
      · exact .inl ⟨(null a).mp h,(null b).mp k⟩
      exact .inr ((unit a b).mp m)
    rintro (⟨h,k⟩|m)
    · exact .inl ⟨(null a).mpr h,(null b).mpr k⟩
    exact .inr ((unit a b).mpr m)
  have div (a b t : X) : hs_div Q e o a b t ↔ hs_div R e' o' a b t := by
    constructor
    · rintro ⟨i,h,g⟩
      exact ⟨i,(inv b i).mp h,(mul a i t).mp g⟩
    rintro ⟨i,h,g⟩
    exact ⟨i,(inv b i).mpr h,(mul a i t).mpr g⟩
  have signed (s : Bool) (x y : X) : hs_sign Q o s x y ↔ hs_sign R o' s x y := by
    cases s with
    | true => exact rows x y
    | false => exact (ag_rows w am_refl am_refl oo).trans (add x y o')
  have form (s : Bool) (a x b y r : X) :
      hs_pair Q e o s a x b y r ↔ hs_pair R e' o' s a x b y r := by
    constructor
    · rintro ⟨i,u,v,t,bi,ai,xy,vt,ut⟩
      exact ⟨i,u,v,t,(star b i).mp bi,(mul a i u).mp ai,(pair x y v).mp xy,
        (signed s v t).mp vt,(add u t r).mp ut⟩
    rintro ⟨i,u,v,t,bi,ai,xy,vt,ut⟩
    exact ⟨i,u,v,t,(star b i).mpr bi,(mul a i u).mpr ai,(pair x y v).mpr xy,
      (signed s v t).mpr vt,(add u t r).mpr ut⟩
  refine ⟨ee,oo,add,star,mul,pair,rows,inv,form,?_⟩
  intro s a x b y q t
  have balance := (ag_rows w (x := q) (y := t) am_refl am_refl ee).trans (add q t e')
  constructor
  · rintro ⟨i,j,c,d,r,p,xx,yy,xy,yx,ij,cd,nr,h,k⟩
    exact ⟨i,j,c,d,r,p,(form s a x a x i).mp xx,(form s b y b y j).mp yy,
      (form s a x b y c).mp xy,(form s b y a x d).mp yx,(mul i j r).mp ij,(mul c d p).mp cd,
      fun z => nr ((null r).mpr z),(div p r t).mp h,balance.mp k⟩
  rintro ⟨i,j,c,d,r,p,xx,yy,xy,yx,ij,cd,nr,h,k⟩
  exact ⟨i,j,c,d,r,p,(form s a x a x i).mpr xx,(form s b y b y j).mpr yy,
    (form s a x b y c).mpr xy,(form s b y a x d).mpr yx,(mul i j r).mpr ij,(mul c d p).mpr cd,
    fun z => nr ((null r).mp z),(div p r t).mpr h,balance.mpr k⟩

end

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
