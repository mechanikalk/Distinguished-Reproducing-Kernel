import Foundations

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

/-- Rescale the output only. The inputs, multiplication rule and
    unit names are the same on both sides of the comparison. -/
def hs_rescale (Q : X → X → Prop) (e o c : X) (K : X → X → X → Prop)
    (x y z : X) : Prop :=
  ∃ t, K x y t ∧ am_mul Q e o c t z

/-- Any occurrence of multiplication by c supplies c times e.
    For a motion, use the very same image of e twice. -/
theorem hs_exact_factor (hit : am_mul Q e o c x y) : am_mul Q e o c e c := by
  rcases hit with ⟨zero,_⟩|⟨H,J,p,ec,_⟩
  · exact .inl ⟨zero,zero⟩
  exact .inr ⟨H,J,p,ec,ec⟩

end

section
variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

/-- The identity correspondence is available even on a
    non-geometric table. Hence one direction of return is free. -/
theorem hs_exact_retain (hit : K x y z) : hs_rescale Q e o e K x y z := by
  have motion : LineMotion Q Eq :=
    ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  have pair : pmv_pair Q Eq Eq := ⟨motion,motion,by rintro _ _ _ _ rfl rfl h; exact h⟩
  exact ⟨z,hit,.inr ⟨Eq,Eq,pair,rfl,rfl⟩⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

theorem hs_shift_move (w : rw_marked Q e o f M D P)
    (h : ac_shift Q e o a r) (ab : SameRow Q a b) (rs : SameRow Q r s) :
    ac_shift Q e o b s := by
  obtain ⟨i,j,ei,ii,ij⟩ := h
  exact ⟨i,j,(ag_rows w am_refl ab am_refl).mp ei,ii,am_move w ij am_refl am_refl rs⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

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
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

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
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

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
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- The mark is existential. The two tests on its axis are recovered
    simultaneously. A bare row solution can have duplicate axial names. -/
theorem hs_exact_criterion :
    Concise.ContactInput.datum Q ↔ ∃ e K L, rax_solution Q e K L ∧ DistinctAxis Q e := by
  constructor
  · intro h
    obtain ⟨e,⟨o,f,M,D,P,w⟩,dist⟩ := rw_comparison.mp (op_prior.mpr h)
    obtain ⟨K,L,obs⟩ := rax_exists w
    exact ⟨e,K,L,rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,obs⟩,dist⟩
  rintro ⟨e,K,L,s,dist⟩
  exact op_prior.mp (rw_comparison.mpr ⟨e,(rax_recover.mp s).1,dist⟩)

/-- Recover the original input on both decoded relations, retaining
    the same mark and the same two tables in their original order. -/
theorem hs_exact_decode (s : rax_solution Q e K L) (dist : DistinctAxis Q e) :
    ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
      rax_solution R e K L ∧ DistinctAxis R e ∧ Concise.ContactInput.datum R := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have p := (an_map w).1
  have fd : DistinctAxis (po_flip Q o) e :=
    fun {_ _} r m => dist ((mi_ray w.1 p).mp r) ((mi_rows w.1 p).mp m)
  have both : DistinctAxis (Links K) e ∧ DistinctAxis (Links L) e := by
    rcases au_pair w k l with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨(po_pin_eq a).mp dist,(po_pin_eq b).mp fd⟩
    exact ⟨(po_pin_eq b).mp fd,(po_pin_eq a).mp dist⟩
  intro R side
  have sol := (hs_input_faces (R := R) s).mpr side
  have pin : DistinctAxis R e :=
    side.elim (fun h => (po_pin_eq h).mpr both.1) (fun h => (po_pin_eq h).mpr both.2)
  exact ⟨sol,pin,hs_exact_criterion.mpr ⟨e,K,L,sol,pin⟩⟩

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

/-- Reading a constant row of either output recovers the very
    same unit, even when the row containing it is unspecified. -/
theorem hs_exact_units (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    (∀ i, (∃ j, ConstantRow K j i) ↔ i = e) ∧
    (∀ i, (∃ j, ConstantRow L j i) ↔ i = e) := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  constructor
  · intro i
    constructor
    · rintro ⟨j,h⟩
      exact pin (.inl rfl) (ac_compact_unique w ((k j o i).mp (h o))
        (ac_unit w (ap_null w (ra_origin w) j)).1)
    rintro rfl
    exact ⟨o,fun x => (k o x _).mpr (ac_unit w (ap_zero w x)).1⟩
  intro i
  constructor
  · rintro ⟨j,h⟩
    exact pin (.inl rfl) (ac_partner_unique w ((l j o i).mp (h o))
      (ac_unit w (ap_null w (ra_origin w) j)).2)
  rintro rfl
  exact ⟨o,fun x => (l o x _).mpr (ac_unit w (ap_zero w x)).2⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- If the proposed table has any entry at the blank pair, it also
    has the unit there. A successful comparison supplies that entry.
    The other table has only the unit there. -/
theorem hs_exact_cancel_scale (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (axis : ∀ x y z, K x y z → Aligned Q e z)
    (unit : ∀ t, K o o t → K o o e) (read : L o o e) (only : ∀ t, L o o t → t = e) :
    (∀ x y z, hs_rescale Q e o c K x y z ↔ L x y z) ↔
      c = e ∧ ∀ x y z, K x y z ↔ L x y z := by
  have stable (x y z : X) : hs_rescale Q e o e K x y z ↔ K x y z := by
    refine ⟨?_,hs_exact_retain⟩
    rintro ⟨t,kt,m⟩
    have zt : z = t := pin (rw_exact pin (axis x y t kt))
      (am_congr w m am_one_left am_refl am_refl)
    subst z
    exact kt
  constructor
  · intro same
    obtain ⟨t,kt,m⟩ := (same o o e).mpr read
    have ce := only c ((same o o c).mp ⟨e,unit t kt,hs_exact_factor m⟩)
    subst c
    exact ⟨rfl,fun x y z => (stable x y z).symm.trans (same x y z)⟩
  rintro ⟨ce,same⟩
  subst c
  exact fun x y z => (stable x y z).trans (same x y z)

/-- Neither candidate exponent needs to be supplied as a count.
    The power witnesses at the blank pair give that information. -/
theorem hs_exact_normalize (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (u v i j : X) :
    Concise.ContactInput.observe Q e
      (hs_rescale Q e o u (rgc_eval Q e o i)) (hs_rescale Q e o v (rgc_partner Q e o j)) ↔
    u = e ∧ v = e ∧ Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) := by
  have blank := ap_zero w o
  have one := ac_unit w blank
  have axisK : ∀ x y z, rgc_eval Q e o i x y z → Aligned Q e z := by
    rintro x y z ⟨_,_,_,_,p⟩
    exact rpow_axis w p
  have axisL : ∀ x y z, rgc_partner Q e o j x y z → Aligned Q e z := by
    rintro x y z ⟨_,_,_,_,_,_,_,_,g⟩
    rcases g with ⟨_,h⟩|m
    · exact am_along (am_null w) (am_rev h)
    exact ad_axis w (am_reverse w m)
  have unitK : ∀ t, rgc_eval Q e o i o o t → rgc_eval Q e o i o o e := by
    rintro t ⟨_,_,_,_,p⟩
    exact (rgc_unit w (rpow_count p) blank).1
  have unitL : ∀ t, rgc_partner Q e o j o o t → rgc_partner Q e o j o o e := by
    rintro t ⟨_,_,_,_,_,_,_,p,_⟩
    exact (rgc_unit w (rpow_count p) blank).2
  have left := hs_exact_cancel_scale (c := u) w pin axisK unitK one.1
    (fun _ h => pin (.inl rfl) (ac_compact_unique w h one.1))
  have right := hs_exact_cancel_scale (c := v) w pin axisL unitL one.2
    (fun _ h => pin (.inl rfl) (ac_partner_unique w h one.2))
  refine ((rax_literal w).trans (rax_formula w)).trans ?_
  constructor
  · rintro ⟨k,l⟩
    obtain ⟨ue,a⟩ := left.mp k
    obtain ⟨ve,b⟩ := right.mp l
    exact ⟨ue,ve,((rax_literal w).trans (rax_formula w)).mpr ⟨a,b⟩⟩
  rintro ⟨ue,ve,h⟩
  obtain ⟨a,b⟩ := ((rax_literal w).trans (rax_formula w)).mp h
  exact ⟨left.mpr ⟨ue,a⟩,right.mpr ⟨ve,b⟩⟩

/-- Two independent scales and two independent exponent names.
    The same contact test determines all four. -/
theorem hs_exact_four_parameters (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ee : IntrinsicSum Q e e b) (be : IntrinsicSum Q b e c) (u v i j : X) :
    Concise.ContactInput.observe Q e
      (hs_rescale Q e o u (rgc_eval Q e o i)) (hs_rescale Q e o v (rgc_partner Q e o j)) ↔
    u = e ∧ v = e ∧ i = c ∧ j = c := by
  have rc := rw_exact pin (an_sum_axis w (an_sum_axis w am_unit am_unit ee) am_unit be)
  have eq (x : X) : rd_terminal Q e o x ↔ x = c := by
    refine (rd_terminal_iff w ee be).trans ⟨fun h => pin rc h,?_⟩
    rintro rfl
    exact am_refl
  refine (hs_exact_normalize w pin u v i j).trans ?_
  constructor
  · rintro ⟨a,d,h⟩
    obtain ⟨p,q⟩ := ((rax_literal w).trans (rax_degree w)).mp h
    exact ⟨a,d,(eq i).mp p,(eq j).mp q⟩
  rintro ⟨a,d,p,q⟩
  exact ⟨a,d,((rax_literal w).trans (rax_degree w)).mpr ⟨(eq i).mpr p,(eq j).mpr q⟩⟩

/-- The axis condition turns the relational inverse into a
    unique point. Zero has neither a left nor a right inverse. -/
theorem hs_exact_axis_inverse (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (a : X) :
    (Aligned Q e a ∧ ¬ a = o) ↔
      ∃ b, Aligned Q e b ∧ (¬ b = o) ∧
        (∀ t, am_mul Q e o a t e ↔ t = b) ∧ (∀ t, am_mul Q e o t a e ↔ t = b) := by
  have ro := rw_exact pin (am_null w)
  constructor
  · rintro ⟨ax,na⟩
    obtain ⟨b,ab,nb,_,p,q,left,right⟩ := am_inverse w ax (fun h => na (pin ro h))
    have rb := rw_exact pin ab
    refine ⟨b,ab,?_,fun t => ⟨fun h => pin rb (left t h),?_⟩,
      fun t => ⟨fun h => pin rb (right t h),?_⟩⟩
    · rintro rfl
      exact nb am_refl
    · rintro rfl
      exact p
    rintro rfl
    exact q
  rintro ⟨b,_,_,left,_⟩
  have m := (left b).mpr rfl
  refine ⟨ad_axis w m,?_⟩
  rintro rfl
  exact am_one_live w ((am_zero w m).mpr (.inl am_refl))

/-- The sum and product graphs, including off-axis inputs, return
    on either decoded face. Keep the original mark and blank. -/
theorem hs_exact_frame_return (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (side : Equivalent R (Links K) ∨ Equivalent R (Links L)) :
    (∃ N, rw_marked R e o f N D P) ∧
    (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
    (∀ x y z, am_mul Q e o x y z ↔ am_mul R e o x y z) := by
  have alt : Equivalent Q R ∨ Equivalent (po_flip Q o) R := by
    rcases au_pair w k l with ⟨p,q⟩|⟨p,q⟩
    · rcases side with a|b
      · exact .inl (fun x y => (p x y).trans (a x y).symm)
      exact .inr (fun x y => (q x y).trans (b x y).symm)
    rcases side with a|b
    · exact .inr (fun x y => (q x y).trans (a x y).symm)
    exact .inl (fun x y => (p x y).trans (b x y).symm)
  rcases alt with d|d
  · exact ⟨⟨M,au_marked d w⟩,d.sum,fun _ _ _ => ⟨au_mul d,au_mul d.reverse⟩⟩
  have m := hs_flip_marked w
  refine ⟨⟨_,au_marked d m⟩,fun x y z =>
    ((an_flip w).2.2.1 x y z).symm.trans (d.sum x y z),?_⟩
  intro x y z
  exact ⟨fun h => au_mul d (hs_flip_product w h),
    fun h => au_mul (an_flip w).2.1 (hs_flip_product m (au_mul d.reverse h))⟩

/-- Begin with just the named datum. One set of witnesses works
    when the geometry is read again from either selected table. -/
theorem hs_exact_joint_selection (h : Concise.ContactInput.datum Q) :
    ∃ e o b c K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧
      Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
      (∀ x y z, L x y z ↔ ac_partner Q e o x y z) ∧
      ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        Concise.ContactInput.datum R ∧ Origin R o ∧
        (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
        (∀ x y z, am_mul Q e o x y z ↔ am_mul R e o x y z) ∧
        (∀ a, (Aligned R e a ∧ ¬ a = o) ↔
          ∃ d, Aligned R e d ∧ (¬ d = o) ∧
            (∀ t, am_mul R e o a t e ↔ t = d) ∧ (∀ t, am_mul R e o t a e ↔ t = d)) ∧
        (∀ u v i j, Concise.ContactInput.observe R e
          (hs_rescale R e o u (rgc_eval R e o i)) (hs_rescale R e o v (rgc_partner R e o j)) ↔
          u = e ∧ v = e ∧ i = c ∧ j = c) ∧
        (∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
        ∀ Z, Z ↔ ∀ T, pure_chain K L Z T → T := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨b,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.toProbeSum.total b e
  refine ⟨e,o,b,c,K,L,s,pin,ra_origin w,ee,be,k,l,?_⟩
  intro R side
  obtain ⟨sr,pr,hr⟩ := hs_exact_decode s pin R side
  obtain ⟨⟨_,r⟩,add,mul⟩ := hs_exact_frame_return w k l side
  exact ⟨hr,ra_origin r,add,mul,hs_exact_axis_inverse r pr,
    hs_exact_four_parameters r pr ((add e e b).mp ee) ((add b e c).mp be),
    hs_exact_repeat s R side,fun Z => ⟨fun z => rax_register Z z X R e K L sr,
      fun back => back Z (pure_chain_start K L Z)⟩⟩

end

section
variable {X : Type} {Q : X → X → Prop} {e f o : X} {K L : X → X → X → Prop}

/-- The same action S(z,b,a) says that (1+z)^3 times b is a.
    Read it forward at input one, or backward at output one and
    opposite pairing. Only the table extends a failed inverse by zero.
    This works on the original rows, before choosing scalar names. -/
theorem hs_exact_scale_relation (s : rax_solution Q e K L) :
    ∃ o, Origin Q o ∧
      let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ z b a, S z b a ↔ ∃ c, S z e c ∧ am_mul Q e o c b a) ∧
      (∀ x y a, K x y a ↔ ∃ z, ap_value Q e o x y z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, ap_value Q e o x y z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o))) ∧
      ∀ z, Aligned Q e z → ((¬ ∃ b, S z b e) ↔ IntrinsicSum Q e z o) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨o,ra_origin w,?_⟩
  intro S
  have axis {z c} (p : ac_shift Q e o z c) : Aligned Q e c := by
    obtain ⟨_,_,_,sq,cube⟩ := p
    exact am_closed w cube (am_closed w sq (ad_axis w sq))
  have unit (z a) : S z e a ↔ ac_shift Q e o z a := by
    constructor
    · rintro ⟨c,p,m⟩
      exact hs_shift_move w p am_refl
        (am_congr w (am_one_right w (axis p)) m am_refl am_refl)
    exact fun p => ⟨a,p,am_one_right w (axis p)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro z b a
    exact ⟨fun ⟨c,p,m⟩ => ⟨c,(unit z c).mpr p,m⟩,
      fun ⟨c,p,m⟩ => ⟨c,(unit z c).mp p,m⟩⟩
  · intro x y a
    apply (k x y a).trans
    exact ⟨fun ⟨z,h,p⟩ => ⟨z,h,(unit z a).mpr p⟩,
      fun ⟨z,h,p⟩ => ⟨z,h,(unit z a).mp p⟩⟩
  · intro x y b
    apply (l x y b).trans
    constructor
    · rintro ⟨z,t,c,h,neg,p,⟨co,bo⟩|m⟩
      · exact ⟨z,t,h,neg,.inr ⟨(unit t o).mpr (hs_shift_move w p am_refl co),bo⟩⟩
      exact ⟨z,t,h,neg,.inl ⟨c,p,m⟩⟩
    rintro ⟨z,t,h,neg,⟨c,p,m⟩|⟨p,bo⟩⟩
    · exact ⟨z,t,c,h,neg,p,.inr m⟩
    exact ⟨z,t,o,h,neg,(unit t o).mp p,.inl ⟨am_refl,bo⟩⟩
  intro z rz
  constructor
  · intro no
    obtain ⟨c,p,rc⟩ := ac_shift_total w rz
    obtain ⟨b,⟨co,_⟩|m⟩ := ac_recip_total w rc
    · exact (ac_shift_zero w p).mp co
    exact (no ⟨b,c,p,m⟩).elim
  rintro neg ⟨b,c,p,m⟩
  exact am_one_live w ((am_zero w m).mpr (.inl ((ac_shift_zero w p).mpr neg)))

/-- Start one step down, with a selected pair and its scalar names.
    Choose any observing pair, then read contacts and the NEXT unit
    from either output. A step does not test the datum, equality with
    the previous unit, or equality with either of the starting tables. -/
theorem hs_exact_restart (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    let step (R : X → X → Prop) (i : X) (S : X → X → Prop) (j : X) :=
      ∃ U V, Concise.ContactInput.observe R i U V ∧
        ((Equivalent S (Links U) ∧ ∃ a, ConstantRow U a j) ∨
         (Equivalent S (Links V) ∧ ∃ a, ConstantRow V a j))
    let reach (R : X → X → Prop) (i : X) (S : X → X → Prop) (j : X) :=
      ∀ C : (X → X → Prop) → X → Prop,
        C R i → (∀ A a B b, C A a → step A a B b → C B b) → C S j
    Concise.ContactInput.datum Q ∧
    (∀ R i, reach Q e R i ↔ i = e ∧ (Equivalent R (Links K) ∨ Equivalent R (Links L))) ∧
    ∀ R i, reach Q e R i →
      Concise.ContactInput.datum R ∧ rax_solution R i K L ∧ DistinctAxis R i ∧
      step R i Q e ∧
      (∀ S j, (reach R i S j ↔ reach Q e S j) ∧ (reach Q e S j ↔ step R i S j)) ∧
      ∀ U V, Concise.ContactInput.observe R i U V ↔
        (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z) := by
  intro step reach
  let side (R : X → X → Prop) (i : X) :=
    i = e ∧ (Equivalent R (Links K) ∨ Equivalent R (Links L))
  have start : side Q e := ⟨rfl,(hs_input_faces s).mp s⟩
  obtain ⟨uk,ul⟩ := hs_exact_units s pin
  have advance (R i S j) (r : side R i) : step R i S j ↔ side S j := by
    obtain ⟨ie,face⟩ := r
    subst i
    constructor
    · rintro ⟨U,V,obs,nextFace⟩
      obtain ⟨left,right⟩ := (hs_exact_repeat s R face U V).mp obs
      rcases nextFace with ⟨a,t,row⟩|⟨b,t,row⟩
      · exact ⟨(uk j).mp ⟨t,fun y => (left t y j).mp (row y)⟩,
          .inl (fun x y => (a x y).trans (au_links left x y))⟩
      exact ⟨(ul j).mp ⟨t,fun y => (right t y j).mp (row y)⟩,
        .inr (fun x y => (b x y).trans (au_links right x y))⟩
    rintro ⟨je,sideS⟩
    refine ⟨K,L,(hs_exact_repeat s R face K L).mpr
      ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩,?_⟩
    exact sideS.elim (fun a => .inl ⟨a,(uk j).mpr je⟩) (fun b => .inr ⟨b,(ul j).mpr je⟩)
  have orbit (R i S j) (r : side R i) : reach R i S j ↔ side S j :=
    ⟨fun path => path side r (fun A a B b c ab => (advance A a B b c).mp ab),
      fun d C base extend => extend R i S j base ((advance R i S j r).mpr d)⟩
  refine ⟨hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩,fun R i => orbit Q e R i start,?_⟩
  intro R i path
  obtain ⟨ie,face⟩ := (orbit Q e R i start).mp path
  subst i
  have r : side R e := ⟨rfl,face⟩
  obtain ⟨sol,axis,datum⟩ := hs_exact_decode s pin R face
  exact ⟨datum,sol,axis,(advance R e Q e r).mpr start,fun S j =>
    ⟨(orbit R e S j r).trans (orbit Q e S j start).symm,
      (orbit Q e S j start).trans (advance R e S j r).symm⟩,
    hs_exact_repeat s R face⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
