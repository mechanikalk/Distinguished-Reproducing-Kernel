import DatumSupport

set_option autoImplicit false
set_option genInjectivity false

-- Selection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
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
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

-- Arithmetic
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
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
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

-- RHLattice
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- A square root of minus one. The geometry supplies a witness. -/
def Turn (Q : X → X → Prop) (e o i : X) : Prop :=
  ∃ n, IntrinsicSum Q e n o ∧ am_mul Q e o i i n


theorem turn_exists (w : rw_marked Q e o f M D P) : ∃ i, Turn Q e o i := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,_,_,_,ii,_⟩ := an_quarter w en
  exact ⟨i,n,en,ii⟩


theorem turn_axis (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    Aligned Q e i := by
  obtain ⟨_,_,ii⟩ := hi
  exact ad_axis w ii

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- Signs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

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
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

-- Geometry
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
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


theorem hs_div_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ t, hs_div Q e o a b t ∧ Aligned Q e t := by
  obtain ⟨i,h⟩ := ac_recip_total w rb
  have ri : Aligned Q e i := by
    rcases h with ⟨_,z⟩|inv
    · exact am_along (am_null w) (am_rev z)
    exact ad_axis w (am_reverse w inv)
  obtain ⟨t,mul,_⟩ := am_total w ra i
  exact ⟨t,⟨i,h,mul⟩,am_closed w mul ri⟩


theorem hs_div_exact (w : rw_marked Q e o f M D P)
    (rb : Aligned Q e b) (nb : ¬ SameRow Q b o) :
    hs_div Q e o a b t ↔ am_mul Q e o t b a := by
  constructor
  · rintro ⟨i,h,mul⟩
    have bi := h.resolve_left (fun z => nb z.1)
    exact am_compose w mul (am_reverse w bi) (am_one_right w (ad_axis w mul))
  intro m
  obtain ⟨i,_,_,_,bi,_⟩ := am_inverse w rb nb
  exact ⟨i,.inr bi,am_compose w m bi (am_one_right w (ad_axis w m))⟩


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
variable {a' b' x' y' : X}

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
variable {a' b' c' d' k' u' v' : X}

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


theorem hs_domain (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) (rb : Aligned Q e b) :
    (∃ q t, hs_read Q e o sign a x b y q t) ↔
    (¬ hs_pair Q e o sign a x a x o) ∧ (¬ hs_pair Q e o sign b y b y o) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,xx,yy,_,_,ij,_,nr,_⟩
    exact ⟨fun zero => nr ((am_zero w ij).mpr (.inl (hs_unique w xx zero))),
      fun zero => nr ((am_zero w ij).mpr (.inr (hs_unique w yy zero)))⟩
  rintro ⟨nx,ny⟩
  obtain ⟨i,xx⟩ := hs_total w sign ra ra x x
  obtain ⟨j,yy⟩ := hs_total w sign rb rb y y
  obtain ⟨c,xy⟩ := hs_total w sign ra rb x y
  obtain ⟨d,yx⟩ := hs_total w sign rb ra y x
  obtain ⟨r,ij,_⟩ := am_total w (hs_axis w xx) j
  obtain ⟨s,cd,_⟩ := am_total w (hs_axis w xy) d
  have nr := aq_live w ij (fun h => nx ((hs_zero w xx).mp h)) (fun h => ny ((hs_zero w yy).mp h))
  obtain ⟨t,div,_⟩ := hs_div_total w (am_closed w cd (hs_axis w yx)) (am_closed w ij (hs_axis w yy))
  obtain ⟨q,sum⟩ := (an_group w).reversible.onto t e
  exact ⟨q,t,i,j,c,d,r,s,xx,yy,xy,yx,ij,cd,nr,div,an_swap w sum⟩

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
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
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
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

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
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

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
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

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
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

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
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

-- Opposites
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

theorem hs_negate_pair (w : rw_marked Q e o f M D P)
    (xv : IntrinsicSum Q x v o) (ab : IntrinsicSum Q a b o)
    (xy : ap_value Q e o x y a) : ap_value Q e o v y b := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  exact ap_linear w xy ((an_left w en).mpr xv) ((an_left w en).mpr ab)

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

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
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

-- Reconstruction
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}
variable {H : X × X × X}

def hp_add (Q : X → X → Prop) (A B C : X × X × X) :=
  IntrinsicSum Q A.1 B.1 C.1 ∧ IntrinsicSum Q A.2.1 B.2.1 C.2.1 ∧
    IntrinsicSum Q A.2.2 B.2.2 C.2.2


theorem hp_add_total (w : rw_marked Q e o f M D P) (A B : X × X × X) :
    ∃ C, hp_add Q A B C := by
  have g := an_group w
  obtain ⟨i,s₀⟩ := g.reversible.toProbeSum.total A.1 B.1
  obtain ⟨j,s₁⟩ := g.reversible.toProbeSum.total A.2.1 B.2.1
  obtain ⟨k,s₂⟩ := g.reversible.toProbeSum.total A.2.2 B.2.2
  exact ⟨(i,j,k),s₀,s₁,s₂⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

def hp_smul (Q : X → X → Prop) (e o l : X) (A U : X × X × X) :=
  am_mul Q e o l A.1 U.1 ∧ am_mul Q e o l A.2.1 U.2.1 ∧ am_mul Q e o l A.2.2 U.2.2


theorem hp_coords_scale (w : rw_marked Q e o f M D P)
    (tp : hp_coords Q e o f T p) (mt : hp_smul Q e o m T Z)
    (ms : am_mul Q e o m p s) : hp_coords Q e o f Z s := by
  obtain ⟨h,v,tf,sum⟩ := tp
  obtain ⟨j,mv,_⟩ := am_total w (ad_axis w ms) v
  exact ⟨⟨am_closed w mt.1 h.1,am_closed w mt.2.1 h.2.1,am_closed w mt.2.2 h.2.2⟩,
    j,am_compose w mt.2.2 tf mv,ag_distrib w sum mt.2.1 mv ms⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- The negative sign gives the open ball precisely at positive affine
    diagonals. A nonzero diagonal alone also admits exterior points. -/
theorem hs_ball (w : rw_marked Q e o f M D P) (h : hs_pair Q e o false e x e x r) :
    rball Q e o x ↔ ro_positive Q e o r := by
  obtain ⟨a,b,xx,ab,eb⟩ := (hs_affine w).mp h
  have ar := an_swap w (ro_back w eb (an_swap w ab))
  constructor
  · rintro ⟨i,p,d,pos,sum⟩
    have ad := (ag_rows w (ap_unique w p xx) am_refl am_refl).mp sum
    exact ro_pos_transfer w pos ((an_group w).cancel ad ar am_refl)
  exact fun pos => ⟨a,xx,r,pos,ar⟩

end
section

/-- A candidate dual table from one ternary relation. There are no
    named points, arithmetic operations or geometry in the input.
    Correctness on admitted tables is a separate theorem. -/
def hs_dual {X : Type} (K : X → X → X → Prop) (x y z : X) : Prop :=
  let constantRow (a b : X) := ∀ t, K a t b
  let edge (a b : X) := ∃ v w, K a b v ∧ constantRow v w
  let row (a b : X) := ∀ t, edge a t ↔ edge b t
  let full (S : X → X → Prop) :=
    (∀ a, ∃ b, S a b) ∧ (∀ b, ∃ a, S a b)
  let action (S : X → X → Prop) :=
    full S ∧
    (∀ {a b c d}, row a c → row b d → S a b → S c d) ∧
    (∀ {a b c d}, S a c → S b d → ∀ t, K a b t ↔ K c d t)
  let quarter (R : X → X → Prop) :=
    action R ∧
    (∀ S, action S → ∀ {a b c d}, S a c → S b d → (R a b ↔ R c d)) ∧
    (∀ a b c d u, R a b → R b c → R c d → R d u → row u a) ∧
    (∃ a b c, R a b ∧ R b c ∧ ¬ row c a)
  let half (a b : X) := ∃ R, quarter R ∧ ∃ u, R a u ∧ R u b
  let along (a b : X) := half a a ∨ ∀ S, action S → S a a → S b b
  let motion (H : X → X → Prop) :=
    full H ∧ ∀ {a b}, H a b → ∀ i, along i a ↔ along i b
  let hit (a b : X) := ∃ v, half v v ∧ K a b v
  let coupled (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {a b c d}, H a c → J b d → hit a b → hit c d
  ∃ i v t, (∃ j, constantRow j i) ∧ half x v ∧ K v y t ∧
    ((half t t ∧ half z z) ∨ ∃ H J, coupled H J ∧ H i t ∧ H z i)

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- A self-adjoint input cannot square to minus three. Only the first
    of the two readings has to be self-adjoint. -/
theorem hs_match_real (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (sa : am_star Q e o a a)
    (h : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) : ap_value Q e o u v a := by
  have g := an_group w
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨n,three⟩ := g.reversible.toProbeSum.total t e
  obtain ⟨b,uv,_⟩ := ap_total w u v
  rcases hs_match_ambiguity w two three xy uv h with eq|⟨ab,mul⟩
  · exact ap_compat w uv am_refl am_refl (am_rev eq)
  obtain ⟨p,aa,_⟩ := am_total w xy.1 a
  have pn := ag_distrib w ab aa mul (am_zero_right w xy.1)
  have pos := ro_rise w (ro_add w (ro_unit w).1 (ro_unit w).1 two) (ro_unit w) three
  exact (pos.2 (ro_proper w ⟨a,sa,aa⟩ pos.1 pn).2).elim

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
section
variable {A B C F G T U V W Z : X × X × X}

/-- Coordinate conjugation on the recovered scalar rows. -/
def hp_conjugate (Q : X → X → Prop) (e o : X) (A U : X × X × X) :=
  am_star Q e o A.1 U.1 ∧ am_star Q e o A.2.1 U.2.1 ∧ am_star Q e o A.2.2 U.2.2


/-- Evaluate H(A,B) and H(conj B,conj A) using the same three products. -/
theorem hp_conjugate_pair (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y)
    (uu : hp_coords Q e o f U u) (vv : hp_coords Q e o f V v)
    (au : hp_conjugate Q e o A U) (bv : hp_conjugate Q e o B V)
    (h : hs_pair Q e o sign A.1 x B.1 y r) : hs_pair Q e o sign V.1 v U.1 u r := by
  obtain ⟨i,a₀,_⟩ := am_total w xa.1.1 V.1
  obtain ⟨j,a₁,_⟩ := am_total w xa.1.2.1 V.2.1
  obtain ⟨k,a₂,_⟩ := am_total w xa.1.2.2 V.2.2
  obtain ⟨t,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  obtain ⟨s,ts⟩ := hs_sign_total w sign t
  obtain ⟨p,is'⟩ := (an_group w).reversible.toProbeSum.total i s
  obtain ⟨_,af,ax⟩ := xa.2
  obtain ⟨_,bf,by'⟩ := yb.2
  obtain ⟨_,uf,uz⟩ := uu.2
  obtain ⟨_,vf,vz⟩ := vv.2
  have xy := ap_formula w ax af by' bf bv.2.1 bv.2.2 a₁ a₂ jk
  have eq := hs_unique w (show hs_pair Q e o sign A.1 x B.1 y p from
    ⟨V.1,i,t,s,bv.1,a₀,xy,ts,is'⟩) h
  have vu := ap_formula w vz vf uz uf (am_star_rev w au.2.1) (am_star_rev w au.2.2)
    (aq_comm w a₁ vv.1.2.1) (aq_comm w a₂ vv.1.2.2) jk
  exact ⟨A.1,i,t,s,am_star_rev w au.1,aq_comm w a₀ vv.1.1,vu,ts,
    (ag_rows w am_refl am_refl eq).mp is'⟩

end
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- A point has one scalar coordinate and one plane coordinate. -/
def hs_form (Q : X → X → Prop) (e o : X) (sign : Bool) (A B : X × X) (r : X) :=
  hs_pair Q e o sign A.1 A.2 B.1 B.2 r


def hs_mirror (Q : X → X → Prop) (e o f : X) (A U : X × X) :=
  ∃ i j k l, hp_coords Q e o f (A.1,i,j) A.2 ∧ hp_coords Q e o f (U.1,k,l) U.2 ∧
    hp_conjugate Q e o (A.1,i,j) (U.1,k,l)


/-- All arguments are reversed at the same output row. -/
def hs_reversal (Q : X → X → Prop) (e o : X) (sign : Bool)
    (R : (X × X) → (X × X) → Prop) :=
  ∀ {A B U V}, R A U → R B V → ∀ r, hs_form Q e o sign A B r ↔ hs_form Q e o sign V U r


theorem hs_mirror_total (w : rw_marked Q e o f M D P) (ra : Aligned Q e A.1) :
    ∃ U, hs_mirror Q e o f A U := by
  obtain ⟨i,j,xa⟩ := hp_resolve w ra A.2
  obtain ⟨b,rb,ab,_⟩ := am_star_total w ra
  obtain ⟨k,rk,ik,_⟩ := am_star_total w xa.1.2.1
  obtain ⟨l,rl,jl,_⟩ := am_star_total w xa.1.2.2
  have ht : hp_axes Q e (b,k,l) := ⟨rb,rk,rl⟩
  obtain ⟨u,tu⟩ := hp_coords_total w ht
  exact ⟨(b,u),i,j,k,l,xa,tu,ab,ik,jl⟩


theorem hs_mirror_back (w : rw_marked Q e o f M D P) (h : hs_mirror Q e o f A U) :
    hs_mirror Q e o f U A := by
  obtain ⟨i,j,k,l,xa,tu,c⟩ := h
  exact ⟨k,l,i,j,tu,xa,am_star_rev w c.1,am_star_rev w c.2.1,am_star_rev w c.2.2⟩


theorem hs_mirror_law (w : rw_marked Q e o f M D P) (sign : Bool) :
    hs_reversal Q e o sign (hs_mirror Q e o f) := by
  have one {A B U V : X × X} (h : hs_mirror Q e o f A U) (g : hs_mirror Q e o f B V)
      (r : X) (pair : hs_form Q e o sign A B r) : hs_form Q e o sign V U r := by
    obtain ⟨_,_,_,_,ax,ux,au⟩ := h
    obtain ⟨_,_,_,_,by',vy,bv⟩ := g
    exact hp_conjugate_pair w ax by' ux vy au bv pair
  intro A B U V h g r
  exact ⟨one h g r,one (hs_mirror_back w g) (hs_mirror_back w h) r⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

/-- Agreement of a signed functional on the three basis vectors suffices.
    Testing all scalar triples is convenient for the uniqueness statement. -/
theorem hp_separate (w : rw_marked Q e o f M D P)
    (tp : hp_coords Q e o f T p) (zs : hp_coords Q e o f Z s)
    (h : ∀ (A : X × X × X) x i j, hp_coords Q e o f A x →
      hs_pair Q e o sign A.1 x T.1 p i → hs_pair Q e o sign A.1 x Z.1 s j → SameRow Q i j) :
    hp_same Q T Z ∧ SameRow Q p s := by
  obtain ⟨C,tc,_⟩ := hp_correct_total w sign tp.1
  obtain ⟨W,zw,_⟩ := hp_correct_total w sign zs.1
  have ct := hp_correct_rev w tc
  have wz := hp_correct_rev w zw
  have test {A : X × X × X} {i j : X} (ha : hp_axes Q e A)
      (ai : hp_dot Q e o A C i) (aj : hp_dot Q e o A W j) : SameRow Q i j := by
    obtain ⟨x,xa⟩ := hp_coords_total w ha
    exact h A x i j xa (hp_evaluate w xa tp ct ai) (hp_evaluate w xa zs wz aj)
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have h₀ : hp_axes Q e (e,o,o) := ⟨am_unit,am_null w,am_null w⟩
  have h₁ : hp_axes Q e (o,e,o) := ⟨am_null w,am_unit,am_null w⟩
  have h₂ : hp_axes Q e (o,o,e) := ⟨am_null w,am_null w,am_unit⟩
  have d₀ (B : X × X × X) : hp_dot Q e o (e,o,o) B B.1 :=
    ⟨B.1,o,o,o,am_one_left,am_zero_left,am_zero_left,(zero o).1,(zero B.1).2⟩
  have d₁ (B : X × X × X) : hp_dot Q e o (o,e,o) B B.2.1 :=
    ⟨o,B.2.1,o,B.2.1,am_zero_left,am_one_left,am_zero_left,(zero B.2.1).2,(zero B.2.1).1⟩
  have d₂ (B : X × X × X) : hp_dot Q e o (o,o,e) B B.2.2 :=
    ⟨o,o,B.2.2,B.2.2,am_zero_left,am_zero_left,am_one_left,(zero B.2.2).1,(zero B.2.2).1⟩
  have eq₀ := test h₀ (d₀ C) (d₀ W)
  have eq₁ := test h₁ (d₁ C) (d₁ W)
  have eq₂ := test h₂ (d₂ C) (d₂ W)
  obtain ⟨_,_,a,b,c,d',e'⟩ := ct
  obtain ⟨_,_,i,j,k,l,m⟩ := wz
  have same₀ := am_star_congr w a i eq₀
  have same₁ := hs_sign_unique w d' l (am_star_congr w b j eq₁)
  have same₂ := hs_sign_unique w e' m (am_star_congr w c k eq₂)
  obtain ⟨_,tf,sum⟩ := tp.2
  obtain ⟨_,zf,add⟩ := zs.2
  exact ⟨⟨same₀,same₁,same₂⟩,g.single
    ((ag_rows w same₁ (am_congr w tf zf same₂ am_refl) am_refl).mp sum) add⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- The three real readings on x and its double force the corresponding
    images to be a point and its own double. No action on sums is assumed. -/
theorem hs_force_double (w : rw_marked Q e o f M D P)
    (xz : IntrinsicSum Q x x z) (hx : hs_match (ac_compact Q e o) (ac_partner Q e o) x x u u)
    (hz : hs_match (ac_compact Q e o) (ac_partner Q e o) z z p p) (hm : hs_match (ac_compact Q e o) (ac_partner Q e o) z x p u) :
    IntrinsicSum Q u u p := by
  have g := an_group w
  obtain ⟨a,xx,_⟩ := ap_total w x x
  obtain ⟨b,aa⟩ := g.reversible.toProbeSum.total a a
  obtain ⟨c,bb⟩ := g.reversible.toProbeSum.total b b
  have sa := ah_symmetric w xx xx
  have sb := ap_star_add w sa sa aa aa
  have sc := ap_star_add w sb sb bb bb
  have zx := ap_add w xx xx xz aa
  have zz := ah_add_right w zx zx xz bb
  have uu := hs_match_real w xx sa hx
  have pu := hs_match_real w zx sb hm
  have pp := hs_match_real w zz sc hz
  obtain ⟨t,ut⟩ := g.reversible.toProbeSum.total u u
  have tu := ap_add w uu uu ut aa
  have tt := ah_add_right w tu tu ut bb
  have pt := ah_add_right w pu pu ut bb
  have tp := ap_swap w pt sc
  exact (ag_rows w am_refl am_refl (hs_probe_identify w tt pt tp pp)).mp ut


/-- Five positions of the two tables suffice. The second copy of x
    is derived in the target solely from the three Gram positions. -/
theorem hs_five_cells (w : rw_marked Q e o f M D P)
    (xz : IntrinsicSum Q x x z) (hx : hs_match (ac_compact Q e o) (ac_partner Q e o) x x u u)
    (hz : hs_match (ac_compact Q e o) (ac_partner Q e o) z z p p) (hm : hs_match (ac_compact Q e o) (ac_partner Q e o) z x p u)
    (h : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) (k' : hs_match (ac_compact Q e o) (ac_partner Q e o) z y p v) :
    ap_value Q e o x y a ↔ ap_value Q e o u v a := by
  have up := hs_force_double w xz hx hz hm
  refine ⟨fun xy => hs_match_twice w xy xz up h k',?_⟩
  intro uv
  obtain ⟨_,xy,_⟩ := ap_total w x y
  exact ap_compat w xy am_refl am_refl (ap_unique w (hs_match_twice w xy xz up h k') uv)


/-- A relation defined at every input supplies the doubled probe.
    Testing both tables forces the complete plane pairing. -/
theorem hs_whole_pair (w : rw_marked Q e o f M D P) {R : X → X → Prop}
    (all : ∀ x, ∃ u, R x u)
    (matchings : ∀ {x y u v}, R x u → R y v → hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v)
    (xu : R x u) (yv : R y v) : ap_value Q e o x y a ↔ ap_value Q e o u v a := by
  obtain ⟨z,xz⟩ := (an_group w).reversible.toProbeSum.total x x
  obtain ⟨p,zp⟩ := all z
  exact hs_five_cells w xz (matchings xu xu) (matchings zp zp) (matchings zp xu)
    (matchings xu yv) (matchings zp yv)

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {a' b' c' d' k' u' v' : X}

theorem hs_args (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) : Aligned Q e a ∧ Aligned Q e b := by
  obtain ⟨_,_,_,_,bi,ai,_⟩ := h
  exact ⟨ad_axis w ai,am_star_axis w bi⟩


theorem hs_swap (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) (st : am_star Q e o r s) :
    hs_pair Q e o sign b y a x s := by
  obtain ⟨ra,rb⟩ := hs_args w h
  obtain ⟨_,rev⟩ := hs_total w sign rb ra y x
  have eq := am_star_congr w (hs_adjoint w h rev) st am_refl
  obtain ⟨i,u,v,t,ai,bi,yx,vt,sum⟩ := rev
  exact ⟨i,u,v,t,ai,bi,yx,vt,(ag_rows w am_refl am_refl eq).mp sum⟩


theorem hs_add (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x c z r) (g : hs_pair Q e o sign b y c z s)
    (ab : IntrinsicSum Q a b d) (xy : IntrinsicSum Q x y v) (rs : IntrinsicSum Q r s t) :
    hs_pair Q e o sign d v c z t := by
  obtain ⟨i,p,u,m,ci,ai,xz,um,pm⟩ := h
  obtain ⟨j,q,l,n,cj,bj,yz,ln,qn⟩ := g
  have bi := am_move w bj am_refl (am_star_congr w cj ci am_refl) am_refl
  have rd := an_sum_axis w (ad_axis w ai) (ad_axis w bi) ab
  obtain ⟨k,di,_⟩ := am_total w rd i
  obtain ⟨h',ul⟩ := (an_group w).reversible.toProbeSum.total u l
  obtain ⟨z',mn,rev⟩ := hp_sign_sum w um ln ul
  exact ⟨i,k,h',z',ci,di,ap_add w xz yz xy ul,hs_reverse_sign w rev,
    raq_medial w pm qn (ad_right w (an_group w) ab ai bi di) mn rs⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

theorem hp_dot_add (w : rw_marked Q e o f M D P)
    (h : hp_dot Q e o A B r) (g : hp_dot Q e o A C s)
    (bc : hp_add Q B C F) (rs : IntrinsicSum Q r s t) : hp_dot Q e o A F t := by
  obtain ⟨i,j,k,l,ai,bj,ck,jk,il⟩ := h
  obtain ⟨p,q,u,v,ap,bq,cu,qu,pv⟩ := g
  obtain ⟨a,ha,_⟩ := am_total w (ad_axis w ai) F.1
  obtain ⟨b,hb,_⟩ := am_total w (ad_axis w bj) F.2.1
  obtain ⟨c,hc,_⟩ := am_total w (ad_axis w ck) F.2.2
  obtain ⟨d,ld⟩ := (an_group w).reversible.toProbeSum.total l v
  exact ⟨a,b,c,d,ha,hb,hc,
    raq_medial w jk qu (ag_distrib w bc.2.1 bj bq hb) (ag_distrib w bc.2.2 ck cu hc) ld,
    raq_medial w il pv (ag_distrib w bc.1 ai ap ha) ld rs⟩


theorem hp_dot_annul (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (ab : hp_wedge Q e o A B C) : hp_dot Q e o A C o := by
  obtain ⟨_,i,j,k,t,ai,bj,ck,jk,_⟩ := hp_dot_total w ha C
  exact ⟨i,j,k,t,ai,bj,ck,jk,hp_first_dot w ab ai bj ck jk⟩


/-- Polarize the repeated column identity at A + F. This works even if
    the signed form has nonzero null vectors. -/
theorem hp_exchange (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (hf : hp_axes Q e F)
    (ab : hp_wedge Q e o A B C) (fb : hp_wedge Q e o F B G)
    (ag : hp_dot Q e o A G s) (fc : hp_dot Q e o F C r) : IntrinsicSum Q r s o := by
  obtain ⟨U,af⟩ := hp_add_total w A F
  obtain ⟨V,cg⟩ := hp_add_total w C G
  have hu : hp_axes Q e U := ⟨an_sum_axis w ha.1 hf.1 af.1,
    an_sum_axis w ha.2.1 hf.2.1 af.2.1,an_sum_axis w ha.2.2 hf.2.2 af.2.2⟩
  have ub : hp_wedge Q e o U B V :=
    ⟨hp_minor_left w ab.1 fb.1 af.2.1 af.2.2 cg.1,
     hp_minor_left w ab.2.1 fb.2.1 af.2.2 af.1 cg.2.1,
     hp_minor_left w ab.2.2 fb.2.2 af.1 af.2.1 cg.2.2⟩
  have hv := hp_wedge_axes w hb ub
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨t,sr⟩ := g.reversible.toProbeSum.total s r
  have av := hp_dot_add w (hp_dot_annul w ha ab) ag cg (zero s).1
  have fv := hp_dot_add w fc (hp_dot_annul w hf fb) cg (zero r).2
  have vu := hp_dot_add w (hp_dot_swap w hv av) (hp_dot_swap w hv fv) af sr
  obtain ⟨_,_,_,_,ai,bj,ck,jk,it⟩ := hp_dot_swap w hu vu
  have eq := g.single it (hp_first_dot w ub ai bj ck jk)
  exact an_swap w ((ag_rows w am_refl am_refl eq).mp sr)


theorem hp_exchange_zero (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (hf : hp_axes Q e F)
    (ab : hp_wedge Q e o A B C) (fb : hp_wedge Q e o F B G)
    (ag : hp_dot Q e o A G o) (fc : hp_dot Q e o F C r) : SameRow Q r o := by
  have g := an_group w
  exact g.single (g.reversible.toProbeSum.zero g.origin r).2 (hp_exchange w ha hb hf ab fb ag fc)


/-- The complement of the two polar inputs has zero wedge with the pole.
    Only three tests of the alternating volume are needed. -/
theorem hp_perpendicular_wedge (w : rw_marked Q e o f M D P)
    (ab : hp_polar Q e o f sign A x B y T p) (uz : hp_coords Q e o f U z)
    (ua : hs_pair Q e o sign U.1 z A.1 x o) (ub : hs_pair Q e o sign U.1 z B.1 y o)
    (tu : hp_wedge Q e o T U C) : hp_same Q C (o,o,o) := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have test {F : X × X × X} {r : X} (hf : hp_axes Q e F)
      (fc : hp_dot Q e o F C r) : SameRow Q r o := by
    obtain ⟨v,fv⟩ := hp_coords_total w hf
    obtain ⟨Z,s,fu⟩ := hp_polar_total w sign fv uz
    obtain ⟨i,fa⟩ := hs_total w sign hf.1 ab.1.1.1 v x
    obtain ⟨j,fb⟩ := hs_total w sign hf.1 ab.2.1.1.1 v y
    have det : hp_minor Q e o i j o o o :=
      ⟨o,o,am_zero_right w (hs_axis w fa),am_zero_right w (hs_axis w fb),(zero o).1⟩
    have hit := (hp_lagrange_minor w fu ab fa fb ua ub).mp det
    obtain ⟨G,fg,gz⟩ := fu.2.2.2
    exact hp_exchange_zero w ab.2.2.1.1 uz.1 hf tu fg
      (hp_read_dot w ab.2.2.1 fu.2.2.1 gz hit) fc
  have h₀ : hp_axes Q e (e,o,o) := ⟨am_unit,am_null w,am_null w⟩
  have h₁ : hp_axes Q e (o,e,o) := ⟨am_null w,am_unit,am_null w⟩
  have h₂ : hp_axes Q e (o,o,e) := ⟨am_null w,am_null w,am_unit⟩
  exact ⟨test h₀ (r := C.1)
      ⟨C.1,o,o,o,am_one_left,am_zero_left,am_zero_left,(zero o).1,(zero C.1).2⟩,
    test h₁ (r := C.2.1)
      ⟨o,C.2.1,o,C.2.1,am_zero_left,am_one_left,am_zero_left,(zero C.2.1).2,(zero C.2.1).1⟩,
    test h₂ (r := C.2.2)
      ⟨o,o,C.2.2,C.2.2,am_zero_left,am_zero_left,am_one_left,(zero C.2.2).1,(zero C.2.2).1⟩⟩


/-- If the pole is live, every vector in the common perpendicular is its
    scalar multiple, including a vector with zero signed norm. -/
theorem hp_complement (w : rw_marked Q e o f M D P)
    (ab : hp_polar Q e o f sign A x B y T p) (live : ¬ hp_same Q T (o,o,o))
    (uz : hp_coords Q e o f U z)
    (ua : hs_pair Q e o sign U.1 z A.1 x o) (ub : hs_pair Q e o sign U.1 z B.1 y o) :
    ∃ k, am_mul Q e o k T.1 U.1 ∧ am_mul Q e o k p z := by
  have tp := ab.2.2.1
  obtain ⟨C,tu⟩ := hp_total w tp.1 U
  have van := hp_perpendicular_wedge w ab uz ua ub tu
  obtain ⟨k,mul⟩ := ((hp_dependence w tp.1 uz.1 tu).mp van).resolve_left live
  obtain ⟨v,kv,_⟩ := am_total w (ad_axis w mul.1) p
  have uv := hp_coords_scale w (Z := U) tp mul kv
  obtain ⟨_,vf,sv⟩ := uv.2
  obtain ⟨_,zf,sz⟩ := uz.2
  have vz := (an_group w).single
    ((ag_rows w am_refl (am_congr w vf zf am_refl am_refl) am_refl).mp sv) sz
  exact ⟨k,mul.1,am_move w kv am_refl am_refl vz⟩


theorem hp_live_pole (w : rw_marked Q e o f M D P)
    (ab : hp_polar Q e o f sign A x B y T p)
    (na : ¬ hs_pair Q e o sign A.1 x A.1 x o) (nb : ¬ hs_pair Q e o sign B.1 y B.1 y o)
    (orth : hs_pair Q e o sign A.1 x B.1 y o) : ¬ hp_same Q T (o,o,o) := by
  obtain ⟨i,aa⟩ := hs_total w sign ab.1.1.1 ab.1.1.1 x x
  obtain ⟨j,bb⟩ := hs_total w sign ab.2.1.1.1 ab.2.1.1.1 y y
  obtain ⟨k,ij,_⟩ := am_total w (hs_axis w aa) j
  have nk := aq_live w ij (fun h => na ((hs_zero w aa).mp h)) (fun h => nb ((hs_zero w bb).mp h))
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have tt := (hp_lagrange_minor w ab ab aa orth (hs_swap w orth am_star_zero) bb).mp
    (show hp_minor Q e o i o o j k from ⟨k,o,ij,am_zero_left,(zero k).1⟩)
  intro h
  obtain ⟨ao,xo⟩ := (hs_anisotropic w).mp ((hp_compact_null w ab.2.2.1).mpr h)
  have z : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  exact nk ((hs_zero w tt).mpr ⟨o,o,o,o,.inl ⟨ao,am_refl⟩,.inl ⟨ao,am_refl⟩,
    ap_compat w (ap_zero w p) (am_rev xo) am_refl am_refl,z,(zero o).1⟩)

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}
variable {I : Type} {Y Z' : I → X × X}

theorem hs_reversed_read (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (au : R A U) (bv : R B V) :
    hs_read Q e o sign A.1 A.2 B.1 B.2 q t ↔ hs_read Q e o sign U.1 U.2 V.1 V.2 q t := by
  constructor
  · rintro ⟨i,j,c,d,r,s,aa,bb,ab,ba,ij,cd,n,div,sum⟩
    exact ⟨i,j,d,c,r,s,(law au au i).mp aa,(law bv bv j).mp bb,
      (law bv au d).mp ba,(law au bv c).mp ab,ij,aq_comm w cd (hs_axis w ba),n,div,sum⟩
  rintro ⟨i,j,c,d,r,s,uu,vv,uv,vu,ij,cd,n,div,sum⟩
  exact ⟨i,j,d,c,r,s,(law au au i).mpr uu,(law bv bv j).mpr vv,
    (law au bv d).mpr vu,(law bv au c).mpr uv,ij,aq_comm w cd (hs_axis w vu),n,div,sum⟩


/-- In the row language subtraction is specified by b+d=a, y+v=x.
    Move the same difference through each slot of the signed pairing. -/
theorem hs_minus_left (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x c z i) (g : hs_pair Q e o sign b y c z j)
    (bd : IntrinsicSum Q b d a) (yv : IntrinsicSum Q y v x)
    (jk : IntrinsicSum Q j k i) : hs_pair Q e o sign d v c z k := by
  have rd := az_diff_axis w (hs_args w g).1 (hs_args w h).1 bd
  obtain ⟨l,dl⟩ := hs_total w sign rd (hs_args w h).2 v z
  obtain ⟨_,jl⟩ := (an_group w).reversible.toProbeSum.total j l
  have eq := hs_unique w (hs_add w g dl bd yv jl) h
  have lk := (an_group w).cancel jl jk eq
  obtain ⟨a',b',c',d',s',m',p',t',sum⟩ := dl
  exact ⟨a',b',c',d',s',m',p',t',(ag_rows w am_refl am_refl lk).mp sum⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}
variable {H J N H' J' N' : X → Prop}

/-- Joint rescaling of a homogeneous scalar coordinate and its plane row. -/
def hs_smul (Q : X → X → Prop) (e o l : X) (A U : X × X) :=
  am_mul Q e o l A.1 U.1 ∧ am_mul Q e o l A.2 U.2

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- Two self-adjoint bases with the same cube agree. If they were
    different then their product would be the square of their sum.
    Expanding that square leaves three nonnegative terms adding to zero. -/
theorem hs_real_cube (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a a) (sb : am_star Q e o b b)
    (h : hs_cube Q e o a r) (g : hs_cube Q e o b r) : SameRow Q a b := by
  rcases hs_row_cases w a b with eq|ne
  · exact eq
  have group := an_group w
  have ra := am_star_axis w sa
  have rb := am_star_axis w sb
  obtain ⟨k,rk,sum,_⟩ := ah_sum w ra rb
  obtain ⟨p,ab,_⟩ := am_total w ra b
  have kk := hs_equal_cubes w h g ne am_refl sum ab
  have sq : ro_real_square Q e o p := ⟨k,ap_star_add w sa sb sum sum,kk⟩
  obtain ⟨u,aa,_⟩ := am_total w ra a
  obtain ⟨v,bb,_⟩ := am_total w rb b
  obtain ⟨i,ak,_⟩ := am_total w ra k
  obtain ⟨j,bk,_⟩ := am_total w rb k
  have pu := an_swap w (ag_distrib w sum aa ab ak)
  have pv := ag_distrib w sum (aq_comm w ab rb) bb bk
  have ij := ad_right w group sum ak bk kk
  obtain ⟨t,uj⟩ := group.reversible.toProbeSum.total u j
  have zero := group.cancel (az_rotate w pu uj ij) (group.reversible.toProbeSum.zero group.origin p).2 am_refl
  have vb : ro_real_square Q e o v := ⟨b,sb,bb⟩
  obtain ⟨uo,jo⟩ := ro_proper w ⟨a,sa,aa⟩ (ro_add w sq vb pv) ((ag_rows w am_refl am_refl zero).mp uj)
  have vo := (ro_proper w sq vb ((ag_rows w am_refl am_refl jo).mp pv)).2
  exact am_trans (((am_zero w aa).mp uo).elim id id)
    (am_rev (((am_zero w bb).mp vo).elim id id))


theorem hs_fixed_shift (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a a) (sb : am_star Q e o b b)
    (h : ac_shift Q e o a r) (g : ac_shift Q e o b r) : SameRow Q a b := by
  obtain ⟨u,i,eu,uu,ui⟩ := h
  obtain ⟨v,j,ev,vv,vj⟩ := g
  exact (an_group w).cancel eu ev (hs_real_cube w (ap_star_add w am_star_one sa eu eu)
    (ap_star_add w am_star_one sb ev ev) ⟨i,uu,ui⟩ ⟨j,vv,vj⟩)


/-- Cubing commutes with multiplication, at the internally constructed
    exponent obtained by two successor steps from the unit. -/
theorem hs_cube_product (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o a r) (g : hs_cube Q e o b s)
    (ab : am_mul Q e o a b c) (rs : am_mul Q e o r s t) : hs_cube Q e o c t := by
  obtain ⟨_,aa,ar⟩ := h
  obtain ⟨_,bb,bs⟩ := g
  obtain ⟨d,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨_,de⟩ := (an_group w).reversible.toProbeSum.total d e
  have rc := am_closed w ab (ad_axis w bb)
  obtain ⟨i,cc,_⟩ := am_total w rc c
  have pa := rpow_succ (rpow_succ (rpow_one w (ad_axis w aa)) ee aa) de ar
  have pb := rpow_succ (rpow_succ (rpow_one w (ad_axis w bb)) ee bb) de bs
  have pc := (rpow_product w ab pa pb).mpr rs
  exact ⟨i,cc,(rpow_step w (rpow_succ (rpow_one w rc) ee cc) de).mp pc⟩


/-- A scalar sharing its cube with a self-adjoint scalar has the same
    squared norm. This does not assert equality of the scalars. -/
theorem hs_cube_modulus (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a a) (uv : am_star Q e o u v)
    (g : hs_cube Q e o a r) (h : hs_cube Q e o u r)
    (aa : am_mul Q e o a a k) : am_mul Q e o u v k := by
  obtain ⟨i,m,s⟩ := g
  have sr := ac_star_product w sa (ac_star_product w sa sa m m) s s
  obtain ⟨_,uu,ur⟩ := h
  have rv := am_star_axis w (am_star_rev w uv)
  obtain ⟨j,vv,_⟩ := am_total w rv v
  obtain ⟨_,vt,_⟩ := am_total w rv j
  have st := ac_star_product w uv (ac_star_product w uv uv uu vv) ur vt
  have vr := am_move w vt am_refl am_refl (am_star_congr w st sr am_refl)
  obtain ⟨_,rr,_⟩ := am_total w (am_star_axis w sr) r
  obtain ⟨_,prod,_⟩ := am_total w (am_star_axis w uv) v
  have eq := hs_real_cube w (ro_self w (rr_norm w uv prod)) (ac_star_product w sa sa aa aa)
    (hs_cube_product w ⟨_,uu,ur⟩ ⟨j,vv,vr⟩ prod rr)
    (hs_cube_product w ⟨i,m,s⟩ ⟨i,m,s⟩ aa rr)
  exact am_move w prod am_refl am_refl eq

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

/-- Changing names for zero and the unit is legitimate even in the
    clauses asking for an exact endpoint. Use saturation of the motion. -/
theorem hs_rebase_mul (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j) (yz : SameRow Q y z)
    (h : am_mul Q a b k x y) : am_mul Q i j k x z := by
  rcases h with ⟨kb,yb⟩|⟨A,B,p,ak,xy⟩
  · exact .inl ⟨am_trans kb bj,am_trans (am_rev yz) (am_trans yb bj)⟩
  obtain ⟨V,s,m⟩ := am_full (am_exact w p)
  exact .inr ⟨V,B,pmv_of s,m _ _ _ _ ak ai am_refl,m _ _ _ _ xy am_refl yz⟩


theorem hs_rebase_recip (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ac_recip Q a b x y) : ac_recip Q i j x y := by
  rcases h with ⟨xb,yb⟩|xy
  · exact .inl ⟨am_trans xb bj,am_trans yb bj⟩
  exact .inr (hs_rebase_mul w ai bj ai xy)


theorem hs_rebase_value (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ap_value Q a b x y z) : ap_value Q i j x y z :=
  ⟨(ir_aligned (dc_rows w.1) ai am_refl).mp h.1,
    fun m => h.2 (hs_rebase_mul w (am_rev ai) (am_rev bj) am_refl m)⟩


theorem hs_rebase_shift (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ac_shift Q a b x z) : ac_shift Q i j x z := by
  obtain ⟨u,v,s,p,q⟩ := h
  exact ⟨u,v,(ag_rows w ai am_refl am_refl).mp s,
    hs_rebase_mul w ai bj am_refl p,hs_rebase_mul w ai bj am_refl q⟩


theorem hs_rebase_compact (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ac_compact Q a b x y z) : ac_compact Q i j x y z := by
  obtain ⟨c,v,s⟩ := h
  exact ⟨c,hs_rebase_value w ai bj v,hs_rebase_shift w ai bj s⟩


theorem hs_rebase_partner (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ac_partner Q a b x y z) : ac_partner Q i j x y z := by
  obtain ⟨c,d,t,v,s,g,r⟩ := h
  exact ⟨c,d,t,hs_rebase_value w ai bj v,(ag_rows w am_refl am_refl bj).mp s,
    hs_rebase_shift w ai bj g,hs_rebase_recip w ai bj r⟩


/-- A change of representative preserves the actual return test. -/
theorem hs_rebase_solution (sol : rax_solution Q e K L) (ei : SameRow Q e i) :
    rax_solution Q i K L := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have w' := rw_across (dc_rows w.1) ei am_refl am_refl w
  exact rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,_,_,_,w',
    fun x y z => (k x y z).trans ⟨hs_rebase_compact w ei am_refl,
      hs_rebase_compact w (am_rev ei) am_refl⟩,
    fun x y z => (l x y z).trans ⟨hs_rebase_partner w ei am_refl,
      hs_rebase_partner w (am_rev ei) am_refl⟩⟩)


/-- A constant row on the reciprocal face singles out exactly the
    same class of unit names as a constant row on the compact face. -/
theorem hs_partner_unit (w : rw_marked Q e o f M D P)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    hs_unit L i ↔ SameRow Q e i := by
  constructor
  · rintro ⟨u,h⟩
    exact ac_partner_unique w (ac_unit w (ap_null w (ra_origin w) u)).2 ((second u o i).mp (h o))
  intro ei
  refine ⟨o,?_⟩
  intro x
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact (second o x i).mpr ⟨o,o,e,ap_zero w x,(zero o).1,
    ⟨e,e,(zero e).2,am_one_left,am_one_left⟩,
    .inr (am_move w (am_one_right w am_unit) am_refl ei am_refl)⟩


theorem hs_common_unit (sol : rax_solution Q e K L) :
    (hs_unit K i ↔ SameRow Q e i) ∧ (hs_unit L i ↔ SameRow Q e i) := by
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨hs_unit_iff w k,hs_partner_unit w l⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

/-- Recover the two incidence predicates as the two zero-output tests. -/
theorem hs_links_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∀ x y, Links K x y ↔ K x y o) ∧ (∀ x y, Links L x y ↔ L x y o) := by
  have k := au_links first
  have l := au_links second
  rcases rt_decide w with loop|off
  · obtain ⟨a,b⟩ := (ac_links w).1 loop
    obtain ⟨c,d⟩ := (ac_vanish w).1 loop
    exact ⟨fun x y => (k x y).trans ((b x y).symm.trans ((d x y).symm.trans (first x y o).symm)),
      fun x y => (l x y).trans ((a x y).symm.trans ((c x y).symm.trans (second x y o).symm))⟩
  obtain ⟨a,b⟩ := (ac_links w).2 off
  obtain ⟨c,d⟩ := (ac_vanish w).2 off
  exact ⟨fun x y => (k x y).trans ((a x y).symm.trans ((c x y).symm.trans (first x y o).symm)),
    fun x y => (l x y).trans ((b x y).symm.trans ((d x y).symm.trans (second x y o).symm))⟩


theorem hs_blank (w : rw_marked Q e o f M D P)
    (d : Equivalent Q R ∨ Equivalent (po_flip Q o) R) (blank : Origin R j) : SameRow Q j o := by
  apply (am_is_zero w).mp
  rcases d with h|h
  · exact (h.origin _).mpr blank
  exact (mi_origin (an_map w).1).mp ((h.origin _).mpr blank)


/-- The index and output of one constant row recover zero and one
    together. Every representative of either row works on both faces. -/
theorem hs_constant_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (ConstantRow K j i ↔ SameRow Q j o ∧ SameRow Q e i) ∧
    (ConstantRow L j i ↔ SameRow Q j o ∧ SameRow Q e i) := by
  obtain ⟨k,l⟩ := hs_links_cells w first second
  have sides := au_pair w first second
  have dk : Equivalent Q (Links K) ∨ Equivalent (po_flip Q o) (Links K) :=
    sides.elim (fun t => .inl t.1) (fun t => .inr t.2)
  have dl : Equivalent Q (Links L) ∨ Equivalent (po_flip Q o) (Links L) :=
    sides.elim (fun t => .inr t.2) (fun t => .inl t.1)
  have val (jo : SameRow Q j o) (x : X) : ap_value Q e o j x o :=
    ap_compat w (ap_zero w x) (am_rev jo) am_refl am_refl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    have ei := (hs_unit_iff w first).mp ⟨j,h⟩
    refine ⟨hs_blank w dk ?_,ei⟩
    intro x jx
    have io := ac_compact_unique w ((first j x i).mp (h x))
      ((first j x o).mp ((k j x).mp jx))
    exact am_one_live w (am_trans ei io)
  · rintro ⟨jo,ei⟩ x
    obtain ⟨a,p,s⟩ := (ac_unit w (val jo x)).1
    exact (first _ _ _).mpr ⟨a,p,hs_shift_move w s am_refl ei⟩
  · intro h
    have ei := (hs_partner_unit w second).mp ⟨j,h⟩
    refine ⟨hs_blank w dl ?_,ei⟩
    intro x jx
    have io := ac_partner_unique w ((second j x i).mp (h x))
      ((second j x o).mp ((l j x).mp jx))
    exact am_one_live w (am_trans ei io)
  rintro ⟨jo,ei⟩ x
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact (second j x i).mpr ⟨o,o,e,val jo x,(zero o).1,
    ⟨e,e,(zero e).2,am_one_left,am_one_left⟩,
    .inr (am_move w (am_one_right w am_unit) am_refl ei am_refl)⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

/-- One operation on a single table. Read its incidence, find a
    constant output and an origin, reverse the first point, and take
    the reciprocal extended by zero. No polarity tag is required. -/
def hs_mate (K : X → X → X → Prop) (x y z : X) :=
  ∃ i j v t, ConstantRow K j i ∧ IntrinsicSum (Links K) x v j ∧
    K v y t ∧ ac_recip (Links K) i j t z


theorem hs_mate_cell (w : rw_marked (Links K) e o f M D P)
    (marks : ∀ j i, ConstantRow K j i ↔ SameRow (Links K) j o ∧ SameRow (Links K) e i) :
    hs_mate K x y z ↔ ∃ v t, IntrinsicSum (Links K) x v o ∧ K v y t ∧
      ac_recip (Links K) e o t z := by
  constructor
  · rintro ⟨i,j,v,t,c,xv,vy,tz⟩
    obtain ⟨jo,ei⟩ := (marks j i).mp c
    exact ⟨v,t,(ag_rows w am_refl am_refl jo).mp xv,vy,
      hs_rebase_recip w (am_rev ei) jo tz⟩
  rintro ⟨v,t,xv,vy,tz⟩
  exact ⟨e,o,v,t,(marks o e).mpr ⟨am_refl,am_refl⟩,xv,vy,tz⟩


/-- At opposite first arguments the cubed output and the reciprocal
    output are reciprocal rows, including when both vanish. -/
theorem hs_opposite_cells (w : rw_marked Q e o f M D P)
    (xv : IntrinsicSum Q x v o) :
    ac_partner Q e o x y z ↔ ∃ t, ac_compact Q e o v y t ∧ ac_recip Q e o t z := by
  constructor
  · rintro ⟨a,b,t,xy,ab,s,r⟩
    exact ⟨t,⟨b,hs_negate_pair w xv ab xy,s⟩,r⟩
  rintro ⟨t,⟨b,vy,s⟩,r⟩
  obtain ⟨a,ba,_⟩ := (an_group w).inverse b
  exact ⟨a,b,t,hs_negate_pair w (an_swap w xv) ba vy,an_swap w ba,s,r⟩


theorem hs_opposite_back (w : rw_marked Q e o f M D P)
    (xv : IntrinsicSum Q x v o) :
    ac_compact Q e o x y z ↔ ∃ t, ac_partner Q e o v y t ∧ ac_recip Q e o t z := by
  constructor
  · intro h
    obtain ⟨a,p,s⟩ := h
    obtain ⟨_,r,axis⟩ := ac_shift_total w p.1
    have rz := am_along axis (ac_shift_unique w r s am_refl)
    obtain ⟨t,zt⟩ := ac_recip_total w rz
    exact ⟨t,(hs_opposite_cells w (an_swap w xv)).mpr ⟨z,⟨a,p,s⟩,zt⟩,hs_inverse_flip w zt⟩
  rintro ⟨t,h,tz⟩
  obtain ⟨c,⟨a,p,s⟩,ct⟩ := (hs_opposite_cells w (an_swap w xv)).mp h
  have cz := ac_recip_unique w (hs_inverse_flip w ct) tz am_refl
  exact ⟨a,p,hs_shift_move w s am_refl cz⟩


theorem hs_compact_mate (w : rw_marked (Links K) e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact (Links K) e o x y z) :
    hs_mate K x y z ↔ ac_partner (Links K) e o x y z := by
  refine (hs_mate_cell w (fun _ _ =>
    (hs_constant_cells w first (L := ac_partner (Links K) e o) (fun _ _ _ => Iff.rfl)).1)).trans ?_
  constructor
  · rintro ⟨v,t,xv,h,r⟩
    exact (hs_opposite_cells w xv).mpr ⟨t,(first _ _ _).mp h,r⟩
  intro h
  obtain ⟨v,xv,_⟩ := (an_group w).inverse x
  obtain ⟨t,k,r⟩ := (hs_opposite_cells w xv).mp h
  exact ⟨v,t,xv,(first _ _ _).mpr k,r⟩


theorem hs_partner_mate (w : rw_marked (Links L) e o f M D P)
    (second : ∀ x y z, L x y z ↔ ac_partner (Links L) e o x y z) :
    hs_mate L x y z ↔ ac_compact (Links L) e o x y z := by
  refine (hs_mate_cell w (fun _ _ =>
    (hs_constant_cells w (K := ac_compact (Links L) e o) (fun _ _ _ => Iff.rfl) second).2)).trans ?_
  constructor
  · rintro ⟨v,t,xv,h,r⟩
    exact (hs_opposite_back w xv).mpr ⟨t,(second _ _ _).mp h,r⟩
  intro h
  obtain ⟨v,xv,_⟩ := (an_group w).inverse x
  obtain ⟨t,l,r⟩ := (hs_opposite_back w xv).mp h
  exact ⟨v,t,xv,(second _ _ _).mpr l,r⟩


theorem hs_mates (sol : rax_solution Q e K L) :
    (∀ x y z, hs_mate K x y z ↔ L x y z) ∧ (∀ x y z, hs_mate L x y z ↔ K x y z) := by
  obtain ⟨h,g⟩ := hs_both_inputs sol
  constructor
  · obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp h)
    exact fun x y z => (hs_compact_mate w k).trans (l x y z).symm
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp g)
  exact fun x y z => (hs_partner_mate w l).trans (k x y z).symm


theorem hs_replace_tables {U V : X → X → X → Prop} (sol : rax_solution Q e K L)
    (k : ∀ x y z, U x y z ↔ K x y z) (l : ∀ x y z, V x y z ↔ L x y z) :
    rax_solution Q e U V := by
  obtain ⟨o,f,M,D,P,w,h,g⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,
    fun x y z => (k x y z).trans (h x y z),fun x y z => (l x y z).trans (g x y z)⟩)


theorem hs_mate_return (sol : rax_solution Q e K L) :
    rax_solution (Links K) e K (hs_mate K) ∧ rax_solution (Links L) e (hs_mate L) L := by
  obtain ⟨a,b⟩ := hs_both_inputs sol
  obtain ⟨h,g⟩ := hs_mates sol
  exact ⟨hs_replace_tables a (fun _ _ _ => Iff.rfl) h,hs_replace_tables b g (fun _ _ _ => Iff.rfl)⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

theorem hs_face_order (sol : rax_solution Q e K L) : ¬ Links K e e ∧ Links L e e := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨a,b⟩ := hs_links_cells w k l
  obtain ⟨z,n⟩ := ac_marks w
  exact ⟨fun h => n ((k e e o).mp ((a e e).mp h)),(b e e).mpr ((l e e o).mpr z)⟩


/-- One ternary table is the only free datum. The candidate mark is
    bound here. Both placements of the table use the literal observation
    rule, and the other table is computed in each placement. -/
def hs_face (K : X → X → X → Prop) :=
  ∃ i, rw_at (Links K) i ∧
    (Concise.ContactInput.observe (Links K) i K (hs_mate K) ∨
     Concise.ContactInput.observe (Links K) i (hs_mate K) K)


theorem hs_literal_solution :
    rax_solution Q e K L ↔ rw_at Q e ∧ Concise.ContactInput.observe Q e K L := by
  refine rax_recover.trans ?_
  constructor
  · rintro ⟨⟨o,f,M,D,P,w⟩,h⟩
    exact ⟨⟨o,f,M,D,P,w⟩,(rax_literal w).mpr h⟩
  rintro ⟨⟨o,f,M,D,P,w⟩,h⟩
  exact ⟨⟨o,f,M,D,P,w⟩,(rax_literal w).mp h⟩


theorem hs_face_runs :
    hs_face K ↔ ∃ i, rax_solution (Links K) i K (hs_mate K) ∨
                      rax_solution (Links K) i (hs_mate K) K := by
  constructor
  · rintro ⟨i,w,h|h⟩
    · exact ⟨i,.inl (hs_literal_solution.mpr ⟨w,h⟩)⟩
    exact ⟨i,.inr (hs_literal_solution.mpr ⟨w,h⟩)⟩
  rintro ⟨i,h|h⟩
  · obtain ⟨w,k⟩ := hs_literal_solution.mp h
    exact ⟨i,w,.inl k⟩
  obtain ⟨w,k⟩ := hs_literal_solution.mp h
  exact ⟨i,w,.inr k⟩


theorem hs_face_of (sol : rax_solution Q e K L) : hs_face K ∧ hs_face L := by
  obtain ⟨h,g⟩ := hs_mate_return sol
  exact ⟨hs_face_runs.mpr ⟨e,.inl h⟩,hs_face_runs.mpr ⟨e,.inr g⟩⟩


theorem hs_face_unit (h : hs_face K) : ∃ i, hs_unit K i := by
  obtain ⟨i,s|s⟩ := hs_face_runs.mp h
  · exact ⟨i,(hs_common_unit s).1.mpr am_refl⟩
  exact ⟨i,(hs_common_unit s).2.mpr am_refl⟩


/-- The diagonal incidence at any recovered unit decides the order
    constructively. This works in the presence of repeated names. -/
theorem hs_face_at (h : hs_face K) (u : hs_unit K i) :
    (¬ Links K i i ∧ rax_solution (Links K) i K (hs_mate K)) ∨
    (Links K i i ∧ rax_solution (Links K) i (hs_mate K) K) := by
  obtain ⟨_,s|s⟩ := hs_face_runs.mp h
  · have r := hs_rebase_solution s ((hs_common_unit s).1.mp u)
    exact .inl ⟨(hs_face_order r).1,r⟩
  have r := hs_rebase_solution s ((hs_common_unit s).2.mp u)
  exact .inr ⟨(hs_face_order r).2,r⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

theorem hs_compact (w : rw_marked Q e o f M D P) :
    ac_compact Q e o x y z ↔ ∃ r, hs_pair Q e o true e x e y r ∧ hs_cube Q e o r z := by
  constructor
  · rintro ⟨a,xy,r,t,ea,sq,p⟩
    exact ⟨r,(hs_affine w).mpr ⟨a,a,xy,am_refl,ea⟩,t,sq,p⟩
  rintro ⟨r,h,t,sq,p⟩
  obtain ⟨a,b,xy,ab,eb⟩ := (hs_affine w).mp h
  exact ⟨a,xy,r,t,(ag_rows w am_refl (am_rev ab) am_refl).mp eb,sq,p⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {a' b' x' y' : X}

theorem hs_first (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r)
    (la : am_mul Q e o l a a') (lx : am_mul Q e o l x x') (lr : am_mul Q e o l r u) :
    hs_pair Q e o sign a' x' b y u := by
  obtain ⟨i,j,k,t,bi,ai,xy,kt,sum⟩ := h
  have rl := ad_axis w la
  obtain ⟨j',lj,_⟩ := am_total w rl j
  obtain ⟨k',lk,_⟩ := am_total w rl k
  obtain ⟨t',lt,_⟩ := am_total w rl t
  exact ⟨i,j',k',t',bi,am_compose w la ai lj,ap_linear w xy lx lk,
    hs_sign_scale w kt lk lt,ag_distrib w sum lj lt lr⟩


theorem hs_second (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) (lm : am_star Q e o l m)
    (lb : am_mul Q e o l b b') (ly : am_mul Q e o l y y') (mr : am_mul Q e o m r u) :
    hs_pair Q e o sign a x b' y' u := by
  obtain ⟨i,j,k,t,bi,ai,xy,kt,sum⟩ := h
  have rm := ad_axis w mr
  obtain ⟨i',mi,_⟩ := am_total w rm i
  obtain ⟨j',mj,_⟩ := am_total w rm j
  obtain ⟨k',mk,_⟩ := am_total w rm k
  obtain ⟨t',mt,_⟩ := am_total w rm t
  obtain ⟨v,av,_⟩ := am_total w (ad_axis w ai) i'
  have jv := az_actions w (ap_star_add w) ai mj mi av
  exact ⟨i',j',k',t',ac_star_product w lm bi lb mi,
    am_move w av am_refl am_refl (am_rev jv),aq_second w xy lm ly mk,
    hs_sign_scale w kt mk mt,ag_distrib w sum mj mt mr⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- For a relation on homogeneous points, each legal output has a preimage
    among the legal inputs. The coordinate mirror below supplies these. -/
def hs_onto (Q : X → X → Prop) (e : X) (R : (X × X) → (X × X) → Prop) :=
  ∀ U : X × X, Aligned Q e U.1 → ∃ A : X × X, Aligned Q e A.1 ∧ R A U


theorem hs_mirror_onto (w : rw_marked Q e o f M D P) :
    hs_onto Q e (hs_mirror Q e o f) := by
  intro U ru
  obtain ⟨A,h⟩ := hs_mirror_total w (A := U) ru
  have g := hs_mirror_back w h
  obtain ⟨_,_,_,_,_,ha,_⟩ := h
  exact ⟨A,ha.1.1,g⟩


theorem hs_image_axis (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (au : R A U) (ra : Aligned Q e A.1) : Aligned Q e U.1 := by
  obtain ⟨r,h⟩ := hs_total w sign ra ra A.2 A.2
  exact (hs_args w ((law au au r).mp h)).1


theorem hs_compare (w : rw_marked Q e o f M D P) (sign : Bool)
    (ru : Aligned Q e U.1) (rv : Aligned Q e V.1)
    (test : ∀ B : X × X, Aligned Q e B.1 → ∃ i,
      hs_form Q e o sign B U i ∧ hs_form Q e o sign B V i) :
    SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2 := by
  obtain ⟨_,_,tp⟩ := hp_resolve w ru U.2
  obtain ⟨_,_,zs⟩ := hp_resolve w rv V.2
  have eq := hp_separate w (sign := sign) tp zs (by
    intro T x i j h tu tv
    obtain ⟨_,bu,bv⟩ := test (T.1,x) h.1.1
    exact am_trans (hs_unique w tu bu) (hs_unique w bv tv))
  exact ⟨eq.1.1,eq.2⟩


theorem hs_add_right (w : rw_marked Q e o f M D P)
    (h : hs_form Q e o sign T U i) (g : hs_form Q e o sign T V j)
    (uv : IntrinsicSum Q U.1 V.1 W.1) (xy : IntrinsicSum Q U.2 V.2 W.2)
    (ij : IntrinsicSum Q i j k) : hs_form Q e o sign T W k := by
  obtain ⟨a,_,ia,_⟩ := am_star_total w (hs_axis w h)
  obtain ⟨b,_,jb,_⟩ := am_star_total w (hs_axis w g)
  obtain ⟨_,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact hs_swap w (hs_add w (hs_swap w h ia) (hs_swap w g jb) uv xy ab)
    (am_star_rev w (ap_star_add w ia jb ij ab))


/-- Reversal and coverage already force additivity. No additive action
    is specified for R. All coordinates of the image are tested. -/
theorem hs_force_sum (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (onto : hs_onto Q e R)
    (ra : Aligned Q e A.1) (rb : Aligned Q e B.1)
    (au : R A U) (bv : R B V) (cw : R C W)
    (ab : IntrinsicSum Q A.1 B.1 C.1) (xy : IntrinsicSum Q A.2 B.2 C.2) :
    IntrinsicSum Q U.1 V.1 W.1 ∧ IntrinsicSum Q U.2 V.2 W.2 := by
  have ru := hs_image_axis w law au ra
  have rv := hs_image_axis w law bv rb
  have rc := hs_image_axis w law cw (an_sum_axis w ra rb ab)
  obtain ⟨i,uv⟩ := (an_group w).reversible.toProbeSum.total U.1 V.1
  obtain ⟨j,pq⟩ := (an_group w).reversible.toProbeSum.total U.2 V.2
  have eq := hs_compare w sign (U := (i,j)) (V := W) (an_sum_axis w ru rv uv) rc (by
    intro T rt
    obtain ⟨F,rf,ft⟩ := onto T rt
    obtain ⟨a,af⟩ := hs_total w sign ra rf A.2 F.2
    obtain ⟨b,bf⟩ := hs_total w sign rb rf B.2 F.2
    obtain ⟨c,sum⟩ := (an_group w).reversible.toProbeSum.total a b
    exact ⟨c,hs_add_right w (W := (i,j)) ((law au ft a).mp af) ((law bv ft b).mp bf) uv pq sum,
      (law cw ft c).mp (hs_add w af bf ab xy sum)⟩)
  exact ⟨(ag_rows w am_refl am_refl eq.1).mp uv,(ag_rows w am_refl am_refl eq.2).mp pq⟩


theorem hs_force_scale (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (onto : hs_onto Q e R) (ra : Aligned Q e A.1)
    (au : R A U) (bv : R B V) (lm : am_star Q e o l m) (la : hs_smul Q e o l A B) :
    hs_smul Q e o m U V := by
  have ru := hs_image_axis w law au ra
  have rv := hs_image_axis w law bv (am_closed w la.1 ra)
  have rm := am_star_axis w (am_star_rev w lm)
  obtain ⟨i,mi,_⟩ := am_total w rm U.1
  obtain ⟨j,mj,_⟩ := am_total w rm U.2
  have eq := hs_compare w sign (U := (i,j)) (V := V) (am_closed w mi ru) rv (by
    intro T rt
    obtain ⟨F,rf,ft⟩ := onto T rt
    obtain ⟨a,af⟩ := hs_total w sign ra rf A.2 F.2
    obtain ⟨b,lb,_⟩ := am_total w (ad_axis w la.1) a
    exact ⟨b,hs_second w ((law au ft a).mp af) (am_star_rev w lm) mi mj lb,
      (law bv ft b).mp (hs_first w af la.1 la.2 lb)⟩)
  exact ⟨am_move w mi am_refl am_refl eq.1,am_move w mj am_refl am_refl eq.2⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Three nonnull mutually perpendicular homogeneous vectors. -/
def hs_frame (Q : X → X → Prop) (e o : X) (sign : Bool) (A B C : X × X) :=
  (¬ hs_form Q e o sign A A o) ∧ (¬ hs_form Q e o sign B B o) ∧
  (¬ hs_form Q e o sign C C o) ∧ hs_form Q e o sign A B o ∧
  hs_form Q e o sign A C o ∧ hs_form Q e o sign B C o


/-- A vector perpendicular to the entire frame has both rows zero.
    No restriction on its own signed norm is needed. -/
theorem hs_frame_zero (w : rw_marked Q e o f M D P) (frame : hs_frame Q e o sign A B C)
    (ua : hs_form Q e o sign U A o) (ub : hs_form Q e o sign U B o)
    (uc : hs_form Q e o sign U C o) : SameRow Q U.1 o ∧ SameRow Q U.2 o := by
  obtain ⟨na,nb,nc,ab,ac,bc⟩ := frame
  obtain ⟨_,_,ax⟩ := hp_resolve w (hs_args w ua).2 A.2
  obtain ⟨_,_,by'⟩ := hp_resolve w (hs_args w ub).2 B.2
  obtain ⟨_,_,cz⟩ := hp_resolve w (hs_args w uc).2 C.2
  obtain ⟨_,_,uv⟩ := hp_resolve w (hs_args w ua).1 U.2
  obtain ⟨T,p,pol⟩ := hp_polar_total w sign ax by'
  have live := hp_live_pole w pol na nb ab
  obtain ⟨_,lc,ly⟩ := hp_complement w pol live cz
    (hs_swap w ac am_star_zero) (hs_swap w bc am_star_zero)
  obtain ⟨_,ku,kx⟩ := hp_complement w pol live uv ua ub
  obtain ⟨r,tc⟩ := hs_total w sign pol.2.2.1.1.1 cz.1.1 p C.2
  have nr : ¬ SameRow Q r o := fun h =>
    nc (hs_first w ((hs_zero w tc).mp h) lc ly (am_zero_right w (ad_axis w lc)))
  obtain ⟨_,kr,_⟩ := am_total w (ad_axis w ku) r
  have k0 := ((am_zero w kr).mp (hs_unique w (hs_first w tc ku kx kr) uc)).resolve_right nr
  exact ⟨(am_zero w ku).mpr (.inl k0),(am_zero w kx).mpr (.inl k0)⟩


theorem hs_frame_compare (w : rw_marked Q e o f M D P) (frame : hs_frame Q e o sign A B C)
    (ua : hs_form Q e o sign U A i) (va : hs_form Q e o sign V A i)
    (ub : hs_form Q e o sign U B j) (vb : hs_form Q e o sign V B j)
    (uc : hs_form Q e o sign U C k) (vc : hs_form Q e o sign V C k) :
    SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2 := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨a,da⟩ := g.reversible.onto V.1 U.1
  obtain ⟨x,dx⟩ := g.reversible.onto V.2 U.2
  have van := hs_frame_zero w frame (U := (a,x))
    (hs_minus_left w ua va da dx (zero i).2) (hs_minus_left w ub vb da dx (zero j).2)
    (hs_minus_left w uc vc da dx (zero k).2)
  exact ⟨g.single ((ag_rows w am_refl van.1 am_refl).mp da) (zero V.1).2,
    g.single ((ag_rows w am_refl van.2 am_refl).mp dx) (zero V.2).2⟩


/-- Evaluation on the three coordinate vectors recovers a, ε b, ε c. -/
theorem hs_basis_read (w : rw_marked Q e o f M D P) (sign : Bool)
    (ax : hp_coords Q e o f (a,b,c) x) (bj : hs_sign Q o sign b j)
    (ck : hs_sign Q o sign c k) :
    hs_form Q e o sign (a,x) (e,o) a ∧ hs_form Q e o sign (a,x) (o,e) j ∧
    hs_form Q e o sign (a,x) (o,f) k := by
  obtain ⟨ha,_,cf,sum⟩ := ax
  obtain ⟨xe,xf⟩ := ap_coordinates w sum cf ha.2.1
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have zz : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  exact ⟨⟨e,a,o,o,am_star_one,am_one_right w ha.1,ap_null w (ra_origin w) x,zz,(zero a).2⟩,
    ⟨o,o,b,j,am_star_zero,am_zero_right w ha.1,xe,bj,(zero j).1⟩,
    ⟨o,o,c,k,am_star_zero,am_zero_right w ha.1,xf,ck,(zero k).1⟩⟩


theorem hs_basis_frame (w : rw_marked Q e o f M D P) (sign : Bool) :
    hs_frame Q e o sign (e,o) (o,e) (o,f) := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have zz : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  obtain ⟨n,en⟩ := hs_sign_total w sign e
  have nn : ¬ SameRow Q n o := fun h => am_one_live w ((hs_sign_zero w en).mp h)
  have ax : hp_coords Q e o f (e,o,o) o :=
    ⟨⟨am_unit,am_null w,am_null w⟩,o,am_zero_left,(zero o).1⟩
  have by' : hp_coords Q e o f (o,e,o) e :=
    ⟨⟨am_null w,am_unit,am_null w⟩,o,am_zero_left,(zero e).2⟩
  have cz : hp_coords Q e o f (o,o,e) f :=
    ⟨⟨am_null w,am_null w,am_unit⟩,f,am_one_left,(zero f).1⟩
  obtain ⟨aa,ab,ac⟩ := hs_basis_read w sign ax zz zz
  obtain ⟨_,bb,bc⟩ := hs_basis_read w sign by' en zz
  have cc := (hs_basis_read w sign cz zz en).2.2
  exact ⟨fun h => am_one_live w (hs_unique w aa h),fun h => nn (hs_unique w bb h),
    fun h => nn (hs_unique w cc h),ab,ac,bc⟩


/-- Every triple of scalar rows occurs as the three readings with the
    coordinate vectors on the left, by the adjoint identity. -/
theorem hs_basis_solve (w : rw_marked Q e o f M D P) (sign : Bool)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k) :
    ∃ A : X × X, Aligned Q e A.1 ∧ hs_form Q e o sign (e,o) A i ∧
      hs_form Q e o sign (o,e) A j ∧ hs_form Q e o sign (o,f) A k := by
  obtain ⟨a,_,ia,_⟩ := am_star_total w ri
  obtain ⟨m,_,jm,_⟩ := am_star_total w rj
  obtain ⟨n,_,kn,_⟩ := am_star_total w rk
  obtain ⟨b,mb⟩ := hs_sign_total w sign m
  obtain ⟨c,nc⟩ := hs_sign_total w sign n
  have axes : hp_axes Q e (a,b,c) := ⟨am_star_axis w (am_star_rev w ia),
    hs_sign_axis w (am_star_axis w (am_star_rev w jm)) mb,
    hs_sign_axis w (am_star_axis w (am_star_rev w kn)) nc⟩
  obtain ⟨x,ax⟩ := hp_coords_total w axes
  obtain ⟨ai,aj,ak⟩ := hs_basis_read w sign ax (hs_reverse_sign w mb) (hs_reverse_sign w nc)
  exact ⟨(a,x),axes.1,hs_swap w ai (am_star_rev w ia),hs_swap w aj (am_star_rev w jm),
    hs_swap w ak (am_star_rev w kn)⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Every legal input participates. No choice of a function on labels. -/
def hs_defined (Q : X → X → Prop) (e : X) (R : (X × X) → (X × X) → Prop) :=
  ∀ A : X × X, Aligned Q e A.1 → ∃ U, R A U


/-- Allow another name for either of the two output rows. -/
def hs_close (Q : X → X → Prop) (R : (X × X) → (X × X) → Prop) (A U : X × X) :=
  ∃ V, R A V ∧ SameRow Q V.1 U.1 ∧ SameRow Q V.2 U.2


theorem hs_include (h : R A U) : hs_close Q R A U := ⟨U,h,am_refl,am_refl⟩


theorem hs_move (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r)
    (ac : SameRow Q a c) (xu : SameRow Q x u) (bd : SameRow Q b d) (yv : SameRow Q y v) :
    hs_pair Q e o sign c u d v r := by
  obtain ⟨i,j,k,t,bi,ai,xy,kt,jt⟩ := h
  exact ⟨i,j,k,t,am_star_move w bi bd am_refl,am_move w ai ac am_refl am_refl,
    ap_compat w xy xu yv am_refl,kt,jt⟩


theorem hs_close_law (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R) :
    hs_reversal Q e o sign (hs_close Q R) := by
  rintro A B U V ⟨_,au,h,i⟩ ⟨_,bv,j,k⟩ r
  exact (law au bv r).trans ⟨fun g => hs_move w g j k h i,
    fun g => hs_move w g (am_rev j) (am_rev k) (am_rev h) (am_rev i)⟩


theorem hs_frame_image (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (frame : hs_frame Q e o sign A B C) (au : R A U) (bv : R B V) (cw : R C W) :
    hs_frame Q e o sign U V W := by
  obtain ⟨na,nb,nc,ab,ac,bc⟩ := frame
  exact ⟨fun g => na ((law au au o).mpr g),fun g => nb ((law bv bv o).mpr g),
    fun g => nc ((law cw cw o).mpr g),hs_swap w ((law au bv o).mp ab) am_star_zero,
    hs_swap w ((law au cw o).mp ac) am_star_zero,hs_swap w ((law bv cw o).mp bc) am_star_zero⟩


/-- Three images suffice to reconstruct a preimage on rows. Totality is
    used once more at the reconstructed input. -/
theorem hs_cover (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (all : hs_defined Q e R) : hs_onto Q e (hs_close Q R) := by
  obtain ⟨U,au⟩ := all (e,o) am_unit
  obtain ⟨V,bv⟩ := all (o,e) (am_null w)
  obtain ⟨W,cw⟩ := all (o,f) (am_null w)
  have frame := hs_frame_image w law (hs_basis_frame w sign) au bv cw
  intro T rt
  obtain ⟨i,tu⟩ := hs_total w sign rt (hs_image_axis w law au am_unit) T.2 U.2
  obtain ⟨j,tv⟩ := hs_total w sign rt (hs_image_axis w law bv (am_null w)) T.2 V.2
  obtain ⟨k,tw⟩ := hs_total w sign rt (hs_image_axis w law cw (am_null w)) T.2 W.2
  obtain ⟨A,ra,ai,aj,ak⟩ := hs_basis_solve w sign (hs_axis w tu) (hs_axis w tv) (hs_axis w tw)
  obtain ⟨Z,az⟩ := all A ra
  exact ⟨A,ra,Z,az,hs_frame_compare w frame (U := Z) (V := T)
    ((law au az i).mp ai) tu ((law bv az j).mp aj) tv ((law cw az k).mp ak) tw⟩


/-- Row equality is both preserved and reflected. In particular the
    result is single valued on rows even for a many-valued relation. -/
theorem hs_row_iff (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (all : hs_defined Q e R) (ra : Aligned Q e A.1) (rb : Aligned Q e B.1)
    (au : R A U) (bv : R B V) :
    SameRow Q A.1 B.1 ∧ SameRow Q A.2 B.2 ↔ SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2 := by
  constructor
  · rintro ⟨ab,xy⟩
    apply hs_compare w sign (U := U) (V := V) (hs_image_axis w law au ra) (hs_image_axis w law bv rb)
    intro T rt
    obtain ⟨C,rc,ct⟩ := hs_cover w law all T rt
    obtain ⟨r,ac⟩ := hs_total w sign ra rc A.2 C.2
    have closedLaw : hs_reversal Q e o sign (hs_close Q R) := hs_close_law w law
    exact ⟨r,(closedLaw (hs_include au) ct r).mp ac,
      (closedLaw (hs_include bv) ct r).mp (hs_move w ac ab xy am_refl am_refl)⟩
  rintro ⟨uv,pq⟩
  apply hs_compare w sign (U := A) (V := B) ra rb
  intro C rc
  obtain ⟨T,ct⟩ := all C rc
  obtain ⟨r,ca⟩ := hs_total w sign rc ra C.2 A.2
  exact ⟨r,ca,(law ct bv r).mpr (hs_move w ((law ct au r).mp ca) uv pq am_refl am_refl)⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

def hs_preserves (Q : X → X → Prop) (e o : X) (sign : Bool)
    (R : (X × X) → (X × X) → Prop) :=
  ∀ {A B U V}, R A U → R B V → ∀ r, hs_form Q e o sign A B r ↔ hs_form Q e o sign U V r


/-- For a total action, row bijectivity, addition and scalar transport.
    J is the adjoint for reversal and row agreement for preservation. -/
def hs_rigid (Q : X → X → Prop) (e o : X) (R : (X × X) → (X × X) → Prop)
    (J : X → X → Prop) :=
  hs_onto Q e (hs_close Q R) ∧
  (∀ A B U V : X × X, Aligned Q e A.1 → Aligned Q e B.1 → R A U → R B V →
    (SameRow Q A.1 B.1 ∧ SameRow Q A.2 B.2 ↔ SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2)) ∧
  (∀ A B C U V W : X × X, Aligned Q e A.1 → Aligned Q e B.1 → R A U → R B V → R C W →
    IntrinsicSum Q A.1 B.1 C.1 → IntrinsicSum Q A.2 B.2 C.2 →
    IntrinsicSum Q U.1 V.1 W.1 ∧ IntrinsicSum Q U.2 V.2 W.2) ∧
  (∀ A B U V : X × X, ∀ l m, Aligned Q e A.1 → R A U → R B V →
    J l m → hs_smul Q e o l A B → hs_smul Q e o m U V)


theorem hs_reversing_rigid (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (all : hs_defined Q e R) : hs_rigid Q e o R (am_star Q e o) := by
  have cover := hs_cover w law all
  have closedLaw : hs_reversal Q e o sign (hs_close Q R) := hs_close_law w law
  refine ⟨cover,fun _ _ _ _ => hs_row_iff w law all,?_,?_⟩
  · intro A B C U V W ra rb au bv cw ab xy
    exact hs_force_sum w closedLaw cover ra rb (hs_include au) (hs_include bv) (hs_include cw) ab xy
  intro A B U V l m ra au bv lm la
  exact hs_force_scale w closedLaw cover ra (hs_include au) (hs_include bv) lm la


/-- Compose on the input side with the recovered mirror. Both factors
    reverse the pairing, so the two conjugations on a scalar cancel. -/
theorem hs_preserving_rigid (w : rw_marked Q e o f M D P) (law : hs_preserves Q e o sign R)
    (all : hs_defined Q e R) : hs_rigid Q e o R (SameRow Q) := by
  let S := fun A U : X × X => ∃ B, hs_mirror Q e o f A B ∧ R B U
  have mir : hs_reversal Q e o sign (hs_mirror Q e o f) := hs_mirror_law w sign
  have total : hs_defined Q e (hs_mirror Q e o f) := fun A => hs_mirror_total w (A := A)
  have rev : hs_reversal Q e o sign S := by
    rintro A B U V ⟨_,ac,cu⟩ ⟨_,bd,dv⟩ r
    exact (mir ac bd r).trans (law dv cu r)
  have full : hs_defined Q e S := by
    intro A ra
    obtain ⟨B,ab⟩ := total A ra
    obtain ⟨U,bu⟩ := all B (hs_image_axis w mir ab ra)
    exact ⟨U,B,ab,bu⟩
  obtain ⟨cover,rows,add,mul⟩ := hs_reversing_rigid w rev full
  have link {A B U : X × X} (ab : hs_mirror Q e o f A B) (au : R A U) : S B U :=
    ⟨A,hs_mirror_back w ab,au⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro U ru
    obtain ⟨A,ra,V,⟨B,ab,bv⟩,eq⟩ := cover U ru
    exact ⟨B,hs_image_axis w mir ab ra,V,bv,eq⟩
  · intro A B U V ra rb au bv
    obtain ⟨F,af⟩ := total A ra
    obtain ⟨G,bg⟩ := total B rb
    exact (hs_row_iff w mir total ra rb af bg).trans
      (rows F G U V (hs_image_axis w mir af ra) (hs_image_axis w mir bg rb) (link af au) (link bg bv))
  · intro A B C U V W ra rb au bv cw ab xy
    obtain ⟨F,af⟩ := total A ra
    obtain ⟨G,bg⟩ := total B rb
    obtain ⟨T,ct⟩ := total C (an_sum_axis w ra rb ab)
    obtain ⟨fg,pq⟩ := hs_force_sum w mir (hs_mirror_onto w) ra rb af bg ct ab xy
    exact add F G T U V W (hs_image_axis w mir af ra) (hs_image_axis w mir bg rb)
      (link af au) (link bg bv) (link ct cw) fg pq
  intro A B U V l m ra au bv lm la
  obtain ⟨F,af⟩ := total A ra
  obtain ⟨G,bg⟩ := total B (am_closed w la.1 ra)
  obtain ⟨k,_,lk,_⟩ := am_star_total w (ad_axis w la.1)
  have kf := hs_force_scale w mir (hs_mirror_onto w) ra af bg lk la
  exact mul F G U V k m (hs_image_axis w mir af ra) (link af au) (link bg bv)
    (am_star_move w (am_star_rev w lk) am_refl lm) kf

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Transport the same ordered cells, keeping the original witnesses
    for cubing and reciprocal, even at zero. -/
theorem hp_ordered_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : ∀ sign, hs_preserves Q e o sign R) (xu : R (e,x) (e,u)) (yv : R (e,y) (e,v)) :
    (rball Q e o x ↔ rball Q e o u) ∧
    (∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z) := by
  obtain ⟨i,xx⟩ := hs_total w false am_unit am_unit x x
  have uu := (law false xu xu i).mp xx
  refine ⟨(hs_ball w xx).trans (hs_ball w uu).symm,?_,?_⟩
  · intro z
    refine ((first x y z).trans (hs_compact w)).trans
      (Iff.trans ?_ ((first u v z).trans (hs_compact w)).symm)
    exact ⟨fun ⟨r,h,g⟩ => ⟨r,(law true xu yv r).mp h,g⟩,
      fun ⟨r,h,g⟩ => ⟨r,(law true xu yv r).mpr h,g⟩⟩
  intro z
  refine ((second x y z).trans (hs_partner w)).trans
    (Iff.trans ?_ ((second u v z).trans (hs_partner w)).symm)
  exact ⟨fun ⟨r,t,h,g⟩ => ⟨r,t,(law false xu yv r).mp h,g⟩,
    fun ⟨r,t,h,g⟩ => ⟨r,t,(law false xu yv r).mpr h,g⟩⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- The four response tests leave one self-adjoint scalar. Move
    the scalar from the coefficient of the displacement to its first
    label. This includes the identically zero coefficient. -/
theorem hs_response_scale (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z) :
    ∃ r, am_star Q e o r r ∧ ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t := by
  obtain ⟨r,rr,scale⟩ := rpb_scalar w p
  refine ⟨r,rr,?_⟩
  intro x u y v t rx m
  obtain ⟨i,b,coef,ix,vb⟩ := rpb_include w p m
  obtain ⟨a,vy,_⟩ := ap_total w v y
  obtain ⟨_,au,_⟩ := am_total w vy.1 u
  have eq := am_assoc w (scale coef vy) rx ix au
  exact ⟨a,b,vy,am_move w au am_refl am_refl (am_rev eq),vb⟩


/-- Local comparison against the canonical displacement suffices.
    No global inverse of the label scaling is needed. -/
theorem hs_scaled_action (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) :
    rf_action Q Z x y v z ↔ rf_action Q (rmv Q e o) u y v z := by
  constructor
  · rintro ⟨t,vt,read⟩
    refine ⟨t,move rx vt,?_⟩
    intro k i j ti kj
    obtain ⟨a,ta⟩ := p.1 x y t
    obtain ⟨b,kb⟩ := p.1 x y k
    have ai := rmv_unique w (move rx ta) ti
    have bj := rmv_unique w (move rx kb) kj
    intro B test h
    have s := (read ta kb) B test h
    have s' := test.1 a b i (fun _ _ g _ => ai g) s
    exact test.2.1 i b j (fun _ _ g _ => bj g) s'
  rintro ⟨t,vt,read⟩
  obtain ⟨a,va⟩ := p.1 x y v
  have at' := rmv_unique w (move rx va) vt
  refine ⟨a,va,?_⟩
  intro k i j ai kj
  exact read (rmv_change w (move rx ai) am_refl am_refl at' am_refl) (move rx kj)


theorem hs_scaled_read (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) :
    rf_reproduce Q (rf_action Q Z x y) v z ↔
      rf_reproduce Q (rf_action Q (rmv Q e o) u y) v z := by
  constructor
  · intro read k i j vi kj
    exact read ((hs_scaled_action w p move rx).mpr vi) ((hs_scaled_action w p move rx).mpr kj)
  intro read k i j vi kj
  exact read ((hs_scaled_action w p move rx).mp vi) ((hs_scaled_action w p move rx).mp kj)


theorem hs_scaled_value (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) :
    rf_value Q Z e x y z ↔ ac_compact Q e o u y z :=
  (hs_scaled_read w p move rx).trans (raq_compact w (raq_canonical w))


theorem hs_scaled_inverse (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) (c : ac_compact Q e o u y a) :
    rf_inverse Q (rf_action Q Z x y) e z ↔ ac_recip Q e o a z := by
  refine Iff.trans ?_ (raq_inverse w (raq_canonical w) c)
  constructor
  · rintro (⟨blank,read⟩|read)
    · exact .inl ⟨blank,(hs_scaled_read w p move rx).mp read⟩
    exact .inr ((hs_scaled_read w p move rx).mp read)
  rintro (⟨blank,read⟩|read)
  · exact .inl ⟨blank,(hs_scaled_read w p move rx).mpr read⟩
  exact .inr ((hs_scaled_read w p move rx).mpr read)

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- A cycle determines the opposite of the scaled point. Cancellation
    of the coefficient would lose the stationary case. -/
theorem hs_cycle_scaled (w : rw_marked Q e o f M D P)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) (rt : am_mul Q e o r t v)
    (c : rf_cycle Q Z x t) : IntrinsicSum Q u v o := by
  obtain ⟨k,i,a,b,ik,ak,ia,ab,bi⟩ := c
  exact (raq_back w ik ak (move rx ia) (move rt ab)).mp bi


theorem hs_scaled_opposite (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) (xt : IntrinsicSum Q x t o) :
    rf_inverse Q (rf_action Q Z t y) e z ↔ ac_partner Q e o u y z := by
  have ra := ad_axis w rx
  obtain ⟨v,rt,_⟩ := am_total w ra t
  have uv := ag_distrib w xt rx rt (am_zero_right w ra)
  obtain ⟨_,c,_⟩ := (ac_total w v y).1
  exact (hs_scaled_inverse w p move rt c).trans (ac_dual_iff w uv c).symm


theorem hs_scaled_partner (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) :
    rf_partner Q Z e x y z ↔ ac_partner Q e o u y z := by
  constructor
  · rintro ⟨t,cyc,h⟩
    obtain ⟨v,rt,_⟩ := am_total w (ad_axis w rx) t
    have uv := hs_cycle_scaled w move rx rt cyc
    obtain ⟨_,c,_⟩ := (ac_total w v y).1
    exact (ac_dual_iff w uv c).mpr ((hs_scaled_inverse w p move rt c).mp h)
  intro h
  obtain ⟨t,xt,_⟩ := (an_group w).inverse x
  exact ⟨t,rax_cycle w p xt,(hs_scaled_opposite w p move rx xt).mpr h⟩


/-- The reverse channel can use an additive opposite with no cycle
    predicate. This equivalence precedes the proof of unit scale. -/
theorem hs_opposite_read (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z) :
    rf_partner Q Z e x y z ↔ ∃ t, IntrinsicSum Q x t o ∧ rf_inverse Q (rf_action Q Z t y) e z := by
  obtain ⟨_,rr,move⟩ := hs_response_scale w p
  obtain ⟨_,rx,_⟩ := am_total w (am_star_axis w rr) x
  constructor
  · intro h
    obtain ⟨t,xt,_⟩ := (an_group w).inverse x
    exact ⟨t,xt,(hs_scaled_opposite w p move rx xt).mpr ((hs_scaled_partner w p move rx).mp h)⟩
  rintro ⟨t,xt,h⟩
  exact ⟨t,rax_cycle w p xt,h⟩


/-- One readout, selected by contact at the unit. The opposite is
    computed by the intrinsic sum. There is no coefficient condition,
    cycle clause, other table, or prescribed power in this test. -/
def hs_channel (Q : X → X → Prop) (e o : X) (Z : X → X → X → X → Prop)
    (K : X → X → X → Prop) :=
  (¬ Q e e ∧ ∀ x y z, K x y z ↔ rf_value Q Z e x y z) ∨
  (Q e e ∧ ∀ x y z, K x y z ↔ ∃ t, IntrinsicSum Q x t o ∧ rf_inverse Q (rf_action Q Z t y) e z)


theorem hs_channel_raw (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z) :
    hs_channel Q e o Z K ↔
      (¬ Q e e ∧ ∀ x y z, K x y z ↔ rf_value Q Z e x y z) ∨
      (Q e e ∧ ∀ x y z, K x y z ↔ rf_partner Q Z e x y z) := by
  constructor
  · rintro (k|⟨on,h⟩)
    · exact .inl k
    exact .inr ⟨on,fun x y z => (h x y z).trans (hs_opposite_read w p).symm⟩
  rintro (k|⟨on,h⟩)
  · exact .inl k
  exact .inr ⟨on,fun x y z => (h x y z).trans (hs_opposite_read w p)⟩


theorem hs_channel_output (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rx : am_mul Q e o r x u) :
    (¬ Q e e ∧ ∀ y z, K x y z ↔ ac_compact Q e o u y z) ∨
    (Q e e ∧ ∀ y z, K x y z ↔ ac_partner Q e o u y z) := by
  rcases (hs_channel_raw w p).mp h with ⟨off,k⟩|⟨on,l⟩
  · exact .inl ⟨off,fun y z => (k x y z).trans (hs_scaled_value w p move rx)⟩
  exact .inr ⟨on,fun y z => (l x y z).trans (hs_scaled_partner w p move rx)⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- Read one table consistently in either direction. The direction is
    shared by all entries. Nothing tests for contact at the unit. -/
def hs_either (Q : X → X → Prop) (e o : X) (Z : X → X → X → X → Prop)
    (K : X → X → X → Prop) :=
  (∀ x y z, K x y z ↔ rf_value Q Z e x y z) ∨
  (∀ x y z, K x y z ↔ ∃ t, IntrinsicSum Q x t o ∧ rf_inverse Q (rf_action Q Z t y) e z)


theorem hs_forget_direction (h : hs_channel Q e o Z K) : hs_either Q e o Z K :=
  h.imp And.right And.right

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- No choice of direction is needed to get an output at every cell. -/
theorem hs_either_total (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_either Q e o Z K) (x y : X) : ∃ z, K x y z := by
  obtain ⟨_,rr,move⟩ := hs_response_scale w p
  obtain ⟨u,rx,_⟩ := am_total w (am_star_axis w rr) x
  rcases h with k|l
  · obtain ⟨z,c,_⟩ := (ac_total w u y).1
    exact ⟨z,(k x y z).mpr ((hs_scaled_value w p move rx).mpr c)⟩
  obtain ⟨z,c,_⟩ := (ac_total w u y).2
  exact ⟨z,(l x y z).mpr ((hs_opposite_read w p).mp ((hs_scaled_partner w p move rx).mpr c))⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- The loop test selects which zero output detects the incoming
    contact. Every returned name of that output has the same test. -/
theorem hs_scaled_zero (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rx : am_mul Q e o r x u) :
    (K x y o ↔ Q u y) ∧ ∀ z, K x y z → (SameRow Q z o ↔ Q u y) := by
  rcases hs_channel_output w p move h rx with ⟨off,k⟩|⟨on,l⟩
  · exact ⟨(k y o).trans (((ac_vanish w).2 off).1 u y),
      fun z v => (ac_compact_zero w ((k y z).mp v)).2 off⟩
  exact ⟨(l y o).trans (((ac_vanish w).1 on).1 u y),
    fun z v => (ac_partner_zero w ((l y z).mp v)).1 on⟩


/-- A constant row occurs exactly when its scaled index vanishes.
    Testing at the blank column rules out a constant zero output. -/
theorem hs_scaled_constant (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rx : am_mul Q e o r x u) :
    ((∃ i, ConstantRow K x i) → SameRow Q u o) ∧
    (SameRow Q u o → ConstantRow K x e) := by
  constructor
  · rintro ⟨i,c⟩
    have nz : ¬ SameRow Q i o := fun io =>
      ra_origin w u (w.1 _ _ (((hs_scaled_zero w p move h rx).2 i (c o)).mp io))
    apply (am_is_zero w).mp
    intro y uy
    exact nz (((hs_scaled_zero w p move h rx).2 i (c y)).mpr uy)
  intro uo y
  have ro := am_move w rx am_refl am_refl uo
  rcases hs_channel_output w p move h ro with ⟨_,k⟩|⟨_,l⟩
  · exact (k y e).mpr (ac_unit w (ap_zero w y)).1
  exact (l y e).mpr (ac_unit w (ap_zero w y)).2


theorem hs_scaled_edge (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rx : am_mul Q e o r x u) :
    KernelEdges K x y ↔ SameRow Q r o ∨ Q u y := by
  constructor
  · rintro ⟨z,i,xy,c⟩
    obtain ⟨t,rz,_⟩ := am_total w (ad_axis w rx) z
    have to' := (hs_scaled_constant w p move h rz).1 ⟨i,c⟩
    exact ((am_zero w rz).mp to').imp id ((hs_scaled_zero w p move h rx).2 z xy).mp
  rintro (ro|uy)
  · have zero (t : X) : ConstantRow K t e :=
      (hs_scaled_constant w p move h (x := t) (u := o) (.inl ⟨ro,am_refl⟩)).2 am_refl
    exact ⟨e,e,zero x y,zero e⟩
  exact ⟨o,e,(hs_scaled_zero w p move h rx).1.mpr uy,
    (hs_scaled_constant w p move h (am_zero_right w (ad_axis w rx))).2 am_refl⟩


/-- Exact description of the decoded incidence before calibration.
    The alternate order of the two table indices gives the same test
    because the coefficient is self-adjoint. -/
theorem hs_scaled_links (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rr : am_star Q e o r r) (rx : am_mul Q e o r x u) :
    Links K x y ↔ SameRow Q r o ∨ Q u y := by
  constructor
  · rintro (xy|yx)
    · exact (hs_scaled_edge w p move h rx).mp xy
    obtain ⟨v,ry,_⟩ := am_total w (ad_axis w rx) y
    have swap : Q v x → Q u y := fun vx => (am_adjoint w rr rx ry).mpr (w.1 _ _ vx)
    exact ((hs_scaled_edge w p move h ry).mp yx).imp id swap
  exact fun s => .inl ((hs_scaled_edge w p move h rx).mpr s)


/-- Testing one incident pair at the unit and one missing origin
    contact suffices to fix the coefficient. -/
theorem hs_two_contacts (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rr : am_star Q e o r r)
    (ek : Q e k) (keep : Links K e k) (blank : ¬ Links K o e) : SameRow Q r e := by
  have ra := am_star_axis w rr
  have nz : ¬ SameRow Q r o := fun ro =>
    blank ((hs_scaled_links w p move h rr (am_zero_right w ra)).mpr (.inl ro))
  have rk := ((hs_scaled_links w p move h rr (am_one_right w ra)).mp keep).resolve_left nz
  exact (ac_level w ra am_unit ek).mpr rk


theorem hs_scale_exact (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rr : am_star Q e o r r) :
    Equivalent Q (Links K) ↔ SameRow Q r e := by
  constructor
  · intro d
    obtain ⟨k,ke⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
    have ek := w.1 _ _ ke
    exact hs_two_contacts w p move h rr ek ((d e k).mp ek)
      (fun hit => ra_origin w e ((d o e).mpr hit))
  intro re x y
  have rx : am_mul Q e o r x x := am_move w am_one_left (am_rev re) am_refl am_refl
  have nz : ¬ SameRow Q r o := fun ro => am_one_live w (am_trans (am_rev re) ro)
  exact Iff.trans ⟨Or.inr,fun a => a.resolve_left nz⟩ (hs_scaled_links w p move h rr rx).symm

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- The response passes the original admissibility test exactly when
    the one output reproduces the incidence. The reverse direction
    works for every origin representative. -/
theorem hs_response_admission (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) :
    Equivalent Q (Links K) ↔ rax_admits Q e Z := by
  constructor
  · intro d
    obtain ⟨r,rr,move⟩ := hs_response_scale w p
    have re := (hs_scale_exact w p move h rr).mp d
    apply (rax_admission w).mpr
    exact ⟨p.1,fun z => move (am_move w am_one_left (am_rev re) am_refl am_refl) z⟩
  intro rule
  have g := (rax_admission w).mp rule
  have move : ∀ {x u y v t}, am_mul Q e o e x u → Z x y v t → rmv Q e o u y v t := by
    intro x u y v t xu z
    have eq := am_congr w am_one_left xu am_refl am_refl
    exact rmv_change w (g.2 z) eq am_refl am_refl am_refl
  exact (hs_scale_exact w p move h am_star_one).mpr am_refl

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- The output that was never tested can be read on exactly the same
    response. Recover the original admission and both output clauses. -/
theorem hs_read_both (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) (d : Equivalent Q (Links K)) :
    rax_admits Q e Z ∧
    ((¬ Q e e ∧ (∀ x y z, K x y z ↔ rf_value Q Z e x y z) ∧
      (∀ x y z, hs_mate K x y z ↔ rf_partner Q Z e x y z)) ∨
     (Q e e ∧ (∀ x y z, hs_mate K x y z ↔ rf_value Q Z e x y z) ∧
      (∀ x y z, K x y z ↔ rf_partner Q Z e x y z))) := by
  have a := (hs_response_admission w p h).mp d
  refine ⟨a,?_⟩
  rcases (hs_channel_raw w p).mp h with ⟨off,k⟩|⟨on,l⟩
  · have s : rax_solution Q e K (rf_partner Q Z e) :=
      rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,Z,a,k,fun _ _ _ => Iff.rfl⟩
    exact .inl ⟨off,k,(hs_mates s).1⟩
  have s : rax_solution Q e (rf_value Q Z e) K :=
    rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,Z,a,fun _ _ _ => Iff.rfl,l⟩
  exact .inr ⟨on,(hs_mates s).2,l⟩


theorem hs_full_observation (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) (d : Equivalent Q (Links K)) :
    (¬ Q e e ∧ Concise.ContactInput.observe Q e K (hs_mate K)) ∨
    (Q e e ∧ Concise.ContactInput.observe Q e (hs_mate K) K) := by
  obtain ⟨a,r⟩ := hs_read_both w p h d
  rcases r with ⟨off,k,l⟩|⟨on,k,l⟩
  · exact .inl ⟨off,(rax_literal w).mpr ⟨Z,a,k,l⟩⟩
  exact .inr ⟨on,(rax_literal w).mpr ⟨Z,a,k,l⟩⟩


/-- Existence of a local response at any recovered unit. Only the
    selected output is inspected in the conclusion. -/
theorem hs_face_channel (h : hs_face K) (u : hs_unit K e) :
    ∃ o f M D P Z, rw_marked (Links K) e o f M D P ∧
      rpb_test (Links K) o Z ∧ hs_channel (Links K) e o Z K := by
  rcases hs_face_at h u with ⟨off,s⟩|⟨on,s⟩
  · obtain ⟨⟨o,f,M,D,P,w⟩,Z,a,k,_⟩ := rax_recover.mp s
    exact ⟨o,f,M,D,P,Z,w,(a o (ra_origin w)).1,.inl ⟨off,k⟩⟩
  obtain ⟨⟨o,f,M,D,P,w⟩,Z,a,_,l⟩ := rax_recover.mp s
  have p := (a o (ra_origin w)).1
  exact ⟨o,f,M,D,P,Z,w,p,(hs_channel_raw w p).mpr (.inr ⟨on,l⟩)⟩


/-- Starting with the incidence decoded from the very table being
    tested makes the contact equivalence reflexive. No calibration,
    second output, or cycle is supplied on the right. -/
theorem hs_single_channel :
    hs_face K ↔ ∃ e o f M D P Z, rw_marked (Links K) e o f M D P ∧
      rpb_test (Links K) o Z ∧ hs_channel (Links K) e o Z K := by
  constructor
  · intro h
    obtain ⟨e,u⟩ := hs_face_unit h
    exact ⟨e,hs_face_channel h u⟩
  rintro ⟨e,o,f,M,D,P,Z,w,p,h⟩
  refine ⟨e,⟨o,f,M,D,P,w⟩,?_⟩
  rcases hs_full_observation w p h (fun _ _ => Iff.rfl) with ⟨_,k⟩|⟨_,l⟩
  · exact .inl k
  exact .inr l

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- Every diagonal comparison under either readout fixes its squared
    norm. A pole is included by the uniqueness of extended reciprocal. -/
theorem hs_single_diagonal (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (hit : ∃ z, K x x z ∧ K u u z) (xx : ap_value Q e o x x a) :
    ap_value Q e o u u a := by
  obtain ⟨z,h,g⟩ := hit
  rcases face with k|l
  · obtain ⟨b,v,s⟩ := (k x x z).mp h
    obtain ⟨c,t,q⟩ := (k u u z).mp g
    have cb := hs_fixed_shift w (aq_star w t t) (aq_star w v v) q s
    exact ap_compat w t am_refl am_refl (am_trans cb (ap_unique w v xx))
  obtain ⟨b,i,r,v,bi,s,rz⟩ := (l x x z).mp h
  obtain ⟨c,j,_,t,cj,q,pz⟩ := (l u u z).mp g
  have pr := ac_recip_unique w (hs_inverse_flip w pz) (hs_inverse_flip w rz) am_refl
  have si := ro_difference w (aq_star w v v) am_star_zero bi
  have sj := ro_difference w (aq_star w t t) am_star_zero cj
  have ji := hs_fixed_shift w sj si (hs_shift_move w q am_refl pr) s
  have cb := an_unique w (an_swap w ((ag_rows w am_refl ji am_refl).mp cj)) (an_swap w bi)
  exact ap_compat w t am_refl am_refl (am_trans cb (ap_unique w v xx))


theorem hs_column_reciprocal (w : rw_marked Q e o f M D P)
    (yv : IntrinsicSum Q y v o) (g : ac_partner Q e o x v z) :
    ∃ t, ac_compact Q e o x y t ∧ ac_recip Q e o t z := by
  obtain ⟨u,xu,_⟩ := (an_group w).inverse x
  obtain ⟨t,⟨a,h,s⟩,r⟩ := (hs_opposite_cells w xu).mp g
  exact ⟨t,⟨a,hs_two_negatives w (an_swap w xu) (an_swap w yv) h,s⟩,r⟩


/-- At each column y there is a common target column p for all
    direct comparisons. With the inverse readout we use an image of
    the opposite column, then negate it. No linearity is assumed. -/
theorem hs_single_column (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (all : ∀ x, ∃ u, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z)
    (yy : ap_value Q e o y y b) :
    ∃ p, ap_value Q e o p p b ∧
      ∀ {x u}, R x u → ∃ z, ac_compact Q e o x y z ∧ ac_compact Q e o u p z := by
  have diag {i j : X} (ij : R i j) (v : ap_value Q e o i i b) :=
    hs_single_diagonal w face (hits ij ij) v
  rcases face with k|l
  · obtain ⟨p,yp⟩ := all y
    refine ⟨p,diag yp yy,?_⟩
    intro x u xu
    obtain ⟨z,h,g⟩ := hits xu yp
    exact ⟨z,(k x y z).mp h,(k u p z).mp g⟩
  obtain ⟨v,yv,_⟩ := (an_group w).inverse y
  obtain ⟨i,vi⟩ := all v
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  refine ⟨p,hs_two_negatives w ip ip (diag vi (hs_two_negatives w yv yv yy)),?_⟩
  intro x u xu
  obtain ⟨z,h,g⟩ := hits xu vi
  obtain ⟨t,xy,tz⟩ := hs_column_reciprocal w yv ((l x v z).mp h)
  obtain ⟨_,up,sz⟩ := hs_column_reciprocal w (an_swap w ip) ((l u i z).mp g)
  have st := ac_recip_unique w (hs_inverse_flip w sz) (hs_inverse_flip w tz) am_refl
  exact ⟨t,xy,(ac_move w am_refl am_refl st).1 up⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Reflection of both input points reverses the ordered cell in each
    returned table. The same output representative can be reused. -/
theorem hs_reflect_cells (w : rw_marked Q e o f M D P)
    (xu : hs_mirror Q e o f (e,x) (e,u)) (yv : hs_mirror Q e o f (e,y) (e,v)) :
    (ac_compact Q e o x y r → ac_compact Q e o v u r) ∧
    (ac_partner Q e o x y s → ac_partner Q e o v u s) := by
  constructor
  · intro h
    obtain ⟨a,ab,ar⟩ := (hs_compact w).mp h
    exact (hs_compact w).mpr ⟨a,(hs_mirror_law w true xu yv a).mp ab,ar⟩
  intro h
  obtain ⟨b,t,ab,bt,ts⟩ := (hs_partner w).mp h
  exact (hs_partner w).mpr ⟨b,t,(hs_mirror_law w false xu yv b).mp ab,bt,ts⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Choose the unit representative of the leading coordinate on both
    sides. The construction works on every affine point. -/
theorem hs_affine_mirror (w : rw_marked Q e o f M D P) (x : X) :
    ∃ u, hs_mirror Q e o f (e,x) (e,u) := by
  obtain ⟨i,j,xa⟩ := hp_resolve w am_unit x
  obtain ⟨k,rk,ik,_⟩ := am_star_total w xa.1.2.1
  obtain ⟨l,rl,jl,_⟩ := am_star_total w xa.1.2.2
  have ht : hp_axes Q e (e,k,l) := ⟨am_unit,rk,rl⟩
  obtain ⟨u,tu⟩ := hp_coords_total w ht
  exact ⟨u,i,j,k,l,xa,tu,am_star_one,ik,jl⟩


/-- Every pair measurement is preserved on its own domain. Each oriented
    comparison is carried to the cell with the two indices interchanged. -/
theorem hs_whole_mirror (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xu : hs_mirror Q e o f (e,x) (e,u)) (yv : hs_mirror Q e o f (e,y) (e,v)) :
    (∀ sign q t, hs_read Q e o sign e x e y q t ↔ hs_read Q e o sign e u e v q t) ∧
    (∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z) := by
  have forth (z : X) := hs_reflect_cells w (r := z) (s := z) xu yv
  have back (z : X) := hs_reflect_cells w (r := z) (s := z)
    (hs_mirror_back w yv) (hs_mirror_back w xu)
  exact ⟨fun sign _ _ => hs_reversed_read w (hs_mirror_law w sign) xu yv,
    fun z => (first x y z).trans (Iff.trans ⟨(forth z).1,(back z).1⟩ (first v u z).symm),
    fun z => (second x y z).trans (Iff.trans ⟨(forth z).2,(back z).2⟩ (second v u z).symm)⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

/-- Extend an action on the plane by a specified action on the
    leading row. The two uses are row agreement and adjoint. -/
def hs_extend (Q : X → X → Prop) (e : X) (J R : X → X → Prop) (A U : X × X) :=
  Aligned Q e A.1 ∧ J A.1 U.1 ∧ R A.2 U.2


theorem hs_extend_total (all : ∀ x, ∃ u, R x u)
    (scalar : ∀ a, Aligned Q e a → ∃ b, J a b) : hs_defined Q e (hs_extend Q e J R) := by
  intro A ra
  obtain ⟨b,ab⟩ := scalar A.1 ra
  obtain ⟨u,xu⟩ := all A.2
  exact ⟨(b,u),ra,ab,xu⟩


/-- A common output per face is sufficient, even if no representative
    of an output has been selected in advance. -/
theorem hs_table_pair (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → hs_match K L x y u v)
    (xu : R x u) (yv : R y v) : ap_value Q e o x y a ↔ ap_value Q e o u v a :=
  hs_whole_pair w all (by
    intro x y u v h g
    exact hs_match_tables first second (hits h g)) xu yv


theorem hs_extend_pair (w : rw_marked Q e o f M D P)
    (keep : ∀ {x y u v}, R x u → R y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o u v a)
    (sign : Bool) : hs_preserves Q e o sign (hs_extend Q e (SameRow Q) R) := by
  rintro A B U V ⟨_,au,xu⟩ ⟨_,bv,yv⟩ r
  constructor
  · rintro ⟨i,j,k,t,bi,ai,xy,kt,jt⟩
    exact ⟨i,j,k,t,am_star_move w bi bv am_refl,am_move w ai au am_refl am_refl,
      (keep xu yv k).mp xy,kt,jt⟩
  rintro ⟨i,j,k,t,bi,ai,uv,kt,jt⟩
  exact ⟨i,j,k,t,am_star_move w bi (am_rev bv) am_refl,am_move w ai (am_rev au) am_refl am_refl,
    (keep xu yv k).mpr uv,kt,jt⟩


/-- The two cubed tables test the full homogeneous forms, provided
    every plane input participates. Neither sign is supplied as a law. -/
theorem hs_table_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u) :
    (∀ {x y u v}, R x u → R y v → hs_match K L x y u v) ↔
      ∀ sign, hs_preserves Q e o sign (hs_extend Q e (SameRow Q) R) := by
  constructor
  · intro hits
    apply hs_extend_pair w
    intro x y u v xu yv a
    exact hs_table_pair w first second all hits xu yv
  intro law x y u v xu yv
  have au : hs_extend Q e (SameRow Q) R (e,x) (e,u) := ⟨am_unit,am_refl,xu⟩
  have bv : hs_extend Q e (SameRow Q) R (e,y) (e,v) := ⟨am_unit,am_refl,yv⟩
  obtain ⟨_,h,g⟩ := hp_ordered_cells w first second law au bv
  exact hs_match_of_cells w first second (fun r => (h r).mp) (fun s => (g s).mp)

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

/-- Reflection exchanges the two indices in each cell without changing
    its output. Compose on the output side to reduce a reversal to the
    order-preserving test. -/
theorem hs_table_reflect (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : hs_match K L x y v u)
    (ua : hs_mirror Q e o f (e,u) (e,a)) (vb : hs_mirror Q e o f (e,v) (e,b)) :
    hs_match K L x y a b := by
  obtain ⟨⟨r,xy,vu⟩,s,yx,uv⟩ := h
  obtain ⟨_,keep,other⟩ := hs_whole_mirror w first second vb ua
  exact ⟨⟨r,xy,(keep r).mp vu⟩,s,yx,(other s).mp uv⟩


theorem hs_mirror_after (w : rw_marked Q e o f M D P)
    (au : hs_extend Q e (am_star Q e o) R A U) :
    ∃ W, hs_mirror Q e o f U W ∧ hs_extend Q e (SameRow Q)
      (fun x y => ∃ u, R x u ∧ hs_mirror Q e o f (e,u) (e,y)) A W := by
  obtain ⟨y,uy⟩ := hs_affine_mirror w U.2
  obtain ⟨i,j,k,l,⟨hu,up⟩,⟨hy,yp⟩,_,ik,jl⟩ := uy
  have back := am_star_rev w au.2.1
  have mir : hs_mirror Q e o f U (A.1,y) :=
    ⟨i,j,k,l,⟨⟨am_star_axis w back,hu.2⟩,up⟩,⟨⟨au.1,hy.2⟩,yp⟩,back,ik,jl⟩
  exact ⟨(A.1,y),mir,au.1,am_refl,U.2,au.2.2,i,j,k,l,⟨hu,up⟩,⟨hy,yp⟩,am_star_one,ik,jl⟩


theorem hs_table_reversal (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → hs_match K L x y v u)
    (sign : Bool) : hs_reversal Q e o sign (hs_extend Q e (am_star Q e o) R) := by
  let S := fun x y => ∃ u, R x u ∧ hs_mirror Q e o f (e,u) (e,y)
  have total : ∀ x, ∃ y, S x y := by
    intro x
    obtain ⟨u,xu⟩ := all x
    obtain ⟨y,uy⟩ := hs_affine_mirror w u
    exact ⟨y,u,xu,uy⟩
  have same : ∀ {x y a b}, S x a → S y b → hs_match K L x y a b := by
    rintro x y a b ⟨_,xu,ua⟩ ⟨_,yv,vb⟩
    exact hs_table_reflect w first second (hits xu yv) ua vb
  have keep : hs_preserves Q e o sign (hs_extend Q e (SameRow Q) S) :=
    (hs_table_iff w first second total).mp same sign
  intro A B U V au bv r
  obtain ⟨W,uw,aw⟩ := hs_mirror_after w au
  obtain ⟨Z,vz,bz⟩ := hs_mirror_after w bv
  exact (keep aw bz r).trans (hs_mirror_law w sign vz uw r).symm


theorem hs_reversed_tables (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : ∀ sign, hs_reversal Q e o sign (hs_extend Q e (am_star Q e o) R))
    (xu : R x u) (yv : R y v) :
    (∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z) := by
  have au : hs_extend Q e (am_star Q e o) R (e,x) (e,u) := ⟨am_unit,am_star_one,xu⟩
  have bv : hs_extend Q e (am_star Q e o) R (e,y) (e,v) := ⟨am_unit,am_star_one,yv⟩
  constructor
  · intro z
    refine ((first x y z).trans (hs_compact w)).trans
      (Iff.trans ?_ ((first v u z).trans (hs_compact w)).symm)
    exact ⟨fun ⟨r,h,g⟩ => ⟨r,(law true au bv r).mp h,g⟩,
      fun ⟨r,h,g⟩ => ⟨r,(law true au bv r).mpr h,g⟩⟩
  intro z
  refine ((second x y z).trans (hs_partner w)).trans
    (Iff.trans ?_ ((second v u z).trans (hs_partner w)).symm)
  exact ⟨fun ⟨r,t,h,g⟩ => ⟨r,t,(law false au bv r).mp h,g⟩,
    fun ⟨r,t,h,g⟩ => ⟨r,t,(law false au bv r).mpr h,g⟩⟩


theorem hs_table_reverse_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u) :
    (∀ {x y u v}, R x u → R y v → hs_match K L x y v u) ↔
      ∀ sign, hs_reversal Q e o sign (hs_extend Q e (am_star Q e o) R) := by
  refine ⟨fun hits => hs_table_reversal w first second all hits,?_⟩
  intro law x y u v xu yv
  obtain ⟨h,g⟩ := hs_reversed_tables w first second law xu yv
  exact hs_match_of_cells w first second (fun r => (h r).mp) (fun s => (g s).mp)

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

/-- Restrict the consequences of homogeneous rigidity to points, using
    representatives with leading entry zero. Coverage is on rows. -/
theorem hs_plane_rigid (w : rw_marked Q e o f M D P)
    (all : ∀ x, ∃ u, R x u) (zero : J o o)
    (law : hs_rigid Q e o (hs_extend Q e J R) J) :
    (∀ u, ∃ x v, R x v ∧ SameRow Q v u) ∧
    (∀ x y u v, R x u → R y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
    (∀ x y z u v p, R x u → R y v → R z p → (IntrinsicSum Q x y z ↔ IntrinsicSum Q u v p)) ∧
    (∀ a b x y u v, Aligned Q e a → J a b → R x u → R y v →
      (am_mul Q e o a x y ↔ am_mul Q e o b u v)) := by
  obtain ⟨cover,rows,add,mul⟩ := law
  have g := an_group w
  have ro := am_null w
  have oo := (g.reversible.toProbeSum.zero g.origin o).1
  have lift {x u : X} (xu : R x u) : hs_extend Q e J R (o,x) (o,u) := ⟨ro,zero,xu⟩
  have eq {x y u v : X} (xu : R x u) (yv : R y v) : SameRow Q x y ↔ SameRow Q u v := by
    have h := rows _ _ _ _ ro ro (lift xu) (lift yv)
    exact ⟨fun r => (h.mp ⟨am_refl,r⟩).2,fun r => (h.mpr ⟨am_refl,r⟩).2⟩
  have sum {x y z u v p : X} (xu : R x u) (yv : R y v) (zp : R z p) (s : IntrinsicSum Q x y z) :
      IntrinsicSum Q u v p :=
    (add _ _ _ _ _ _ ro ro (lift xu) (lift yv) (lift zp) oo s).2
  have scale {a b x y u v : X} (ab : J a b) (xu : R x u) (yv : R y v) (m : am_mul Q e o a x y) :
      am_mul Q e o b u v :=
    (mul _ _ _ _ a b ro (lift xu) (lift yv) ab ⟨am_zero_right w (ad_axis w m),m⟩).2
  refine ⟨?_,fun _ _ _ _ => eq,?_,?_⟩
  · intro u
    obtain ⟨A,_,V,h,_,vu⟩ := cover (o,u) ro
    exact ⟨A.2,V.2,h.2.2,vu⟩
  · intro x y z u v p xu yv zp
    refine ⟨sum xu yv zp,?_⟩
    intro uv
    obtain ⟨t,xy⟩ := g.reversible.toProbeSum.total x y
    obtain ⟨r,tr⟩ := all t
    have tz := (eq tr zp).mpr (g.single (sum xu yv tr xy) uv)
    exact (ag_rows w am_refl am_refl tz).mp xy
  intro a b x y u v ra ab xu yv
  refine ⟨scale ab xu yv,?_⟩
  intro bu
  obtain ⟨t,ax,_⟩ := am_total w ra x
  obtain ⟨r,tr⟩ := all t
  have ty := (eq tr yv).mpr (am_congr w (scale ab xu tr ax) bu am_refl am_refl)
  exact am_move w ax am_refl am_refl ty


theorem hs_extend_defined (w : rw_marked Q e o f M D P) (all : ∀ x, ∃ u, R x u) :
    hs_defined Q e (hs_extend Q e (SameRow Q) R) ∧
    hs_defined Q e (hs_extend Q e (am_star Q e o) R) := by
  refine ⟨hs_extend_total all (fun a _ => ⟨a,am_refl⟩),hs_extend_total all ?_⟩
  intro a ra
  obtain ⟨b,_,ab,_⟩ := am_star_total w ra
  exact ⟨b,ab⟩


/-- No linearity, homogeneity, injectivity or surjectivity is a premise
    of either implication. The leading row is fixed or conjugated. -/
theorem hs_table_rigid (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u) :
    ((∀ {x y u v}, R x u → R y v → hs_match K L x y u v) →
      hs_rigid Q e o (hs_extend Q e (SameRow Q) R) (SameRow Q)) ∧
    ((∀ {x y u v}, R x u → R y v → hs_match K L x y v u) →
      hs_rigid Q e o (hs_extend Q e (am_star Q e o) R) (am_star Q e o)) := by
  obtain ⟨total,other⟩ := hs_extend_defined w all
  exact ⟨fun h => hs_preserving_rigid w ((hs_table_iff w first second all).mp h true) total,
    fun h => hs_reversing_rigid w ((hs_table_reverse_iff w first second all).mp h true) other⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- If (1+a)(1+b) = 4 and ab + j = 1, then
    (1-a)(1-b) + (j+j) = 0. All endpoints are specified on rows. -/
theorem hs_four_gap (w : rw_marked Q e o f M D P)
    (ea : IntrinsicSum Q e a u) (eb : IntrinsicSum Q e b v)
    (two : IntrinsicSum Q e e t) (tt : am_mul Q e o t t r) (uv : am_mul Q e o u v r)
    (ab : am_mul Q e o a b p) (pj : IntrinsicSum Q p j e)
    (ma : IntrinsicSum Q m a e) (bn : IntrinsicSum Q b n e)
    (mn : am_mul Q e o m n k) (jj : IntrinsicSum Q j j l) : IntrinsicSum Q k l o := by
  have g := an_group w
  have ra := ad_axis w ab
  obtain ⟨q,an',_⟩ := am_total w ra n
  obtain ⟨d,av,_⟩ := am_total w ra v
  have ap := ag_distrib w eb (am_one_right w ra) ab av
  have vd := ad_right w g ea am_one_left av uv
  have pq := ag_distrib w bn ab an' (am_one_right w ra)
  have qk := ad_right w g (an_swap w ma) an' mn am_one_left
  have vn := an_swap w (az_rotate w (an_swap w bn) (an_swap w eb) two)
  have tn := az_difference w ((ri_double w two).mp tt) vd vn
  obtain ⟨s,pp⟩ := g.reversible.toProbeSum.total p p
  obtain ⟨f',kt⟩ := g.reversible.toProbeSum.total k t
  have qs := az_rotate w (an_swap w pq) pp ap
  have qf := az_rotate w qk kt (an_swap w tn)
  have fs := g.cancel qf qs am_refl
  have sl := raq_medial w pj pj pp jj two
  have tk := (ag_rows w am_refl am_refl fs).mp (an_swap w kt)
  obtain ⟨z,kl⟩ := g.reversible.toProbeSum.total k l
  have zo := g.cancel (az_rotate w tk kl sl) (g.reversible.toProbeSum.zero g.origin t).2 am_refl
  exact (ag_rows w am_refl am_refl zo).mp kl


/-- A shared direct reading at pairing one forces that pairing at the
    target if the two target diagonal values have product one. The two
    terms of the gap are a norm and twice the Gram determinant. -/
theorem hs_unit_saturation (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x i) (yy : ap_value Q e o y y j)
    (ij : am_mul Q e o i j e)
    (root : ac_shift Q e o e r) (cell : ac_compact Q e o x y r) :
    ap_value Q e o x y e := by
  obtain ⟨a,xy,u,_,ea,uu,ur⟩ := cell
  obtain ⟨t,_,two,sq,ts⟩ := root
  obtain ⟨b,yx,_⟩ := ap_total w y x
  have star := aq_star w xy yx
  obtain ⟨v,eb⟩ := (an_group w).reversible.toProbeSum.total e b
  have uv := ap_star_add w am_star_one star ea eb
  have fixed := ap_star_add w am_star_one am_star_one two two
  have prod := hs_cube_modulus w fixed uv ⟨_,sq,ts⟩ ⟨_,uu,ur⟩ sq
  obtain ⟨p,ab,_⟩ := am_total w xy.1 b
  obtain ⟨d,sd,pd⟩ := (rm_cauchy w xx yy xy yx ij ab).1
  have g := an_group w
  obtain ⟨m,am'⟩ := g.reversible.onto a e
  obtain ⟨n,bn⟩ := g.reversible.onto b e
  have rm := az_diff_axis w xy.1 am_unit am'
  obtain ⟨k,mn,_⟩ := am_total w rm n
  obtain ⟨l,dd⟩ := g.reversible.toProbeSum.total d d
  obtain ⟨h,_,mh,_⟩ := am_star_total w rm
  obtain ⟨c,bc⟩ := g.reversible.toProbeSum.total b h
  have ec := am_star_congr w (ap_star_add w star mh am' bc) am_star_one am_refl
  have sn := am_star_move w mh am_refl (g.cancel bc bn ec)
  have gap := hs_four_gap w ea eb two sq prod ab pd (an_swap w am') bn mn dd
  have ko := (ro_proper w (rr_norm w sn mn) (ro_add w sd sd dd) gap).1
  have mo := ((am_zero w mn).mp ko).elim id (aq_star_zero w sn).mp
  have ae := g.single (g.reversible.toProbeSum.zero g.origin a).2 ((ag_rows w am_refl mo am_refl).mp am')
  exact ap_compat w xy am_refl am_refl ae

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- A point y paired to x at one has the minimum possible norm when
    its squared norm is inverse to that of x. Such a y always exists. -/
theorem hs_normal_probe (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (na : ¬ SameRow Q a o) :
    ∃ y b, ap_value Q e o x y e ∧ ap_value Q e o y y b ∧ am_mul Q e o a b e := by
  obtain ⟨b,rb,_,_,ab,ba,_⟩ := am_inverse w xx.1 na
  obtain ⟨y,bx,_⟩ := am_total w rb x
  have xy := aq_second w xx (ro_inv_fixed w (aq_star w xx xx) ab rb) bx ba
  exact ⟨y,b,xy,ap_linear w xy bx (am_one_right w rb),ab⟩


/-- At equality with pairing one, the first row is a prescribed
    multiple of the second. No comparison against an outside frame. -/
theorem hs_probe_multiple (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b)
    (ab : am_mul Q e o a b e) (xy : ap_value Q e o x y e)
    (ay : am_mul Q e o a y z) : SameRow Q x z := by
  have sa := aq_star w xx xx
  have ae := am_one_right w xx.1
  have xz := aq_second w xy sa ay ae
  have zy := ap_linear w yy ay ab
  exact hs_probe_identify w xx (ap_swap w xz sa) xz (aq_second w zy sa ay ae)


/-- Recover the opposite of an image by comparing two cells against
    the same column. One base is the double unit and the other is zero. -/
theorem hs_probe_opposite (w : rw_marked Q e o f M D P)
    (xn : IntrinsicSum Q x n o) (xy : ap_value Q e o x y e)
    (uu : ap_value Q e o u u a) (vv : ap_value Q e o v v a)
    (pp : ap_value Q e o p p b) (ab : am_mul Q e o a b e)
    (hit : ∃ r, ac_compact Q e o x y r ∧ ac_compact Q e o u p r)
    (other : ∃ s, ac_compact Q e o n y s ∧ ac_compact Q e o v p s) :
    IntrinsicSum Q u v o := by
  obtain ⟨_,⟨_,h,g⟩,c⟩ := hit
  have up := hs_unit_saturation w uu pp ab (hs_shift_move w g (ap_unique w h xy) am_refl) c
  obtain ⟨s,⟨i,ny,si⟩,j,vp,sj⟩ := other
  obtain ⟨k,ek,_⟩ := (an_group w).inverse e
  have ei := (ag_rows w am_refl (ap_unique w (hs_negate_pair w xn ek xy) ny) am_refl).mp ek
  have ej := (ac_shift_zero w sj).mp ((ac_shift_zero w si).mpr ei)
  obtain ⟨t,vt,_⟩ := (an_group w).inverse v
  have tp := hs_negate_pair w vt (an_swap w ej) vp
  obtain ⟨_,ap',_⟩ := am_total w uu.1 p
  have uz := hs_probe_multiple w uu pp ab up ap'
  have tz := hs_probe_multiple w (hs_two_negatives w vt vt vv) pp ab tp ap'
  exact (ag_rows w (am_trans uz (am_rev tz)) am_refl am_refl).mpr (an_swap w vt)


/-- Totality supplies the one auxiliary column. The relation need
    not be assumed onto, single-valued, or compatible with sums. -/
theorem hs_single_opposite (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (all : ∀ x, ∃ u, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z)
    (xn : IntrinsicSum Q x n o) (xu : R x u) (nv : R n v) : IntrinsicSum Q u v o := by
  obtain ⟨a,xx,_⟩ := ap_total w x x
  have uu := hs_single_diagonal w face (hits xu xu) xx
  have vv := hs_single_diagonal w face (hits nv nv) (hs_two_negatives w xn xn xx)
  rcases ro_cases w a with ao|na
  · have uo := (ah_anisotropic w uu).mp ao
    have vo := (ah_anisotropic w vv).mp ao
    exact (ag_rows w uo vo am_refl).mpr ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  obtain ⟨y,b,xy,yy,ab⟩ := hs_normal_probe w xx na
  obtain ⟨p,pp,read⟩ := hs_single_column w face all hits yy
  exact hs_probe_opposite w xn xy uu vv pp ab (read xu) (read nv)

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- A shared direct output at opposite rows is equivalent to a
    shared inverse output at the original rows, even at a pole. -/
theorem hs_shared_inverse (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xn : IntrinsicSum Q x n o) (up : IntrinsicSum Q u p o) :
    (∃ t, K n y t ∧ K p v t) ↔ ∃ z, L x y z ∧ L u v z := by
  constructor
  · rintro ⟨t,h,g⟩
    have k := (first n y t).mp h
    have axis : Aligned Q e t := by
      obtain ⟨a,ny,s⟩ := k
      obtain ⟨_,r,ar⟩ := ac_shift_total w ny.1
      exact am_along ar (ac_shift_unique w r s am_refl)
    obtain ⟨z,tz⟩ := ac_recip_total w axis
    exact ⟨z,(second x y z).mpr ((hs_opposite_cells w xn).mpr ⟨t,k,tz⟩),
      (second u v z).mpr ((hs_opposite_cells w up).mpr ⟨t,(first p v t).mp g,tz⟩)⟩
  rintro ⟨z,h,g⟩
  obtain ⟨t,k,tz⟩ := (hs_opposite_cells w xn).mp ((second x y z).mp h)
  obtain ⟨_,l,sz⟩ := (hs_opposite_cells w up).mp ((second u v z).mp g)
  have st := ac_recip_unique w (hs_inverse_flip w sz) (hs_inverse_flip w tz) am_refl
  exact ⟨t,(first n y t).mpr k,(first p v t).mpr ((ac_move w am_refl am_refl st).1 l)⟩


/-- A total action with a common output on either one of the two
    tables automatically has common outputs on both. -/
theorem hs_both_from_one (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : (∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z) ∨
      (∀ {x y u v}, R x u → R y v → ∃ z, L x y z ∧ L u v z)) :
    ∀ {x y u v}, R x u → R y v → hs_match K L x y u v := by
  intro x y u v xu yv
  obtain ⟨n,xn,_⟩ := (an_group w).inverse x
  obtain ⟨p,np⟩ := all n
  rcases hits with k|l
  · have up := hs_single_opposite w (.inl first) all k xn xu np
    exact ⟨k xu yv,(hs_shared_inverse w first second xn up).mp (k np yv)⟩
  have up := hs_single_opposite w (.inr second) all l xn xu np
  exact ⟨(hs_shared_inverse w first second (an_swap w xn) (an_swap w up)).mpr (l np yv),l xu yv⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

theorem hs_face_edges (face : hs_face K) : Equivalent (KernelEdges K) (Links K) := by
  obtain ⟨e,o,f,M,D,P,Z,w,p,h⟩ := hs_single_channel.mp face
  obtain ⟨r,rr,move⟩ := hs_response_scale w p
  have re := (hs_scale_exact w p move h rr).mp (fun _ _ => Iff.rfl)
  have nz : ¬ SameRow (Links K) r o := fun ro => am_one_live w (am_trans (am_rev re) ro)
  intro x y
  have rx : am_mul (Links K) e o r x x := am_move w am_one_left (am_rev re) am_refl am_refl
  exact (hs_scaled_edge w p move h rx).trans ⟨fun a => a.resolve_left nz,Or.inr⟩


theorem hs_face_cells (face : hs_face K) : KeepsLabels K (SameRow (Links K)) := by
  intro x y u v xu yv z
  obtain ⟨e,s|s⟩ := hs_face_runs.mp face
  · obtain ⟨o,f,M,D,P,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact (k x y z).trans (Iff.trans
      ⟨(ac_move w xu yv am_refl).1,(ac_move w (am_rev xu) (am_rev yv) am_refl).1⟩ (k u v z).symm)
  obtain ⟨o,f,M,D,P,w,_,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact (l x y z).trans (Iff.trans
    ⟨(ac_move w xu yv am_refl).2,(ac_move w (am_rev xu) (am_rev yv) am_refl).2⟩ (l u v z).symm)


/-- A total relation need only exhibit one common output per cell. -/
def hs_isometry (K : X → X → X → Prop) (R : X → X → Prop) :=
  (∀ x, ∃ u, R x u) ∧ (∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z)


theorem hs_isometry_of (face : hs_face K) (a : TableAction K R) : hs_isometry K R := by
  obtain ⟨e,o,f,M,D,P,Z,w,p,h⟩ := hs_single_channel.mp face
  refine ⟨a.total,?_⟩
  intro x y u v xu yv
  obtain ⟨z,t⟩ := hs_either_total w p (hs_forget_direction h) x y
  exact ⟨z,t,(a.compares xu yv z).mp t⟩


theorem hs_joint_action (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : (∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z) ∨
      (∀ {x y u v}, R x u → R y v → ∃ z, L x y z ∧ L u v z)) :
    (∀ u, ∃ x v, R x v ∧ SameRow Q v u) ∧
    (∀ x y u v, R x u → R y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
    KeepsLabels K R ∧ KeepsLabels L R := by
  have both : ∀ {x y u v}, R x u → R y v → hs_match K L x y u v :=
    hs_both_from_one w first second all hits
  have law := (hs_table_iff w first second all).mp both
  obtain ⟨cover,rows,_⟩ := hs_plane_rigid w all am_refl ((hs_table_rigid w first second all).1 both)
  have cells : ∀ {x y u v}, R x u → R y v →
      (∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z) := by
    intro x y u v xu yv
    have au : hs_extend Q e (SameRow Q) R (e,x) (e,u) := ⟨am_unit,am_refl,xu⟩
    have bv : hs_extend Q e (SameRow Q) R (e,y) (e,v) := ⟨am_unit,am_refl,yv⟩
    exact (hp_ordered_cells w first second law au bv).2
  exact ⟨cover,rows,fun a b => (cells a b).1,fun a b => (cells a b).2⟩


theorem hs_single_data (face : hs_face K) (h : hs_isometry K R) :
    (∀ u, ∃ x v, R x v ∧ SameRow (Links K) v u) ∧
    (∀ x y u v, R x u → R y v → (SameRow (Links K) x y ↔ SameRow (Links K) u v)) ∧
    KeepsLabels K R := by
  obtain ⟨e,s|s⟩ := hs_face_runs.mp face
  · obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
    obtain ⟨a,b,c,_⟩ := hs_joint_action w k l h.1 (.inl h.2)
    exact ⟨a,b,c⟩
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨a,b,_,c⟩ := hs_joint_action w k l h.1 (.inr h.2)
  exact ⟨a,b,c⟩


/-- Include every representative of each output row. Coverage,
    invariance under input representatives and all labels follow. -/
theorem hs_complete_action (face : hs_face K) (h : hs_isometry K R) :
    TableAction K (Chain R (SameRow (Links K))) := by
  obtain ⟨cover,rows,labels⟩ := hs_single_data face h
  have d := hs_face_edges face
  constructor
  · intro x
    obtain ⟨u,xu⟩ := h.1 x
    exact ⟨u,u,xu,am_refl⟩
  · exact cover
  · rintro x y u v xu yv ⟨p,xp,py⟩
    obtain ⟨q,uq⟩ := h.1 u
    have pq := (rows x u p q xp uq).mp ((d.row x u).mp xu)
    exact ⟨q,uq,am_trans (am_rev pq) (am_trans py ((d.row y v).mp yv))⟩
  rintro x y u v ⟨p,xp,pu⟩ ⟨q,yq,qv⟩ z
  exact (labels xp yq z).trans (hs_face_cells face pu qv z)

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The two incidence relations differ. They give exactly the same
    test for when two names represent a point. -/
theorem hs_face_rows (sol : rax_solution Q e K L) (x y : X) :
    SameRow (KernelEdges K) x y ↔ SameRow (KernelEdges L) x y := by
  obtain ⟨a,b⟩ := hs_both_inputs sol
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp a)
  obtain ⟨_,_,_,_,_,g,m,n⟩ := au_criterion.mp (rax_solution_iff.mp b)
  obtain ⟨_,_,_,_,_,_,rows,_⟩ := hs_comparison_unique w k l g m n
  obtain ⟨h,t⟩ := hs_face_of sol
  exact ((hs_face_edges h).row x y).trans ((rows x y).trans ((hs_face_edges t).row x y).symm)


theorem hs_same_group (sol : rax_solution Q e K L) (R : X → X → Prop) :
    (hs_isometry K R ↔ hs_isometry L R) ∧ (TableAction K R ↔ TableAction L R) := by
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨p,q⟩ := hs_face_of sol
  have forward (h : hs_isometry K R) : hs_isometry L R :=
    ⟨h.1,fun a b => (hs_both_from_one w k l h.1 (.inl h.2) a b).2⟩
  have back (h : hs_isometry L R) : hs_isometry K R :=
    ⟨h.1,fun a b => (hs_both_from_one w k l h.1 (.inr h.2) a b).1⟩
  refine ⟨⟨forward,back⟩,⟨?_,?_⟩⟩
  · intro h
    exact ⟨h.total,h.onto,fun a b =>
      h.respects ((hs_face_rows sol _ _).mpr a) ((hs_face_rows sol _ _).mpr b),
      (hs_single_data q (forward (hs_isometry_of p h))).2.2⟩
  intro h
  exact ⟨h.total,h.onto,fun a b =>
    h.respects ((hs_face_rows sol _ _).mp a) ((hs_face_rows sol _ _).mp b),
    (hs_single_data p (back (hs_isometry_of q h))).2.2⟩


theorem hs_action_reverse (a : TableAction K R) : TableAction K (Reverse R) :=
  ⟨a.onto,a.total,fun h g t => a.respects g h t,fun h g z => (a.compares h g z).symm⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The identity of the point group is agreement of rows in any
    presentation of the pair. -/
theorem hs_point_rows (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    (SameRow Q x y ↔ SameRow (Links K) x y) ∧
    (SameRow Q x y ↔ SameRow (KernelEdges K) x y) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  obtain ⟨_,_,_,_,_,g,k,l⟩ := au_criterion.mp (rax_solution_iff.mp (hs_both_inputs sol).1)
  obtain ⟨_,_,_,_,_,_,rows,_⟩ := hs_comparison_unique w first second g k l
  exact ⟨rows x y,(rows x y).trans (((hs_face_edges (hs_face_of sol).1).row x y).symm)⟩


/-- It suffices to exhibit a total relation preserving pairing values
    and containing all names of its outputs. Coverage follows. -/
theorem hs_pair_to_action (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (total : ∀ x, ∃ y, R x y)
    (names : ∀ {x y z}, R x y → SameRow Q y z → R x z)
    (keep : ∀ {x y u v a}, R x u → R y v → ap_value Q e o x y a → ap_value Q e o u v a) :
    TableAction K R := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have test : hs_isometry K R := by
    refine ⟨total,?_⟩
    intro x y u v xu yv
    obtain ⟨z,⟨a,xy,s⟩,_⟩ := (ac_total w x y).1
    exact ⟨z,(first x y z).mpr ⟨a,xy,s⟩,(first u v z).mpr ⟨a,keep xu yv xy,s⟩⟩
  have act := hs_complete_action (hs_face_of sol).1 test
  have lift {x y : X} (h : R x y) : Chain R (SameRow (Links K)) x y := ⟨y,h,am_refl⟩
  have drop {x y : X} (h : Chain R (SameRow (Links K)) x y) : R x y := by
    obtain ⟨z,xz,zy⟩ := h
    exact names xz ((hs_point_rows w first second z y).1.mpr zy)
  refine ⟨total,?_,fun a b t => drop (act.respects a b (lift t)),
    fun u v => act.compares (lift u) (lift v)⟩
  intro y
  obtain ⟨x,h⟩ := act.onto y
  exact ⟨x,drop h⟩


theorem hs_action_linear (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (g : TableAction K R) :
    (∀ {x y u v a}, R x u → R y v → ap_value Q e o x y a → ap_value Q e o u v a) ∧
    (∀ {x y u}, R x y → R x u → SameRow Q y u) ∧
    (∀ {x y z u v p}, R x u → R y v → R z p → IntrinsicSum Q x y z → IntrinsicSum Q u v p) ∧
    (∀ {a x y u v}, R x u → R y v → am_mul Q e o a x y → am_mul Q e o a u v) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have h := hs_isometry_of (hs_face_of sol).1 g
  have both : ∀ {x y u v}, R x u → R y v → hs_match K L x y u v :=
    hs_both_from_one w first second g.total (.inl h.2)
  obtain ⟨_,rows,add,mul⟩ := hs_plane_rigid w g.total am_refl
    ((hs_table_rigid w first second g.total).1 both)
  exact ⟨fun a b => (hs_table_pair w first second g.total both a b).mp,
    fun a b => (rows _ _ _ _ a b).mp am_refl,
    fun a b c => (add _ _ _ _ _ _ a b c).mp,
    fun a b m => (mul _ _ _ _ _ _ (ad_axis w m) am_refl a b).mp m⟩


/-- Membership in the centre of the comparison group. This is the
    first part of the existing selection test, without a period. -/
def hs_central (K : X → X → X → Prop) (R : X → X → Prop) :=
  TableAction K R ∧
    ∀ T, TableAction K T → ∀ {x y u v}, T x u → T y v → (R x y ↔ R u v)


theorem hs_central_both (sol : rax_solution Q e K L) (R : X → X → Prop) :
    hs_central K R ↔ hs_central L R := by
  constructor
  · rintro ⟨g,c⟩
    exact ⟨(hs_same_group sol R).2.mp g,fun T t => c T ((hs_same_group sol T).2.mpr t)⟩
  rintro ⟨g,c⟩
  exact ⟨(hs_same_group sol R).2.mpr g,fun T t => c T ((hs_same_group sol T).2.mp t)⟩


theorem hs_selected_both (sol : rax_solution Q e K L) (R : X → X → Prop) :
    TableSelected K R ↔ TableSelected L R := by
  constructor
  · rintro ⟨g,c,four,x,y,z,xy,yz,ne⟩
    obtain ⟨h,d⟩ := (hs_central_both sol R).mp ⟨g,c⟩
    exact ⟨h,d,fun a b t u v p q r s => (hs_face_rows sol v a).mp (four a b t u v p q r s),
      x,y,z,xy,yz,fun eq => ne ((hs_face_rows sol z x).mpr eq)⟩
  rintro ⟨g,c,four,x,y,z,xy,yz,ne⟩
  obtain ⟨h,d⟩ := (hs_central_both sol R).mpr ⟨g,c⟩
  exact ⟨h,d,fun a b t u v p q r s => (hs_face_rows sol v a).mpr (four a b t u v p q r s),
    x,y,z,xy,yz,fun eq => ne ((hs_face_rows sol z x).mp eq)⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- A split relative to any chosen direction, including the origin. -/
theorem hs_ray_split (w : rw_marked Q e o f M D P) (i x : X) :
    ∃ a p v, am_mul Q e o a i p ∧ IntrinsicSum Q p v x ∧ ap_value Q e o v i o := by
  obtain ⟨c,ii,_⟩ := ap_total w i i
  rcases ro_cases w c with co|live
  · have zi := (am_is_zero w).mpr ((ah_anisotropic w ii).mp co)
    exact ⟨o,o,x,am_zero_left,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1,ap_null w zi x⟩
  obtain ⟨d,xi,_⟩ := ap_total w x i
  obtain ⟨a,ac⟩ := ap_divide w ii.1 xi.1 live
  obtain ⟨p,ip,_⟩ := am_total w (ad_axis w ac) i
  obtain ⟨v,pv⟩ := (an_group w).reversible.onto p x
  exact ⟨a,p,v,ip,pv,hs_probe_difference w pv (ap_linear w ii ip ac) xi⟩


theorem hs_split_form (w : rw_marked Q e o f M D P)
    (ip : am_mul Q e o a i p) (iq : am_mul Q e o b i q)
    (vx : IntrinsicSum Q p v x) (uy : IntrinsicSum Q q u y)
    (vi : ap_value Q e o v i o) (ui : ap_value Q e o u i o)
    (pq : ap_value Q e o p q r) (vu : ap_value Q e o v u s)
    (rs : IntrinsicSum Q r s t) : ap_value Q e o x y t := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pu := ap_linear w (ap_swap w ui am_star_zero) ip (am_zero_right w (ad_axis w ip))
  have qv := ap_linear w (ap_swap w vi am_star_zero) iq (am_zero_right w (ad_axis w iq))
  exact ah_add_right w (ap_add w pq (ap_swap w qv am_star_zero) vx (zero r).2)
    (ap_add w pu vu vx (zero s).1) uy rs


/-- There is a comparison symmetry fixing the chosen direction,
    reversing its orthogonal complement and fixing only multiples
    of the direction. The witness uses no chosen coordinates. -/
theorem hs_group_reflection (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (i : X) :
    ∃ T, TableAction K T ∧ T i i ∧
      (∀ y, T y y → ∃ a, am_mul Q e o a i y) ∧
      (∀ y z, ap_value Q e o y i o → IntrinsicSum Q y z o → T y z) := by
  let T := fun x y => ∃ a p v u, am_mul Q e o a i p ∧ IntrinsicSum Q p v x ∧
    ap_value Q e o v i o ∧ IntrinsicSum Q v u o ∧ IntrinsicSum Q p u y
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have total (x : X) : ∃ y, T x y := by
    obtain ⟨a,p,v,ip,pv,vi⟩ := hs_ray_split w i x
    obtain ⟨u,vu,_⟩ := g.inverse v
    obtain ⟨y,pu⟩ := g.reversible.toProbeSum.total p u
    exact ⟨y,a,p,v,u,ip,pv,vi,vu,pu⟩
  have names {x y z : X} (h : T x y) (eq : SameRow Q y z) : T x z := by
    obtain ⟨a,p,v,u,ip,pv,vi,vu,pu⟩ := h
    exact ⟨a,p,v,u,ip,pv,vi,vu,(ag_rows w am_refl am_refl eq).mp pu⟩
  have keep : ∀ {x y j k r}, T x j → T y k → ap_value Q e o x y r → ap_value Q e o j k r := by
    rintro x y j k r ⟨a,p,v,m,ip,pv,vi,vm,pm⟩ ⟨b,q,u,n,iq,qu,ui,un,qn⟩ xy
    obtain ⟨c,pq,_⟩ := ap_total w p q
    obtain ⟨d,vu,_⟩ := ap_total w v u
    obtain ⟨t,cd⟩ := g.reversible.toProbeSum.total c d
    have old := hs_split_form w ip iq pv qu vi ui pq vu cd
    have mi := hs_negate_pair w vm (zero o).1 vi
    have ni := hs_negate_pair w un (zero o).1 ui
    have new := hs_split_form w ip iq pm qn mi ni pq (hs_two_negatives w vm un vu) cd
    exact ap_compat w new am_refl am_refl (ap_unique w old xy)
  refine ⟨T,hs_pair_to_action w first second total names keep,
    ⟨e,i,o,o,am_one_left,(zero i).2,ap_zero w i,(zero o).1,(zero i).2⟩,?_,?_⟩
  · rintro y ⟨a,p,v,u,ip,pv,_,vu,pu⟩
    have vo := (an_fixed w vu).mp (g.cancel pv pu am_refl)
    have py := g.single (zero p).2 ((ag_rows w am_refl vo am_refl).mp pv)
    exact ⟨a,am_move w ip am_refl am_refl py⟩
  intro y z yi yz
  exact ⟨o,o,y,z,am_zero_left,(zero y).1,yi,yz,(zero z).1⟩


/-- A line through the origin can be tested using just the stabilizer
    of one point. At the origin this picks out only the zero row. -/
theorem hs_group_line (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    (∀ T, TableAction K T → T x x → T y y) ↔ ∃ a, am_mul Q e o a x y := by
  constructor
  · intro fixed
    obtain ⟨T,h,xx,ray,_⟩ := hs_group_reflection w first second x
    exact ray y (fixed T h xx)
  rintro ⟨a,xy⟩ T h xx
  obtain ⟨v,yv⟩ := h.total y
  have xv := (hs_action_linear w first second h).2.2.2 xx yv xy
  have vy := am_congr w xv xy am_refl am_refl
  exact h.respects am_refl ((hs_point_rows w first second v y).2.mp vy) yv

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The central action carries every point into its own line, since
    every symmetry fixing the input has to fix its image. -/
theorem hs_central_ray (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (c : hs_central K R) (xy : R x y) : ∃ a, am_mul Q e o a x y := by
  apply (hs_group_line w first second x y).mp
  intro T g xx
  obtain ⟨v,yv⟩ := g.total y
  have xv := (c.2 T g xx yv).mp xy
  have vy := (hs_action_linear w first second c.1).2.1 xv xy
  exact g.respects am_refl ((hs_point_rows w first second v y).2.mp vy) yv


/-- Compare x, the unit and their sum. For x perpendicular to the
    unit, the first coordinate identifies the scalar on the sum. -/
theorem hs_central_perp (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (c : hs_central K R) (ek : R e k) (rk : Aligned Q e k)
    (xy : R x y) (xe : ap_value Q e o x e o) : am_mul Q e o k x y := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨a,ax⟩ := hs_central_ray w first second c xy
  have ye := ap_linear w xe ax (am_zero_right w (ad_axis w ax))
  obtain ⟨z,ex⟩ := g.reversible.toProbeSum.total e x
  obtain ⟨v,zv⟩ := c.1.total z
  have ky := (hs_action_linear w first second c.1).2.2.1 ek xy zv ex
  obtain ⟨t,tz⟩ := hs_central_ray w first second c zv
  have ze := ap_add w (ap_scalar w am_unit) xe ex (zero e).2
  have tk := ap_unique w (ap_linear w ze tz (am_one_right w (ad_axis w tz)))
    (ap_add w (ap_scalar w rk) ye ky (zero k).2)
  obtain ⟨_,kx,_⟩ := am_total w rk x
  have ku := ag_distrib w ex (am_one_right w rk) kx (am_move w tz tk am_refl am_refl)
  exact am_move w kx am_refl am_refl (g.cancel ku ky am_refl)


/-- Determine the entire action from the image of the unit. Split an
    arbitrary input into the unit direction and its perpendicular. -/
theorem hs_central_scalar (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (c : hs_central K R) (ek : R e k) :
    Aligned Q e k ∧ ∀ x y, R x y ↔ am_mul Q e o k x y := by
  obtain ⟨a,ae⟩ := hs_central_ray w first second c ek
  have rk := am_closed w ae am_unit
  obtain ⟨_,_,add,mul⟩ := hs_action_linear w first second c.1
  have forward {x y : X} (xy : R x y) : am_mul Q e o k x y := by
    obtain ⟨b,p,v,bp,pv,ve⟩ := hs_ray_split w e x
    obtain ⟨u,pu⟩ := c.1.total p
    obtain ⟨t,vt⟩ := c.1.total v
    have bu := mul ek pu bp
    have bp' := am_congr w (am_one_right w (ad_axis w bp)) bp am_refl am_refl
    have kp := am_move w (aq_comm w bu rk) am_refl bp' am_refl
    have kv := hs_central_perp w first second c ek rk vt ve
    obtain ⟨_,kx,_⟩ := am_total w rk x
    have eq := (an_group w).single (ag_distrib w pv kp kv kx) (add pu vt xy pv)
    exact am_move w kx am_refl am_refl eq
  refine ⟨rk,fun x y => ⟨forward,?_⟩⟩
  intro m
  obtain ⟨u,xu⟩ := c.1.total x
  have uy := am_congr w (forward xu) m am_refl am_refl
  exact c.1.respects am_refl ((hs_point_rows w first second u y).2.mp uy) xu


/-- Every phase acts centrally, including on rows with several names. -/
theorem hs_phase_central (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (km : am_star Q e o k m) (unit : am_mul Q e o k m e)
    (graph : ∀ x y, R x y ↔ am_mul Q e o k x y) : hs_central K R := by
  have rk := ad_axis w unit
  constructor
  · refine hs_pair_to_action w first second ?_ ?_ ?_
    · intro x
      obtain ⟨y,xy,_⟩ := am_total w rk x
      exact ⟨y,(graph x y).mpr xy⟩
    · intro x y z xy yz
      exact (graph x z).mpr (am_move w ((graph x y).mp xy) am_refl am_refl yz)
    intro x y u v a xu yv xy
    obtain ⟨b,ka,_⟩ := am_total w rk a
    obtain ⟨_,mb,_⟩ := am_total w (am_star_axis w (am_star_rev w km)) b
    have eq := am_congr w (am_compose w (am_reverse w unit) ka mb) am_one_left am_refl am_refl
    exact aq_second w (ap_linear w xy ((graph x u).mp xu) ka) km ((graph y v).mp yv)
      (am_move w mb am_refl am_refl eq)
  intro T h x y u v xu yv
  have ux : Reverse T u x := xu
  have vy : Reverse T v y := yv
  exact (graph x y).trans (Iff.trans
    ⟨(hs_action_linear w first second h).2.2.2 xu yv,
      (hs_action_linear w first second (hs_action_reverse h)).2.2.2 ux vy⟩ (graph u v).symm)


theorem hs_center_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (R : X → X → Prop) :
    hs_central K R ↔ ∃ k m, am_star Q e o k m ∧ am_mul Q e o k m e ∧
      ∀ x y, R x y ↔ am_mul Q e o k x y := by
  constructor
  · intro c
    obtain ⟨k,ek⟩ := c.1.total e
    obtain ⟨rk,graph⟩ := hs_central_scalar w first second c ek
    obtain ⟨m,_,km,_⟩ := am_star_total w rk
    obtain ⟨_,unit,_⟩ := am_total w rk m
    have kk := (hs_action_linear w first second c.1).1 ek ek (ap_scalar w am_unit)
    have eq := ap_unique w (hs_pair_product w (am_star_rev w km) unit) kk
    exact ⟨k,m,km,am_move w unit am_refl am_refl eq,graph⟩
  rintro ⟨k,m,km,unit,graph⟩
  exact hs_phase_central w first second km unit graph

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The two tests in TableSelected have different roles. Centrality
    gives one scalar on the entire plane. The period and its moved
    witness force the square of this scalar to be the opposite unit. -/
theorem hs_selected_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (en : IntrinsicSum Q e n o) (R : X → X → Prop) :
    TableSelected K R ↔ ∃ k, am_mul Q e o k k n ∧
      ∀ x y, R x y ↔ am_mul Q e o k x y := by
  constructor
  · rintro ⟨g,c,four,x,y,z,xy,yz,ne⟩
    obtain ⟨k,m,km,_,graph⟩ := (hs_center_iff w first second R).mp ⟨g,c⟩
    have rk := am_star_axis w km
    obtain ⟨a,kk,_⟩ := am_total w rk k
    obtain ⟨u,au⟩ := g.total a
    obtain ⟨v,uv⟩ := g.total u
    have ek := (graph e k).mpr (am_one_right w rk)
    have ka := (graph k a).mpr kk
    have ve := (hs_point_rows w first second v e).2.mpr (four e k a u v ek ka au uv)
    have aa := am_compose w kk ((graph a u).mp au) ((graph u v).mp uv)
    rcases an_order_two w (am_move w aa am_refl am_refl ve) with ea|neg
    · have ax := am_compose w kk ((graph x y).mp xy) ((graph y z).mp yz)
      have zx := am_congr w ax am_one_left (am_rev ea) am_refl
      exact (ne ((hs_point_rows w first second z x).2.mp zx)).elim
    exact ⟨k,am_move w kk am_refl am_refl (an_unique w neg en),graph⟩
  rintro ⟨k,kk,graph⟩
  obtain ⟨m,_,km,_⟩ := am_star_total w (ad_axis w kk)
  have unit := an_square_inverse w en kk (an_skew w en kk km)
  obtain ⟨g,c⟩ := hs_phase_central w first second km unit graph
  refine ⟨g,c,?_,e,k,n,(graph e k).mpr (am_one_right w (ad_axis w kk)),
    (graph k n).mpr kk,fun h => an_distinct w en (am_rev ((hs_point_rows w first second n e).2.mpr h))⟩
  intro x y z u v xy yz zu uv
  have xv := (an_exact w en kk ((graph x y).mp xy) ((graph y z).mp yz)
    ((graph z u).mp zu) ((graph u v).mp uv)).1
  exact (hs_point_rows w first second v x).2.mp (am_rev xv)


/-- Exactly two central quarter-turns, up to pointwise equivalence.
    Their images of the unit are distinct, opposite and adjoint. -/
theorem hs_two_turns (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ i j, ¬ SameRow Q i j ∧ IntrinsicSum Q i j o ∧ am_star Q e o i j ∧
      am_mul Q e o i j e ∧ ∀ R, TableSelected K R ↔
        (∀ x y, R x y ↔ am_mul Q e o i x y) ∨ (∀ x y, R x y ↔ am_mul Q e o j x y) := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,_,unit,_,ne,adj,ij,_⟩ := an_quarter w en
  obtain ⟨_,jj,_⟩ := am_total w (am_star_axis w (am_star_rev w adj)) j
  have eq := am_star_congr w (ac_star_product w adj adj ii jj) (an_self w en) am_refl
  have sq := am_move w jj am_refl am_refl eq
  refine ⟨i,j,ne,ij,adj,unit,?_⟩
  intro R
  refine (hs_selected_iff w first second en R).trans ?_
  constructor
  · rintro ⟨k,kk,h⟩
    have move {a : X} (ka : SameRow Q k a) (x y : X) : R x y ↔ am_mul Q e o a x y :=
      (h x y).trans ⟨fun t => am_move w t ka am_refl am_refl,
        fun t => am_move w t (am_rev ka) am_refl am_refl⟩
    rcases rr_square_split w ii kk with r|s
    · exact .inl (move (am_rev r))
    exact .inr (move (an_unique w s ij))
  rintro (h|h)
  · exact ⟨i,ii,h⟩
  exact ⟨j,sq,h⟩


theorem hs_turn_square (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : TableSelected K R) (x y : X) : Chain R R x y ↔ IntrinsicSum Q x y o := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨k,kk,graph⟩ := (hs_selected_iff w first second en R).mp h
  constructor
  · rintro ⟨u,xu,uy⟩
    exact an_twice w en kk ((graph x u).mp xu) ((graph u y).mp uy)
  intro xy
  obtain ⟨u,xu⟩ := h.1.total x
  obtain ⟨v,uv⟩ := h.1.total u
  have xv := an_twice w en kk ((graph x u).mp xu) ((graph u v).mp uv)
  exact ⟨u,xu,(graph u y).mpr (am_move w ((graph u v).mp uv) am_refl am_refl (an_unique w xv xy))⟩


/-- No origin, sign, scalar operations or additional table are
    arguments to the half-turn test. -/
def hs_half (K : X → X → X → Prop) (x y : X) :=
  ∃ R, TableSelected K R ∧ Chain R R x y


theorem hs_group_opposite (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    hs_half K x y ↔ IntrinsicSum Q x y o := by
  constructor
  · rintro ⟨R,h,t⟩
    exact (hs_turn_square w first second h x y).mp t
  intro xy
  obtain ⟨i,_,_,_,_,_,turns⟩ := hs_two_turns w first second
  have h := (turns (am_mul Q e o i)).mpr (.inl (fun _ _ => Iff.rfl))
  exact ⟨_,h,(hs_turn_square w first second h x y).mpr xy⟩


theorem hs_half_both (sol : rax_solution Q e K L) (x y : X) :
    hs_half K x y ↔ hs_half L x y :=
  ⟨fun ⟨R,g,t⟩ => ⟨R,(hs_selected_both sol R).mp g,t⟩,
    fun ⟨R,g,t⟩ => ⟨R,(hs_selected_both sol R).mpr g,t⟩⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The zero row is the fixed set of the common square. -/
theorem hs_group_zero (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x : X) :
    hs_half K x x ↔ SameRow Q x o := by
  refine (hs_group_opposite w first second x x).trans ⟨fun h => (an_fixed w h).mp am_refl,?_⟩
  intro xo
  exact (ag_rows w xo xo am_refl).mpr ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1


/-- In the incidence definition the zero row is aligned with every
    point. In the stabilizer definition its fixed set contains only
    the zero row. The explicit zero alternative reconciles the two. -/
theorem hs_group_aligned (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    (hs_half K x x ∨ ∀ T, TableAction K T → T x x → T y y) ↔ Aligned Q x y := by
  have zero := hs_group_zero w first second x
  have line := hs_group_line w first second x y
  have atzero (yo : SameRow Q y o) : Aligned Q x y := by
    have z := (am_is_zero w).mpr yo
    exact rw_align (.inr (fun ⟨k,_,yk⟩ => z k yk))
  constructor
  · rintro (h|h)
    · have z := (am_is_zero w).mpr (zero.mp h)
      exact rw_align (.inr (fun ⟨k,xk,_⟩ => z k xk))
    obtain ⟨a,⟨_,yo⟩|⟨H,J,p,_,xy⟩⟩ := line.mp h
    · exact atzero yo
    exact (p.1.2.2 xy x).mp am_unit
  intro h
  rcases ro_cases w x with xo|nx
  · exact .inl (zero.mpr xo)
  right
  apply line.mpr
  rcases ro_cases w y with yo|ny
  · exact ⟨o,am_move w am_zero_left am_refl am_refl (am_rev yo)⟩
  obtain ⟨H,J,p,xy⟩ := rsl_orbit w (fun z => nx ((am_is_zero w).mp z))
    (fun z => ny ((am_is_zero w).mp z)) h
  obtain ⟨a,ea⟩ := p.1.1 e
  exact ⟨a,am_of p ea xy⟩


/-- Paired changes of scale reconstructed from point symmetries and
    the zero outputs. Each change preserves the lines individually.
    The two changes together must carry contacts forward. -/
def hs_guided (K : X → X → X → Prop) (H J : X → X → Prop) :=
  let along (i x : X) := hs_half K i i ∨ ∀ T, TableAction K T → T i i → T x x
  let motion (A : X → X → Prop) :=
    (∀ x, ∃ y, A x y) ∧ (∀ y, ∃ x, A x y) ∧
    ∀ {x y}, A x y → ∀ i, along i x ↔ along i y
  let hit (x y : X) := ∃ z, hs_half K z z ∧ K x y z
  motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → hit x y → hit u v


theorem hs_guided_contact (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    ((∃ z, hs_half K z z ∧ K x y z) ↔ Links K x y) ∧
    ((∃ z, hs_half L z z ∧ L x y z) ↔ Links L x y) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  obtain ⟨p,q⟩ := hs_links_cells w first second
  have zero := hs_group_zero w first second
  have other (z) := (hs_half_both sol z z).symm.trans (zero z)
  refine ⟨⟨?_,fun h => ⟨o,(zero o).mpr am_refl,(p x y).mp h⟩⟩,
    ⟨?_,fun h => ⟨o,(other o).mpr am_refl,(q x y).mp h⟩⟩⟩
  · rintro ⟨z,zz,xy⟩
    exact (p x y).mpr ((first _ _ _).mpr
      ((ac_move w am_refl am_refl ((zero z).mp zz)).1 ((first _ _ _).mp xy)))
  rintro ⟨z,zz,xy⟩
  exact (q x y).mpr ((second _ _ _).mpr
    ((ac_move w am_refl am_refl ((other z).mp zz)).2 ((second _ _ _).mp xy)))


theorem hs_guided_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (H J : X → X → Prop) :
    (hs_guided K H J ↔ pmv_pair Q H J) ∧ (hs_guided L H J ↔ pmv_pair Q H J) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have transport (A : X → X → X → Prop)
      (same : ∀ R, TableAction K R ↔ TableAction A R)
      (half : ∀ x, hs_half K x x ↔ hs_half A x x)
      (hit : ∀ x y, (∃ z, hs_half A z z ∧ A x y z) ↔ Links A x y)
      (side : Equivalent Q (Links A) ∨ Equivalent (po_flip Q o) (Links A)) :
      hs_guided A H J ↔ pmv_pair Q H J := by
    have ray (i x) :
        (hs_half A i i ∨ ∀ T, TableAction A T → T i i → T x x) ↔ Aligned Q i x :=
      Iff.trans ⟨fun h => h.imp (half i).mpr (fun t T g => t T ((same T).mp g)),
        fun h => h.imp (half i).mp (fun t T g => t T ((same T).mpr g))⟩
        (hs_group_aligned w first second i x)
    have transfer : pmv_pair (Links A) H J ↔ pmv_pair Q H J := by
      rcases side with d|d
      · exact ⟨au_motion d.reverse,au_motion d⟩
      exact ⟨fun p => au_motion (an_flip w).2.1 (hs_flip_motion (hs_flip_marked w)
        (au_motion d.reverse p)),fun p => au_motion d (hs_flip_motion w p)⟩
    have axes (i x) : Aligned Q i x ↔ Aligned (Links A) i x := by
      rcases side with d|d
      · exact aligned_change d i x
      exact (mi_align w.1 (an_map w).1).symm.trans (aligned_change d i x)
    have line (i x) := (ray i x).trans (axes i x)
    refine Iff.trans ?_ transfer
    constructor
    · rintro ⟨⟨a,b,c⟩,⟨d,e',f'⟩,g⟩
      exact ⟨⟨a,b,fun t i => (line i _).symm.trans ((c t i).trans (line i _))⟩,
        ⟨d,e',fun t i => (line i _).symm.trans ((f' t i).trans (line i _))⟩,
        fun t u z => (hit _ _).mp (g t u ((hit _ _).mpr z))⟩
    rintro ⟨⟨a,b,c⟩,⟨d,e',f'⟩,g⟩
    exact ⟨⟨a,b,fun t i => (line i _).trans ((c t i).trans (line i _).symm)⟩,
      ⟨d,e',fun t i => (line i _).trans ((f' t i).trans (line i _).symm)⟩,
      fun t u z => (hit _ _).mpr (g t u ((hit _ _).mp z))⟩
  have sides := au_pair w first second
  exact ⟨transport K (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun _ _ => (hs_guided_contact w first second _ _).1)
      (sides.elim (fun t => .inl t.1) (fun t => .inr t.2)),
    transport L (fun R => (hs_same_group sol R).2) (fun x => hs_half_both sol x x)
      (fun _ _ => (hs_guided_contact w first second _ _).2)
      (sides.elim (fun t => .inr t.2) (fun t => .inl t.1))⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- Expansion of the standalone formula on arbitrary tables. This
    step needs neither validity nor a choice of representatives. -/
theorem hs_dual_formula :
    hs_dual K x y z ↔ ∃ i v t, hs_unit K i ∧ hs_half K x v ∧ K v y t ∧
      ((hs_half K t t ∧ hs_half K z z) ∨ ∃ H J, hs_guided K H J ∧ H i t ∧ H z i) := by
  let row := SameRow (KernelEdges K)
  let full (S : X → X → Prop) := (∀ a, ∃ b, S a b) ∧ (∀ b, ∃ a, S a b)
  let action (S : X → X → Prop) := full S ∧
    (∀ {a b c d}, row a c → row b d → S a b → S c d) ∧ KeepsLabels K S
  have act (S) : action S ↔ TableAction K S :=
    ⟨fun h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩,fun h => ⟨⟨h.total,h.onto⟩,h.respects,h.compares⟩⟩
  let quarter (R : X → X → Prop) := action R ∧
    (∀ S, action S → ∀ {a b c d}, S a c → S b d → (R a b ↔ R c d)) ∧
    PeriodFour (KernelEdges K) R
  have turn (R) : quarter R ↔ TableSelected K R :=
    ⟨fun h => ⟨(act R).mp h.1,fun S g => h.2.1 S ((act S).mpr g),h.2.2⟩,
      fun h => ⟨(act R).mpr h.1,fun S g => h.2.1 S ((act S).mp g),h.2.2⟩⟩
  let half (a b : X) := ∃ R, quarter R ∧ Chain R R a b
  have neg (a b) : half a b ↔ hs_half K a b :=
    ⟨fun ⟨R,h,g⟩ => ⟨R,(turn R).mp h,g⟩,fun ⟨R,h,g⟩ => ⟨R,(turn R).mpr h,g⟩⟩
  let along (a b : X) := half a a ∨ ∀ S, action S → S a a → S b b
  have line (a b) : along a b ↔ (hs_half K a a ∨ ∀ S, TableAction K S → S a a → S b b) :=
    ⟨fun h => h.imp (neg a a).mp (fun t S g => t S ((act S).mpr g)),
     fun h => h.imp (neg a a).mpr (fun t S g => t S ((act S).mp g))⟩
  let motion (H : X → X → Prop) :=
    full H ∧ ∀ {a b}, H a b → ∀ i, along i a ↔ along i b
  let hit (a b : X) := ∃ v, half v v ∧ K a b v
  have cell (a b) : hit a b ↔ ∃ v, hs_half K v v ∧ K a b v :=
    ⟨fun ⟨v,h,g⟩ => ⟨v,(neg v v).mp h,g⟩,fun ⟨v,h,g⟩ => ⟨v,(neg v v).mpr h,g⟩⟩
  let coupled (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {a b c d}, H a c → J b d → hit a b → hit c d
  have pair (H J) : coupled H J ↔ hs_guided K H J := by
    constructor
    · rintro ⟨⟨⟨a,b⟩,c⟩,⟨⟨d,e⟩,f⟩,g⟩
      exact ⟨⟨a,b,fun t i => (line i _).symm.trans ((c t i).trans (line i _))⟩,
        ⟨d,e,fun t i => (line i _).symm.trans ((f t i).trans (line i _))⟩,
        fun t u h => (cell _ _).mp (g t u ((cell _ _).mpr h))⟩
    rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,g⟩
    exact ⟨⟨⟨a,b⟩,fun t i => (line i _).trans ((c t i).trans (line i _).symm)⟩,
      ⟨⟨d,e⟩,fun t i => (line i _).trans ((f t i).trans (line i _).symm)⟩,
      fun t u h => (cell _ _).mpr (g t u ((cell _ _).mp h))⟩
  change (∃ i v t, hs_unit K i ∧ half x v ∧ K v y t ∧
    ((half t t ∧ half z z) ∨ ∃ H J, coupled H J ∧ H i t ∧ H z i)) ↔ _
  constructor
  · rintro ⟨i,v,t,m,h,k,g⟩
    refine ⟨i,v,t,m,(neg x v).mp h,k,?_⟩
    rcases g with ⟨p,q⟩|⟨H,J,p,a,b⟩
    · exact .inl ⟨(neg t t).mp p,(neg z z).mp q⟩
    exact .inr ⟨H,J,(pair H J).mp p,a,b⟩
  rintro ⟨i,v,t,m,h,k,g⟩
  refine ⟨i,v,t,m,(neg x v).mpr h,k,?_⟩
  rcases g with ⟨p,q⟩|⟨H,J,p,a,b⟩
  · exact .inl ⟨(neg t t).mpr p,(neg z z).mpr q⟩
  exact .inr ⟨H,J,(pair H J).mpr p,a,b⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The last endpoint distinguishes multiplication, the adjoint and
    the reciprocal. All three use the same paired motions. -/
theorem hs_group_operations (w : rw_marked Q e o f M D P)
    (zero : ∀ x, hs_half K x x ↔ SameRow Q x o)
    (pair : ∀ H J, hs_guided K H J ↔ pmv_pair Q H J) :
    (∀ a x y, am_mul Q e o a x y ↔
      (hs_half K a a ∧ hs_half K y y) ∨ ∃ H J, hs_guided K H J ∧ H e a ∧ H x y) ∧
    (∀ a b, am_star Q e o a b ↔
      (hs_half K a a ∧ hs_half K b b) ∨ ∃ H J, hs_guided K H J ∧ H e a ∧ J b e) ∧
    (∀ a b, ac_recip Q e o a b ↔
      (hs_half K a a ∧ hs_half K b b) ∨ ∃ H J, hs_guided K H J ∧ H e a ∧ H b e) := by
  refine ⟨?_,?_,?_⟩
  · intro a x y
    constructor
    · rintro (⟨ao,yo⟩|⟨H,J,p,ea,xy⟩)
      · exact .inl ⟨(zero a).mpr ao,(zero y).mpr yo⟩
      exact .inr ⟨H,J,(pair H J).mpr p,ea,xy⟩
    rintro (⟨ao,yo⟩|⟨H,J,p,ea,xy⟩)
    · exact .inl ⟨(zero a).mp ao,(zero y).mp yo⟩
    exact .inr ⟨H,J,(pair H J).mp p,ea,xy⟩
  · intro a b
    constructor
    · rintro (⟨ao,bo⟩|⟨H,J,p,ea,be⟩)
      · exact .inl ⟨(zero a).mpr ao,(zero b).mpr bo⟩
      exact .inr ⟨H,J,(pair H J).mpr p,ea,be⟩
    rintro (⟨ao,bo⟩|⟨H,J,p,ea,be⟩)
    · exact .inl ⟨(zero a).mp ao,(zero b).mp bo⟩
    exact .inr ⟨H,J,(pair H J).mp p,ea,be⟩
  intro a b
  constructor
  · rintro (⟨ao,bo⟩|m)
    · exact .inl ⟨(zero a).mpr ao,(zero b).mpr bo⟩
    rcases m with ⟨_,eo⟩|⟨H,J,p,ea,be⟩
    · exact (am_one_live w eo).elim
    exact .inr ⟨H,J,(pair H J).mpr p,ea,be⟩
  rintro (⟨ao,bo⟩|⟨H,J,p,ea,be⟩)
  · exact .inl ⟨(zero a).mp ao,(zero b).mp bo⟩
  exact .inr (.inr ⟨H,J,(pair H J).mp p,ea,be⟩)


theorem hs_dual_cell (w : rw_marked Q e o f M D P)
    (unit : ∀ i, hs_unit K i ↔ SameRow Q e i)
    (half : ∀ x y, hs_half K x y ↔ IntrinsicSum Q x y o)
    (pair : ∀ H J, hs_guided K H J ↔ pmv_pair Q H J) :
    hs_dual K x y z ↔ ∃ v t, IntrinsicSum Q x v o ∧ K v y t ∧ ac_recip Q e o t z := by
  refine hs_dual_formula.trans ?_
  have zero (a) : hs_half K a a ↔ SameRow Q a o :=
    (half a a).trans ⟨fun h => (an_fixed w h).mp am_refl,
      fun ao => (ag_rows w ao ao am_refl).mpr ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩
  constructor
  · rintro ⟨i,v,t,u,xv,vy,h⟩
    refine ⟨v,t,(half x v).mp xv,vy,?_⟩
    rcases h with ⟨a,b⟩|⟨H,J,p,it,zi⟩
    · exact .inl ⟨(zero t).mp a,(zero z).mp b⟩
    have r : ac_recip Q i o t z := .inr (.inr ⟨H,J,(pair H J).mp p,it,zi⟩)
    exact hs_rebase_recip w (am_rev ((unit i).mp u)) am_refl r
  rintro ⟨v,t,xv,vy,tz⟩
  exact ⟨e,v,t,(unit e).mpr am_refl,(half x v).mpr xv,vy,
    ((hs_group_operations w zero pair).2.2 t z).mp tz⟩


theorem hs_group_duality (sol : rax_solution Q e K L) :
    (∀ x y z, hs_dual K x y z ↔ L x y z) ∧ (∀ x y z, hs_dual L x y z ↔ K x y z) := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have half := hs_group_opposite w k l
  have other (x y) := (hs_half_both sol x y).symm.trans (half x y)
  constructor
  · intro x y z
    refine (hs_dual_cell w (fun _ => hs_unit_iff w k) half
      (fun _ _ => (hs_guided_iff w k l _ _).1)).trans (Iff.trans ?_ (l x y z).symm)
    constructor
    · rintro ⟨v,t,xv,vy,tz⟩
      exact (hs_opposite_cells w xv).mpr ⟨t,(k v y t).mp vy,tz⟩
    intro h
    obtain ⟨v,xv,_⟩ := (an_group w).inverse x
    obtain ⟨t,vy,tz⟩ := (hs_opposite_cells w xv).mp h
    exact ⟨v,t,xv,(k v y t).mpr vy,tz⟩
  intro x y z
  refine (hs_dual_cell w (fun _ => hs_partner_unit w l) other
    (fun _ _ => (hs_guided_iff w k l _ _).2)).trans (Iff.trans ?_ (k x y z).symm)
  constructor
  · rintro ⟨v,t,xv,vy,tz⟩
    exact (hs_opposite_back w xv).mpr ⟨t,(l v y t).mp vy,tz⟩
  intro h
  obtain ⟨v,xv,_⟩ := (an_group w).inverse x
  obtain ⟨t,vy,tz⟩ := (hs_opposite_back w xv).mp h
  exact ⟨v,t,xv,(l v y t).mpr vy,tz⟩

end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

-- RHLineBasis
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J S T U V W Y Z : X × X × X}

/-- One coordinate of a linear combination. -/
def hp_combine (Q : X → X → Prop) (e o l k a b r : X) :=
  ∃ i j, am_mul Q e o l a i ∧ am_mul Q e o k b j ∧ IntrinsicSum Q i j r


/-- Two-coordinate version of the expansion, used on each minor. -/
theorem hp_two (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rs : Aligned Q e s) (rv : Aligned Q e v) (rt : Aligned Q e t)
    (det : hp_minor Q e o a b c d m) (h : hp_minor Q e o u s v t n)
    (ui : hp_combine Q e o a c u v i) (sj : hp_combine Q e o a c s t j)
    (uk : hp_combine Q e o b d u v k) (sl : hp_combine Q e o b d s t l)
    (mn : am_mul Q e o m n r) : hp_minor Q e o i j k l r := by
  obtain ⟨_,_,au,cv,ac⟩ := ui
  obtain ⟨_,_,as',ct,at'⟩ := sj
  obtain ⟨_,_,bu,dv,bd⟩ := uk
  obtain ⟨_,_,bs,dt,bt⟩ := sl
  obtain ⟨p,q,p₁,p₂,sum⟩ := hp_cross_pair w rs rt
    (hp_transpose w (ad_axis w cv) det) (hp_transpose w rv h) au as' cv ct bu bs dv dt mn
  have g := an_group w
  have top := hp_minor_right w (hp_minor_self w ru rs au as' bu bs) p₁ bd bt
    (g.reversible.toProbeSum.zero g.origin p).1
  have bot := hp_minor_right w p₂ (hp_minor_self w rv rt cv ct dv dt) bd bt
    (g.reversible.toProbeSum.zero g.origin q).2
  exact hp_minor_left w top bot ac at' sum

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSignedMinor
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d g h i j k l m n r s u v c x y z : X}
variable {sign : Bool} {a' b' d' m' n' : X}

/-- Reassociate a sum while retaining the name of its result. -/
theorem defect_assoc (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b x) (bc : IntrinsicSum Q b c y) (ay : IntrinsicSum Q a y z) :
    IntrinsicSum Q x c z :=
  an_swap w (az_rotate w (an_swap w bc) (an_swap w ab) (an_swap w ay))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHNorm
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- The norm is a graph on the scalar axis. It uses the recovered adjoint. -/
def NormAt (Q : X → X → Prop) (e o x n : X) : Prop :=
  ∃ y, am_star Q e o x y ∧ am_mul Q e o x y n


theorem norm_unique (w : rw_marked Q e o f M D P)
    (hx : NormAt Q e o x a) (hy : NormAt Q e o x b) : SameRow Q a b := by
  obtain ⟨_,xu,au⟩ := hx
  obtain ⟨_,xv,bv⟩ := hy
  exact am_congr w au bv am_refl (am_star_congr w xu xv am_refl)


theorem norm_zero (w : rw_marked Q e o f M D P) (hx : NormAt Q e o x a) :
    SameRow Q a o ↔ SameRow Q x o := by
  obtain ⟨y,xy,m⟩ := hx
  refine ⟨fun h => ((am_zero w m).mp h).elim id ?_,fun h => (am_zero w m).mpr (.inl h)⟩
  exact fun yo => am_star_congr w (am_star_rev w xy) am_star_zero yo


theorem norm_mul (w : rw_marked Q e o f M D P)
    (hx : NormAt Q e o x a) (hy : NormAt Q e o y b)
    (xy : am_mul Q e o x y z) (hz : NormAt Q e o z c) : am_mul Q e o a b c := by
  obtain ⟨u,xu,xm⟩ := hx
  obtain ⟨v,yv,ym⟩ := hy
  obtain ⟨t,zt,zm⟩ := hz
  obtain ⟨p,uv,_⟩ := am_total w (am_star_axis w (am_star_rev w xu)) v
  have pt := am_star_congr w (ac_star_product w xu yv xy uv) zt am_refl
  exact aq_quad w xy (am_move w uv am_refl am_refl pt) xm ym zm


theorem turn_star (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (ij : am_star Q e o i j) :
    IntrinsicSum Q i j o ∧ am_mul Q e o i j e := by
  obtain ⟨n,en,ii⟩ := hi
  have neg := an_skew w en ii ij
  exact ⟨neg,an_square_inverse w en ii neg⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHScalarNorm
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- The scalar norm exists at every aligned point. -/
theorem scalar_norm (w : rw_marked Q e o f M D P) (rs : Aligned Q e s) :
    ∃ n, NormAt Q e o s n := by
  obtain ⟨a,_,sa,_⟩ := am_star_total w rs
  obtain ⟨n,sn,_⟩ := am_total w rs a
  exact ⟨n,a,sa,sn⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- Witness
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- A symmetry of the contact relation taking every point to a
    direction with no contacts along the original radial line. -/
def hs_perp_motion (Q R : X → X → Prop) :=
  Bridge Q Q R ∧ ∀ x u, R x u → ∀ y, Aligned Q y x → ¬ Q y u


/-- Any class containing the mark and stable under crossing a pair in
    either direction covers the live axis. The split retains explicit
    evidence of blankness in the other case. -/
def hs_axis_closure (Q : X → X → Prop) (e : X) :=
  ∀ S : X → Prop, S e →
    (∀ H G, sc_pair Q H G → ∀ x z y, S x → H x z → (G z y ∨ G y z) → S y) →
      ∀ a, Aligned Q e a → Origin Q a ∨ S a


/-- A simultaneous test on one contact relation. The turn and slide
    share the same frame. No scalar operation, repeated motion or separating pair is supplied. -/
def hs_frame_base (Q : X → X → Prop) (e o f : X) (R N : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (Q e e ∨ ∃ n, N n o ∧ Q n e) ∧
  hs_perp_motion Q R ∧ R f e ∧ Slide Q f N ∧ N o e ∧
  (∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) ∧
  ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a


/-- Keep the geometric frame and the reachability test distinct. -/
def hs_frame_input (Q : X → X → Prop) (e o f : X) (R N : X → X → Prop) :=
  hs_frame_base Q e o f R N ∧ hs_axis_closure Q e


/-- Both sections through a position come from the original incidence.
    No pair on one radial line can be occupied. Neither an axis nor
    the value of a nonzero comparison is specified. -/
def hs_sections (Q R : X → X → Prop) :=
  (∀ y, ∃ t, ∀ x, R x y ↔ Q x t) ∧
  (∀ x, ∃ t, ∀ y, R x y ↔ Q y t) ∧
  ∀ x y, Aligned Q x y → ¬ R x y


/-- The order of two paired motions is invisible in every row.
    Both the geometric frame and the original start test supply this fact. -/
def hs_pair_order (Q : X → X → Prop) :=
  ∀ {H G A B : X → X → Prop} {x a b c d : X},
    sc_pair Q H G → sc_pair Q A B → H x a → A a b → A x c → H c d → SameRow Q b d


/-- Pull Q through a perpendicular symmetry in one slot. A single
    contact witnesses nonemptiness, without any marked chart. -/
theorem hs_alt_sections (sym : ∀ x y, Q x y → Q y x) (hit : Q e k) (h : hs_perp_motion Q R) :
    ∃ S, hs_sections Q S ∧ (∃ i j, S i j) ∧
      (∀ {y v}, R y v → ∀ x, S x y ↔ Q x v) ∧
      (∀ {x u}, R x u → ∀ y, S u y ↔ Q x y) := by
  let S := fun x y => ∃ v, R y v ∧ Q x v
  have col : ∀ {y v}, R y v → ∀ x, S x y ↔ Q x v := by
    intro y v yv x
    obtain ⟨a,ax⟩ := h.1.right x
    exact ⟨fun ⟨b,yb,xb⟩ => (h.1.edge ax yv).mp ((h.1.edge ax yb).mpr xb),
      fun xv => ⟨v,yv,xv⟩⟩
  have row : ∀ {x u}, R x u → ∀ y, S u y ↔ Q x y := by
    intro x u xu y
    obtain ⟨v,yv⟩ := h.1.left y
    exact (col yv u).trans (h.1.edge xu yv).symm
  refine ⟨S,⟨?_,?_,?_⟩,?_,col,row⟩
  · intro y
    obtain ⟨v,yv⟩ := h.1.left y
    exact ⟨v,col yv⟩
  · intro u
    obtain ⟨x,xu⟩ := h.1.right u
    exact ⟨x,fun y => (row xu y).trans ⟨sym x y,sym y x⟩⟩
  · rintro x y line ⟨v,yv,xv⟩
    exact h.2 y v yv x line xv
  obtain ⟨u,eu⟩ := h.1.left e
  exact ⟨u,k,(row eu k).mpr hit⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- One use of closure supplies axis transitivity, before the argument
    that all paired motions commute. -/
theorem hs_closure_axes (zero : Origin Q o) (sym : ∀ x y, Q x y → Q y x)
    (all : hs_axis_closure Q e) {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a := by
  let S := fun x => ∃ H G, sc_pair Q H G ∧ H e x
  have init : S e := ⟨_,_,sc_refl Q,rfl⟩
  have step : ∀ H G, sc_pair Q H G → ∀ x z y, S x → H x z → (G z y ∨ G y z) → S y := by
    rintro H G h x z y ⟨A,B,p,ex⟩ xz (zy|yz)
    · exact ⟨_,_,sc_join (sc_join p h) (sc_swap sym h),z,⟨x,ex,xz⟩,zy⟩
    exact ⟨_,_,sc_join (sc_join p h) (rb_shift_back (sc_swap sym h)),z,⟨x,ex,xz⟩,yz⟩
  rcases all S init step a al with blank|⟨H,G,h,ea⟩
  · exact .inl (fun t => ⟨fun q => (zero t q).elim,fun q => (blank t q).elim⟩)
  exact .inr ⟨H,G,pmv_of h,ea⟩


/-- Change a partner to a relation with the same output rows. -/
theorem hs_replace_partner (sym : ∀ x y, Q x y → Q y x)
    (p : sc_pair Q A B) (q : sc_pair Q H G)
    (same : ∀ {x u v}, B x u → H x v → SameRow Q u v) : sc_pair Q A H := by
  refine ⟨p.1,q.1,?_⟩
  intro x y u v xu yv
  obtain ⟨w,yw⟩ := p.2.1.1 y
  exact (p.2.2 xu yw).trans (rw_column sym (same yw yv))


/-- Enlarge a common motion on both legs without changing its readings. -/
theorem hs_expand_common (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q D D) :
    ∃ C, sc_pair Q C C ∧ ∀ x y z, D x y → SameRow Q y z → C x z := by
  obtain ⟨C,p,sat⟩ := ge_saturate m
  exact ⟨C,hs_replace_partner sym p p
    (fun xy xz => sc_row p (sat _ _ _ xy (fun _ => Iff.rfl)) xz),sat⟩


/-- The forward crossing acts identically on the two contact slots. -/
theorem hs_cross_common (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (h : sc_pair Q H G) : sc_pair Q (Chain H G) (Chain H G) := by
  have p := sc_join h (sc_swap sym h)
  refine hs_replace_partner sym p p ?_
  rintro x u v ⟨a,xa,au⟩ ⟨b,xb,bv⟩
  exact comm (sc_swap sym h) h xa au xb bv


/-- The backward crossing acts by inverse motions on the two slots.
    Reversal also interchanges the order of the two arrows. -/
theorem hs_cross_inverse (sym : ∀ x y, Q x y → Q y x) (h : sc_pair Q H G) :
    sc_pair Q (Chain H (fun x y => G y x)) (fun x y => Chain H (fun i j => G j i) y x) := by
  have p := sc_join h (rb_shift_back (sc_swap sym h))
  refine ⟨p.1,(rb_shift_back p).1,?_⟩
  rintro x y u v xu ⟨z,vz,yz⟩
  exact p.2.2 xu ⟨z,yz,vz⟩


/-- The inverse-partner property is closed under composition when
    the paired motions commute on rows. -/
theorem hs_compose_inverse (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (p : sc_pair Q A (fun x y => A y x)) (q : sc_pair Q B (fun x y => B y x)) :
    sc_pair Q (Chain A B) (fun x y => Chain A B y x) := by
  have m := sc_join p q
  refine hs_replace_partner sym m (rb_shift_back m) ?_
  rintro x u v ⟨a,ax,ua⟩ ⟨b,vb,bx⟩
  exact comm
    (rb_shift_back p) (rb_shift_back q) ax ua bx vb

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- The second use of closure factors every nonblank axial position
    into one inverse-partner motion and one common motion. -/
theorem hs_cross_factor (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (all : hs_axis_closure Q e) (ea : Aligned Q e a) (na : ¬ Origin Q a) :
    ∃ A D r, sc_pair Q A (fun x y => A y x) ∧ sc_pair Q D D ∧ A e r ∧ D r a := by
  let S := fun x => ∃ A D r, sc_pair Q A (fun i j => A j i) ∧ sc_pair Q D D ∧ A e r ∧ D r x
  have idpair : sc_pair Q Eq (fun x y => y = x) := by
    refine hs_replace_partner sym (sc_refl Q) (rb_shift_back (sc_refl Q)) ?_
    intro x u v xu vx
    cases xu
    cases vx
    exact fun _ => Iff.rfl
  have init : S e := ⟨Eq,Eq,e,idpair,sc_refl Q,rfl,rfl⟩
  refine (all S init ?_ a ea).resolve_left na
  rintro H G h x z y ⟨A,D,r,p,d,er,rx⟩ xz (zy|yz)
  · have c := hs_cross_common sym comm h
    exact ⟨A,_,r,p,sc_join d c,er,x,rx,z,xz,zy⟩
  have t := hs_cross_inverse sym h
  have u := hs_compose_inverse sym comm p t
  obtain ⟨b,rb⟩ := t.1.1 r
  obtain ⟨v,bv⟩ := d.1.1 b
  have vy : SameRow Q v y := comm t d rb bv rx ⟨z,xz,yz⟩
  obtain ⟨C,c,sat⟩ := hs_expand_common sym d
  exact ⟨_,C,b,u,c,⟨r,er,rb⟩,sat _ _ _ bv vy⟩


/-- A factorization at the mark controls both legs everywhere.
    The first legs agree on outputs and the partners agree on inputs. -/
theorem hs_pair_faithful (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (p : sc_pair Q H G) (q : sc_pair Q A B) (ha : H e a) (aa : A e a) :
    (∀ {x u v}, H x u → A x v → SameRow Q u v) ∧
    (∀ {x y z}, G x z → B y z → SameRow Q x y) := by
  have both := pmv_of (sc_join p (rb_shift_back q))
  have ee : Chain H (fun i j => A j i) e e := ⟨a,ha,aa⟩
  constructor
  · intro x u v xu xv
    obtain ⟨t,tu⟩ := q.1.2.1 u
    have xt := rw_motion_fixed (x := x) (z := t) sym axes off both ee ⟨u,xu,tu⟩
    exact rw_pair_congr q tu xv (fun k => (xt k).symm)
  intro x y z xz yz
  exact rw_motion_other sym axes off both ee
    (show Chain G (fun i j => B j i) x y from ⟨z,xz,yz⟩)


/-- In the factorization H = D after A, the partner acts by D after
    the inverse of A. Forward crossing cancels A and backward crossing
    cancels D. The two resulting square laws hold on all input rows. -/
theorem hs_cross_squares (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (all : hs_axis_closure Q e) (ne : ¬ Origin Q e) (h : sc_pair Q H G) :
    ∃ A D, sc_pair Q A (fun i j => A j i) ∧ sc_pair Q D D ∧
      (∀ x z y, H x z → G z y → ∀ b v, D x b → D b v → SameRow Q v y) ∧
      (∀ x z y, H x z → G y z → ∀ b v, A x b → A b v → SameRow Q v y) := by
  obtain ⟨a,ea⟩ := h.1.1 e
  have al := (h.1.2.2 ea e).mp (rw_align (.inl rfl))
  obtain ⟨A,D,r,p,d,er,ra⟩ := hs_cross_factor sym comm all al
    (fun blank => ne ((sc_origin h ea).mpr blank))
  have m := sc_join p d
  have eq := hs_pair_faithful sym axes off h m ea ⟨r,er,ra⟩
  refine ⟨A,D,p,d,?_,?_⟩
  · intro x z y xz zy b v xb bv
    obtain ⟨u,xu⟩ := p.1.1 x
    obtain ⟨w,uw⟩ := d.1.1 u
    obtain ⟨q,bq⟩ := p.1.1 b
    have zw := eq.1 xz (show Chain A D x w from ⟨u,xu,uw⟩)
    have wq := comm p d xu uw xb bq
    obtain ⟨l,ly⟩ := m.2.1.2.1 y
    have zl := eq.2 zy ly
    have ql : SameRow Q q l := fun k => ((zw k).trans (wq k)).symm.trans (zl k)
    exact rw_pair_congr (sc_swap sym m)
      (show Chain (fun i j => A j i) D q v from ⟨b,bq,bv⟩) ly ql
  intro x z y xz yz b v xb bv
  obtain ⟨w,bw⟩ := d.1.1 b
  have zw := eq.1 xz (show Chain A D x w from ⟨b,xb,bw⟩)
  obtain ⟨l,lz⟩ := m.2.1.2.1 z
  have yl := eq.2 yz lz
  have lv := (ge_rows (sc_swap sym m) lz
    (show Chain (fun i j => A j i) D v w from ⟨b,bv,bw⟩)).mpr zw
  exact fun k => ((yl k).trans (lv k)).symm

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

/-- Represent the alternating functional of a fixed point by a contact
    direction. The direction is the conjugate of the second coordinate
    along e minus the conjugate of the first along f. -/
theorem hs_section_direction (w : rw_marked Q e o f M D P) (y : X) :
    ∃ j, ∀ {x z}, wa Q e f o x y z → ap_value Q e o x j z := by
  have g := an_group w
  obtain ⟨c,yc,_⟩ := ap_total w y e
  obtain ⟨d,yd,_⟩ := ap_total w y f
  obtain ⟨i,ri,_,ic,_⟩ := am_star_total w yc.1
  obtain ⟨l,rl,_,ld,_⟩ := am_star_total w yd.1
  obtain ⟨u,if',_⟩ := am_total w ri f
  obtain ⟨j,uj⟩ := g.reversible.onto u l
  refine ⟨j,?_⟩
  rintro x z ⟨a,b,c',d',p,q,xe,xf,ye,yf,ad,bc,zq⟩
  have xk := ah_right w xe (am_star_move w ld am_refl (ap_unique w yd yf))
    (am_one_right w rl) ad
  have xu := ah_right w xf (am_star_move w ic am_refl (ap_unique w yc ye)) if' bc
  obtain ⟨r,xj,_⟩ := ap_total w x j
  obtain ⟨m,qr⟩ := g.reversible.toProbeSum.total q r
  have mp := ap_unique w (ah_add_right w xu xj uj qr) xk
  exact ap_compat w xj am_refl am_refl (g.cancel qr (an_swap w zq) mp)


theorem hs_section_reverse (w : rw_marked Q e o f M D P) (x : X) :
    ∃ i, ∀ {y a}, wa Q e f o x y a → ap_value Q e o y i a := by
  have g := an_group w
  obtain ⟨j,h⟩ := hs_section_direction w x
  obtain ⟨i,ji,_⟩ := g.inverse j
  refine ⟨i,?_⟩
  intro y a area
  obtain ⟨b,ab,_⟩ := g.inverse a
  have yj := h (wa_flip w area ab)
  obtain ⟨c,yi,_⟩ := ap_total w y i
  obtain ⟨m,bc⟩ := g.reversible.toProbeSum.total b c
  have mo := ap_unique w (ah_add_right w yj yi ji bc) (ap_null w g.origin y)
  exact ap_compat w yi am_refl am_refl (g.cancel bc (an_swap w ab) mo)


/-- The converse to the scalar description. A contact of the area
    with any scalar can be represented on both sides by contact rows. -/
theorem hs_section_realize (w : rw_marked Q e o f M D P)
    (rt : Aligned Q e t) (read : ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t)) :
    hs_sections Q R := by
  have col : ∀ y, ∃ j, ∀ x, R x y ↔ Q x j := by
    intro y
    obtain ⟨i,h⟩ := hs_section_direction w y
    obtain ⟨j,m,_⟩ := am_total w rt i
    refine ⟨j,?_⟩
    intro x
    obtain ⟨a,p⟩ := wa_total w x y
    exact (read p).trans ((h p).2 m).symm
  have row : ∀ x, ∃ i, ∀ y, R x y ↔ Q y i := by
    intro x
    obtain ⟨j,h⟩ := hs_section_reverse w x
    obtain ⟨i,m,_⟩ := am_total w rt j
    refine ⟨i,?_⟩
    intro y
    obtain ⟨a,p⟩ := wa_total w x y
    exact (read p).trans ((h p).2 m).symm
  refine ⟨col,row,?_⟩
  intro x y line h
  obtain ⟨j,xj⟩ := col y
  obtain ⟨i,yi⟩ := row x
  obtain ⟨H,J,p,xy⟩ := rsl_orbit w (fun z => z j ((xj x).mp h))
    (fun z => z i ((yi y).mp h)) line
  obtain ⟨a,ea⟩ := p.1.1 e
  have mul : am_mul Q e o a x y := am_of p ea xy
  have zero := raq_scale_two w (wa_self w x) mul (am_zero_right w (ad_axis w mul))
  exact ra_origin w t ((read zero).mp h)


theorem hs_section_family (w : rw_marked Q e o f M D P) (rt : Aligned Q e t) :
    ∃ R, hs_sections Q R ∧ ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t) := by
  let R := fun x y => ∃ a, wa Q e f o x y a ∧ Q a t
  have read : ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t) := by
    intro x y a p
    exact ⟨fun ⟨b,q,h⟩ => (wa_unique w q p t).mp h,fun h => ⟨a,p,h⟩⟩
  exact ⟨R,hs_section_realize w rt read,read⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

/-- If u represents the oriented functional at x, then the oriented
    functional of u in the first position is the pairing against x. -/
theorem hs_section_dual (w : rw_marked Q e o f M D P)
    (j : ∀ {k r}, wa Q e f o k x r → ap_value Q e o k u r) (y : X) :
    ∃ m, wa Q e f o u y m ∧ ap_value Q e o y x m := by
  have g := an_group w
  obtain ⟨a,b,i,ra,rb,bf,ai⟩ := av_coordinates w x
  obtain ⟨c,d,l,rc,rd,df,cl⟩ := av_coordinates w y
  obtain ⟨xe,xf⟩ := ap_coordinates w ai bf ra
  obtain ⟨ye,yf⟩ := ap_coordinates w cl df rc
  obtain ⟨p,rp,ap,_⟩ := am_star_total w ra
  obtain ⟨q,rq,bq,_⟩ := am_star_total w rb
  obtain ⟨n,an,_⟩ := g.inverse a
  obtain ⟨r,pr,_⟩ := g.inverse p
  have nr := hs_sign_star w (sign := false) ap an pr
  have ue := ap_swap w (j (wa_second w xf)) bq
  have uf := ap_swap w (j (wa_flip w (wa_first w xe) an)) nr
  obtain ⟨s,cs,_⟩ := am_total w rc p
  obtain ⟨t,dt,_⟩ := am_total w rd q
  obtain ⟨k,ck,_⟩ := am_total w rc r
  obtain ⟨m,st⟩ := g.reversible.toProbeSum.total s t
  obtain ⟨v,mk⟩ := g.reversible.toProbeSum.total m k
  have sk := ag_distrib w pr cs ck (am_zero_right w rc)
  have vt := g.assoc (an_swap w st) sk mk (g.reversible.toProbeSum.zero g.origin t).2
  exact ⟨m,⟨q,r,c,d,t,k,ue,uf,ye,yf,ah_reverse w rq dt,ah_reverse w uf.1 ck,
    (ag_rows w am_refl am_refl vt).mp mk⟩,ap_formula w cl df ai bf ap bq cs dt st⟩


/-- The representing motion is a quarter turn on point rows.
    This uses the alternating functional in both orders. -/
theorem hs_section_twice (w : rw_marked Q e o f M D P)
    (j : ∀ {k r}, wa Q e f o k x r → ap_value Q e o k u r)
    (p : ∀ {k r}, wa Q e f o k u r → ap_value Q e o k v r) :
    IntrinsicSum Q x v o := by
  have g := an_group w
  obtain ⟨s,xv⟩ := g.reversible.toProbeSum.total x v
  have blank : Origin Q s := by
    intro k sk
    obtain ⟨a,h,kx⟩ := hs_section_dual w j k
    obtain ⟨b,ab,_⟩ := g.inverse a
    have ko := ah_add_right w kx (p (wa_flip w h ab)) xv ab
    exact g.origin e ((ap_contact ko).mp (w.1 _ _ sk))
  exact (ag_rows w am_refl am_refl ((am_is_zero w).mp blank)).mp xv


/-- Existence of an orthogonal contact symmetry. The reversal of the
    pairing and the square of the motion are conclusions. -/
theorem hs_perp_exists (w : rw_marked Q e o f M D P) :
    ∃ R, hs_perp_motion Q R ∧
      (∀ {x u v}, R x u → R u v → IntrinsicSum Q x v o) ∧
      ∀ {x y u v}, R x u → R y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a := by
  let J := fun x u => ∀ {k r}, wa Q e f o k x r → ap_value Q e o k u r
  have all : ∀ x, ∃ u, J x u := hs_section_direction w
  have twice : ∀ {x u v}, J x u → J u v → IntrinsicSum Q x v o :=
    fun h p => hs_section_twice w h p
  have onto : ∀ v, ∃ u, J u v := by
    intro v
    obtain ⟨x,vx,_⟩ := (an_group w).inverse v
    obtain ⟨u,xu⟩ := all x
    obtain ⟨t,ut⟩ := all u
    have tv := an_unique w (twice xu ut) (an_swap w vx)
    exact ⟨u,fun h => ap_compat w (ut h) am_refl tv am_refl⟩
  have flip : ∀ {x y u v}, J x u → J y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a := by
    intro x y u v xu yv a
    obtain ⟨b,h,xy⟩ := hs_section_dual w yv x
    have vu := xu h
    exact ⟨fun p => ap_compat w vu am_refl am_refl (ap_unique w xy p),
      fun p => ap_compat w xy am_refl am_refl (ap_unique w vu p)⟩
  refine ⟨J,⟨⟨all,onto,?_⟩,?_⟩,twice,flip⟩
  · intro x y u v xu yv
    obtain ⟨a,p,_⟩ := ap_total w x y
    exact (ap_contact p).trans ((ap_contact ((flip xu yv a).mp p)).symm.trans
      ⟨w.1 v u,w.1 u v⟩)
  intro x u xu y line yu
  obtain ⟨R,s,read⟩ := hs_section_family w am_unit
  obtain ⟨a,h⟩ := wa_total w y x
  exact s.2.2 y x line ((read h).mpr ((ap_contact (xu h)).mp yu))

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

theorem hs_section_step (w : rw_marked Q e o f M D P)
    (sec : ∃ t, ∀ a, S a y ↔ Q a t)
    (miss : ∀ a, Radial Q y a → ¬ S a y) (step : ev_step Q x y u) (h : S x y) :
    S u y := by
  obtain ⟨t,p⟩ := sec
  have xt := (p x).mp h
  have quiet : sx_quiet Q y t := fun a r ta => miss a r ((p a).mpr (w.1 _ _ ta))
  have tq := rsl_reverse w (fun z => z x (w.1 _ _ xt)) quiet
  exact (p u).mpr ((step t tq t (.inl rfl)).mp xt)


/-- Both elementary invariances follow from the incidences in the slices. -/
theorem hs_section_test (w : rw_marked Q e o f M D P) (s : hs_sections Q R) : ev_test Q R := by
  refine ⟨?_,?_,fun x _ h => (s.2.2 x x am_unit h).elim⟩
  · intro x y u step h
    refine hs_section_step w (S := R) (s.1 y) ?_ step h
    intro a r
    have back : Radial Q a y := by
      rcases r with eq|none
      · exact .inl eq.symm
      exact .inr (fun ⟨k,ak,yk⟩ => none ⟨k,yk,ak⟩)
    exact s.2.2 a y (rw_align back)
  intro x y v step h
  exact hs_section_step w (S := fun i j => R j i) (s.2.1 x)
    (fun a r => s.2.2 x a (rw_align r)) step h


/-- In a marked frame an entire admissible predicate is read by a
    single contact on the scalar line. This includes the empty predicate. -/
theorem hs_section_scalar (w : rw_marked Q e o f M D P) (s : hs_sections Q R) :
    ∃ t, Aligned Q e t ∧ ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t) := by
  obtain ⟨u,col⟩ := s.1 f
  obtain ⟨t,h,_⟩ := ap_total w u e
  refine ⟨t,h.1,?_⟩
  intro x y a area
  have sym (i j : X) : Q i j ↔ Q j i := ⟨w.1 i j,w.1 j i⟩
  have point := h.2 (am_one_right w (wa_aligned w area))
  have pivot := rsh_normal w area ((raq_tests w).mp (hs_section_test w s))
  exact pivot.trans ((col a).trans ((sym a u).trans (point.trans (sym t a))))

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

/-- Pull the second input of the original contact predicate through
    the motion. Surjectivity and contact preservation recover the other
    sections, including for relations with several names per image. -/
theorem hs_motion_sections (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R) :
    ∃ S, hs_sections Q S ∧ (∃ i j, S i j) ∧
      (∀ {y v}, R y v → ∀ x, S x y ↔ Q x v) ∧
      (∀ {x u}, R x u → ∀ y, S u y ↔ Q x y) := by
  rcases ag_classify w e with blank|⟨k,ek⟩
  · exact (am_one_live w ((am_is_zero w).mp blank)).elim
  exact hs_alt_sections w.1 ek h


/-- The square of every such symmetry is negation on rows. -/
theorem hs_motion_twice (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R)
    (xu : R x u) (uv : R u v) : IntrinsicSum Q x v o := by
  obtain ⟨S,s,_,col,row⟩ := hs_motion_sections w h
  obtain ⟨_,_,read⟩ := hs_section_scalar w s
  obtain ⟨z,xz,_⟩ := (an_group w).inverse x
  have zv : SameRow Q z v := by
    intro k
    obtain ⟨l,kl,_⟩ := (an_group w).inverse k
    obtain ⟨a,p,_⟩ := ap_total w z k
    have same := (ap_contact p).trans (ap_contact (hs_two_negatives w (an_swap w xz) kl p)).symm
    obtain ⟨b,g⟩ := wa_total w k u
    obtain ⟨c,bc,_⟩ := (an_group w).inverse b
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    have q := raq_scale_two w (wa_flip w g bc) ((an_left w en).mpr kl)
      ((an_left w en).mpr (an_swap w bc))
    have back := (read q).trans (read g).symm
    exact same.trans ((row xu l).symm.trans (back.trans
      ((col uv k).trans ⟨w.1 k v,w.1 v k⟩)))
  exact (ag_rows w am_refl zv am_refl).mp xz

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- Perpendicularity extends from the image to its entire line. -/
theorem hs_perp_line (rot : hs_perp_motion Q R) (xp : R x p)
    (pt : Aligned Q p t) : ¬ Q x t := by
  obtain ⟨u,ut⟩ := rot.1.right t
  exact rot.2 u t ut x ((ir_aligned rot.1 xp ut).mpr pt)


theorem hs_read_aligned (sym : ∀ x y, Q x y → Q y x)
    (h : Same Q f z y) (fi : Aligned Q f i) : Q i z ↔ Q i y := by
  obtain ⟨t,ft,ti⟩ := fi
  have eq : Q z i ↔ Q y i :=
    (rw_column sym ti).symm.trans ((h t ft).trans (rw_column sym ti))
  exact ⟨fun a => sym _ _ (eq.mp (sym _ _ a)),fun a => sym _ _ (eq.mpr (sym _ _ a))⟩


/-- An actual contact supplies the nonempty test needed for comparison. -/
theorem hs_parallel_read (sym : ∀ x y, Q x y → Q y x)
    (m : Generation.Parallel Q N) (xu : N x u) (yv : N y v)
    (s : Same Q k x y) : Q u k ↔ Q v k := by
  have live (h : ¬ Origin Q k) : Q u k ↔ Q v k :=
    (m.compare h xu yv).mp s k (.inl rfl)
  exact ⟨fun h => (live (fun z => z _ (sym _ _ h))).mp h,
    fun h => (live (fun z => z _ (sym _ _ h))).mpr h⟩


/-- Compare the two ends of the slide through the origin. The intermediate
    point z is a preimage of y. No uniqueness of representatives is used. -/
theorem hs_slide_swap (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e) (no : N n o)
    (h : sc_pair Q H G) (ea : H e a) (yb : H y b) (yv : R y v) (nk : R n k) :
    Q a v ↔ Q b k := by
  obtain ⟨z,zy⟩ := slide.toParallel.onto y
  obtain ⟨p,zp⟩ := rot.1.left z
  obtain ⟨i,ia⟩ := rot.1.right a
  obtain ⟨j,jb⟩ := rot.1.right b
  obtain ⟨c,cp⟩ := h.2.1.2.1 p
  have fi := (ir_aligned rot.1 fe ia).mpr ((h.1.2.2 ea e).mp (rw_align (.inl rfl)))
  have first : Q a v ↔ Q a p := (rot.1.edge ia yv).symm.trans
    ((hs_read_aligned sym (slide.along zy) fi).symm.trans (rot.1.edge ia zp))
  have oz : Same Q c o z := by
    intro t ct
    have pt := total_aligned_flip ((h.2.1.2.2 cp t).mp (total_aligned_flip (rw_align ct)))
    exact ⟨fun q => (zero t q).elim,fun q => (hs_perp_line rot zp pt q).elim⟩
  have middle : Q a p ↔ Q b p := (h.2.2 ea cp).symm.trans
    ((hs_parallel_read sym slide.toParallel oe zy oz).trans (h.2.2 yb cp))
  have yo : Same Q j y o := by
    intro t jt
    obtain ⟨d,td⟩ := rot.1.left t
    have bd := (ir_aligned rot.1 jb td).mp (rw_align jt)
    have dy := (h.1.2.2 yb d).mpr (total_aligned_flip bd)
    exact ⟨fun q => (rot.2 y v yv d dy ((rot.1.edge td yv).mp (sym _ _ q))).elim,
      fun q => (zero t q).elim⟩
  have zn : Q z j ↔ Q n j :=
    hs_parallel_read sym (parallel_reverse slide.toParallel) zy no yo
  have last : Q j z ↔ Q j n :=
    ⟨fun q => sym _ _ (zn.mp (sym _ _ q)),fun q => sym _ _ (zn.mpr (sym _ _ q))⟩
  exact first.trans (middle.trans ((rot.1.edge jb zp).symm.trans
    (last.trans (rot.1.edge jb nk))))


/-- The identity pair removes the unknown preimage of the origin. -/
theorem hs_slide_balance (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (h : sc_pair Q H G) (ea : H e a) (yb : H y b) (yv : R y v) (bt : R b t) :
    Q a v ↔ Q e t := by
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  obtain ⟨k,nk⟩ := rot.1.left n
  exact (hs_slide_swap sym rot fe zero slide oe no h ea yb yv nk).trans
    (hs_slide_swap sym rot fe zero slide oe no (sc_refl Q) rfl rfl bt nk).symm


/-- The slide predecessor and a point sent to f by R have the same
    row. This is the identity case of the two-ended comparison. -/
theorem hs_slide_preimage (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (no : N n o) (zf : R z f) : SameRow Q z n := by
  obtain ⟨k,nk⟩ := rot.1.left n
  have fk : SameRow Q f k := by
    intro y
    obtain ⟨v,yv⟩ := rot.1.left y
    exact (rot.1.edge fe yv).trans ((hs_slide_swap sym rot fe zero slide oe no
      (sc_refl Q) rfl rfl yv nk).trans ⟨sym _ _,sym _ _⟩)
  intro y
  obtain ⟨v,yv⟩ := rot.1.left y
  exact (rot.1.edge zf yv).trans ((fk v).trans (rot.1.edge nk yv).symm)

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- Transport of the inverse partner through the perpendicular motion.
    This calculation uses the two contact laws alone. -/
theorem hs_partner_read (sym : ∀ x y, Q x y → Q y x) (rot : hs_perp_motion Q R)
    (h : sc_pair Q H G) (xb : ir_push R (fun i j => G j i) x b)
    (yu : H y u) (yv : R y v) (ut : R u t) : Q b v ↔ Q x t := by
  obtain ⟨i,j,ix,jb,ji⟩ := xb
  exact (rot.1.edge jb yv).symm.trans (((sc_swap sym h).2.2 ji yu).trans (rot.1.edge ix ut))


/-- Agreement at e determines all rows. Only the axis and the existence
    of an outside point in the negative sense are used for faithfulness. -/
theorem hs_pencil_balance (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (h : sc_pair Q H G) (xa : H x a) (yu : H y u) (yv : R y v) (ut : R u t) :
    Q a v ↔ Q x t := by
  have other := ir_pair rot.1 (rb_shift_back (sc_swap sym h))
  obtain ⟨i,ei⟩ := h.1.1 e
  obtain ⟨j,ej⟩ := other.1.1 e
  have ij : SameRow Q i j := by
    intro k
    obtain ⟨l,lk⟩ := rot.1.right k
    obtain ⟨m,lm⟩ := h.1.1 l
    obtain ⟨n,mn⟩ := rot.1.left m
    exact (hs_slide_balance sym rot fe zero slide oe h ei lm lk mn).trans
      (hs_partner_read sym rot h ej lm lk mn).symm
  obtain ⟨C,p,sat⟩ := ge_saturate h
  obtain ⟨z,za⟩ := other.1.2.1 a
  have fixed := pmv_of (sc_join p (rb_shift_back other))
  have xz := rw_motion_fixed (x := x) (z := z) sym axes off fixed
    ⟨j,sat _ _ _ ei ij,ej⟩ ⟨a,sat _ _ _ xa (fun _ => Iff.rfl),za⟩
  exact (hs_partner_read sym rot h za yu yv ut).trans (xz t).symm


/-- Move the composite across the comparison once, then move its two
    factors separately. The opposite orders agree on every test. -/
theorem hs_pencil_commute (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (h : sc_pair Q H G) (m : sc_pair Q A B)
    (xa : H x a) (ab : A a b) (xc : A x c) (cd : H c d) :
    SameRow Q b d := by
  intro k
  obtain ⟨y,yk⟩ := rot.1.right k
  obtain ⟨p,yp⟩ := h.1.1 y
  obtain ⟨q,pq⟩ := rot.1.left p
  obtain ⟨i,pi⟩ := m.1.1 p
  obtain ⟨j,ij⟩ := rot.1.left i
  have both : Q b k ↔ Q x j := hs_pencil_balance sym rot fe zero slide oe axes off
    (sc_join h m) ⟨a,xa,ab⟩ ⟨p,yp,pi⟩ yk ij
  have left := hs_pencil_balance sym rot fe zero slide oe axes off h cd yp yk pq
  have right := hs_pencil_balance sym rot fe zero slide oe axes off m xc pi pq ij
  exact both.trans (left.trans right).symm


/-- Give one relation all the output names in each of its rows. The same
    representative works for every pair and every destination. -/
theorem hs_pencil_paths (sym : ∀ x y, Q x y → Q y x)
    (comm : hs_pair_order Q)
    (p : sc_pair Q P T) :
    ∃ U, sc_pair Q U T ∧ (∀ x y, P x y → U x y) ∧
      ∀ A B a, sc_pair Q A B → A e a → op_path U A B e a := by
  obtain ⟨U,pair,sat⟩ := ge_saturate p
  have inc : ∀ x y, P x y → U x y := fun _ _ h => sat _ _ _ h (fun _ => Iff.rfl)
  refine ⟨U,pair,inc,?_⟩
  intro A B a m ea
  obtain ⟨b,be⟩ := m.2.1.2.1 e
  obtain ⟨c,bc⟩ := p.1.1 b
  obtain ⟨z,cz⟩ := m.1.1 c
  obtain ⟨d,da⟩ := m.2.1.2.1 a
  obtain ⟨i,bi⟩ := m.1.1 b
  obtain ⟨j,ij⟩ := m.2.1.1 i
  have ja := comm m (sc_swap sym m)
    bi ij be ea
  have idrow := rw_pair_congr (rb_shift_back (sc_swap sym m)) ij da ja
  obtain ⟨u,iu⟩ := p.1.1 i
  obtain ⟨v,dv⟩ := p.1.1 d
  have uz := comm m p bi iu bc cz
  have uv := rw_pair_congr p iu dv idrow
  exact ⟨b,c,d,z,be,inc _ _ bc,cz,da,sat _ _ _ dv (fun k => (uv k).symm.trans (uz k))⟩


theorem hs_pencil_axes (zero : Origin Q o)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a) {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  rcases roots a al with oa|⟨H,J,i,m,ei,ia⟩
  · exact .inl (fun k => ⟨fun h => (zero k h).elim,fun h => (oa k h).elim⟩)
  exact .inr ⟨_,_,pmv_join m m,i,ei,ia⟩


/-- The closed paths in the old grid need no separate input. -/
theorem hs_order_grid (sym : ∀ x y, Q x y → Q y x)
    (comm : hs_pair_order Q) (zero : Origin Q o)
    (off : ¬ ∀ y, Aligned Q e y)
    (phase : ∃ P T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a) :
    ∃ U, dc_grid Q e o U := by
  obtain ⟨P,T,i,j,p,ei,je,sep⟩ := phase
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a :=
    fun al => hs_pencil_axes zero roots al
  obtain ⟨U,pair,inc,paths⟩ := hs_pencil_paths (e := e) sym comm
    (rw_motion_reflect sym axes off p)
  refine ⟨U,⟨T,i,j,pmv_of pair,inc _ _ ei,je,sep⟩,?_⟩
  intro a al
  rcases roots a al with oa|⟨H,J,k,m,ek,ka⟩
  · exact .inl (fun l => ⟨fun h => (oa l h).elim,fun h => (zero l h).elim⟩)
  exact .inr ⟨H,J,k,m,ek,ka,paths _ _ a (rw_motion_reflect sym axes off (pmv_join m m))
    ⟨k,ek,ka⟩⟩


theorem hs_pencil_grid (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (off : ¬ ∀ y, Aligned Q e y)
    (phase : ∃ P T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a) :
    ∃ U, dc_grid Q e o U := by
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a :=
    fun al => hs_pencil_axes zero roots al
  have comm : hs_pair_order Q := by
    intro H G A B x a b c d h p xa ab xc cd
    exact hs_pencil_commute sym rot fe zero slide oe axes off h p xa ab xc cd
  exact hs_order_grid sym comm zero off phase roots

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- Products of two squares can be expressed as a square. Saturate
    only the final motion so that the destination name is exact. -/
theorem hs_compose_squares (comm : hs_pair_order Q)
    (p : sc_pair Q A B) (h : sc_pair Q H G)
    (ei : A e i) (ix : A i x) (xb : H x b) (bv : H b v) (vy : SameRow Q v y) :
    ∃ U V t, sc_pair Q U V ∧ U e t ∧ U t y := by
  obtain ⟨t,it⟩ := h.1.1 i
  obtain ⟨q,tq⟩ := p.1.1 t
  obtain ⟨w,qw⟩ := h.1.1 q
  have qb := comm h p it tq ix xb
  have wv := rw_pair_congr h qw bv qb
  obtain ⟨U,m,sat⟩ := ge_saturate (sc_join p h)
  exact ⟨U,_,t,m,sat _ _ _ ⟨i,ei,it⟩ (fun _ => Iff.rfl),
    sat _ _ _ ⟨q,tq,qw⟩ (fun k => (wv k).trans (vy k))⟩


/-- The third use of closure is on the class of actual square
    destinations. No length or word of moves is supplied. -/
theorem hs_order_roots (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (comm : hs_pair_order Q)
    (off : ¬ ∀ y, Aligned Q e y) (ne : ¬ Origin Q e) (all : hs_axis_closure Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i a := by
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_closure_axes zero sym all al
  let S := fun x => ∃ A B i, sc_pair Q A B ∧ A e i ∧ A i x
  have init : S e := ⟨Eq,Eq,e,sc_refl Q,rfl,rfl⟩
  refine all S init ?_
  rintro H G h x z y ⟨A,B,i,p,ei,ix⟩ xz leg
  obtain ⟨U,D,u,d,forward,backward⟩ :=
    hs_cross_squares sym comm axes off all ne h
  rcases leg with zy|yz
  · obtain ⟨b,xb⟩ := d.1.1 x
    obtain ⟨v,bv⟩ := d.1.1 b
    exact hs_compose_squares comm p d ei ix xb bv
      (forward x z y xz zy b v xb bv)
  obtain ⟨b,xb⟩ := u.1.1 x
  obtain ⟨v,bv⟩ := u.1.1 b
  exact hs_compose_squares comm p u ei ix xb bv
    (backward x z y xz yz b v xb bv)


/-- In the geometric frame, the commutation used above is a consequence
    of the two prescribed motions and the first application of closure. -/
theorem hs_closure_roots (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (off : ¬ ∀ y, Aligned Q e y) (ne : ¬ Origin Q e) (all : hs_axis_closure Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i a := by
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_closure_axes zero sym all al
  refine hs_order_roots sym zero ?_ off ne all
  intro H G A B x a b c d h m xa ab xc cd
  exact hs_pencil_commute sym rot fe zero slide oe axes off h m xa ab xc cd


/-- A double step reaches its endpoint by crossing once each way.
    This direction needs only contact symmetry and the square witnesses. -/
theorem hs_roots_close (sym : ∀ x y, Q x y → Q y x)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i a) :
    hs_axis_closure Q e := by
  intro S se stable a al
  rcases roots a al with blank|⟨H,G,i,h,ei,ia⟩
  · exact .inl blank
  obtain ⟨b,bi⟩ := h.2.1.2.1 i
  have sb := stable H G h e i b se ei (.inr bi)
  exact .inr (stable G H (sc_swap sym h) b i a sb bi (.inl ia))


/-- Exact strength of the closure clause prior to field recovery. -/
theorem hs_closure_iff (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (off : ¬ ∀ y, Aligned Q e y) (ne : ¬ Origin Q e) :
    hs_axis_closure Q e ↔
      ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a := by
  constructor
  · intro all a al
    rcases hs_closure_roots sym rot fe zero slide oe off ne all a al with blank|⟨H,G,i,h,ei,ia⟩
    · exact .inl blank
    exact .inr ⟨H,G,i,pmv_of h,ei,ia⟩
  intro roots
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_pencil_axes zero roots al
  apply hs_roots_close sym
  intro a al
  rcases roots a al with blank|⟨H,G,i,h,ei,ia⟩
  · exact .inl blank
  exact .inr ⟨H,G,i,rw_motion_reflect sym axes off h,ei,ia⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- The conjugate of the inverse partner has the same rows as the
    motion. If the two original motions also agree at e after inversion,
    the motion commutes with the perpendicular symmetry on every row. -/
theorem hs_root_commutes (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (h : sc_pair Q H G) (ei : H e i) (je : G j e) (ij : SameRow Q i j)
    (xu : H x u) (xv : R x v) (ut : R u t) (vs : H v s) :
    SameRow Q t s := by
  obtain ⟨C,p,sat⟩ := ge_saturate h
  have m := pmv_of (sc_join p (sc_swap sym h))
  intro z
  obtain ⟨a,za⟩ := h.1.1 z
  obtain ⟨b,ab⟩ := h.2.1.1 a
  have zb := rw_motion_fixed (x := z) (z := b) sym axes off m
    ⟨j,sat _ _ _ ei ij,je⟩ ⟨a,sat _ _ _ za (fun _ => Iff.rfl),ab⟩
  have move := hs_pencil_balance sym rot fe zero slide oe axes off h za xu xv ut
  have av : Q a v ↔ Q v a := ⟨sym _ _,sym _ _⟩
  have zt : Q t z ↔ Q z t := ⟨sym _ _,sym _ _⟩
  exact zt.trans (move.symm.trans (av.trans ((h.2.2 vs ab).trans (rw_column sym zb).symm)))


theorem hs_turn_same (g : Bridge Q Q R) (ka : R k a)
    (xu : R x u) (yv : R y v) (s : Same Q k x y) : Same Q a u v := by
  intro t at'
  obtain ⟨l,lt,_,kl⟩ := g.flip.ray ka at'
  exact (g.edge xu lt).symm.trans ((s l kl).trans (g.edge yv lt))


theorem hs_pair_same (sym : ∀ x y, Q x y → Q y x)
    (h : sc_pair Q H G) (xu : H x u) (yv : H y v) (s : Same Q k u v) :
    Same Q k x y := by
  intro t kt
  obtain ⟨l,tl⟩ := h.2.1.1 t
  have kl := (h.2.1.2.2 tl k).mp (rw_align kt)
  have eq := (rw_same sym).mpr s l (rw_line.mpr kl)
  exact (h.2.2 xu tl).trans (eq.trans (h.2.2 yv tl).symm)


/-- A point in contact with any axial representative has a contact
    on its own line. Only contacts at the chosen mark require a turn. -/
theorem hs_contact_on_line (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (ek : Aligned Q e k) (ke : Q k e)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (xk : Q x k) : ∃ u, Aligned Q x u ∧ Q x u := by
  obtain ⟨A,B,m,ea⟩ := (axes ek).resolve_left (fun ok => zero e ((ok e).mpr ke))
  have p := rw_motion_reflect sym axes off m
  obtain ⟨y,yx⟩ := p.2.1.2.1 x
  have ye := ((sc_swap sym p).2.2 yx ea).mpr xk
  obtain ⟨a,V,g,ya,al⟩ := turn y ye
  have live := fun z : Origin Q a => (g.origin ya).mpr z e ye
  obtain ⟨U,W,h,eu⟩ := (axes al).resolve_left
    (fun oa => live (fun t q => zero t ((oa t).mpr q)))
  have pair := rw_motion_reflect sym axes off h
  obtain ⟨t,kt⟩ := pair.2.1.1 k
  have at' := total_aligned_flip ((pair.1.2.2 eu t).mp
    (total_aligned_flip ((pair.2.1.2.2 kt e).mp ek)))
  obtain ⟨l,lt⟩ := g.right t
  have yl := (ir_aligned g ya lt).mpr at'
  have hit := (g.edge ya lt).mpr ((pair.2.2 eu kt).mp (sym _ _ ke))
  obtain ⟨u,lu⟩ := p.1.1 l
  have ux := (p.2.1.2.2 yx u).mp (total_aligned_flip ((p.1.2.2 lu y).mp yl))
  exact ⟨u,total_aligned_flip ux,((sc_swap sym p).2.2 yx lu).mp hit⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- Compare a translated point of the transverse line with any point
    sharing its two readings. Only this one corner needs separation. -/
theorem hs_corner_row (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (ek : Aligned Q e k) (ke : Q k e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ed : R e d) (m : sc_pair Q A B) (df : A d f)
    (h : sc_pair Q H G) (fb : H f b) (bx : N b x)
    (ey : Same Q e e y) (by' : Same Q f b y) : SameRow Q x y := by
  obtain ⟨c,cy⟩ := slide.toParallel.onto y
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have oc := (slide.toParallel.compare ne oe cy).mpr ey
  have fc : Aligned Q f c := by
    obtain ⟨l,lc⟩ := rot.1.right c
    have quiet : sx_quiet Q f l := rr_quiet rot.1.flip fe lc
      (fun t et ct => zero t ((oc t et).mpr ct))
    have el := (cover l).resolve_left (fun ⟨t,ft,lt⟩ => quiet t ft lt)
    have dc := (ir_aligned rot.1 ed lc).mp el
    exact total_aligned_flip ((m.1.2.2 df c).mp (total_aligned_flip dc))
  have bc := total_aligned_flip ((h.1.2.2 fb c).mp (total_aligned_flip fc))
  obtain ⟨s,sk⟩ := rot.1.right k
  obtain ⟨t,st⟩ := h.2.1.1 s
  have ft := (h.2.1.2.2 st f).mp ((ir_aligned rot.1 fe sk).mpr ek)
  have bt := (h.2.2 fb st).mp ((rot.1.edge fe sk).mpr (sym _ _ ke))
  have yt := ((rw_same sym).mpr by' t (rw_line.mpr ft)).mp bt
  have ct := ((rw_same sym).mpr (slide.along cy) t (rw_line.mpr ft)).mpr yt
  have row := (rw_line.mpr bc).resolve_right (fun none => none ⟨t,bt,ct⟩)
  exact pmx_row sym (pmx_of slide.toParallel) bx cy row


/-- If H agrees at the mark with the inverse of its partner, it
    commutes with R. On the translated corner this forces H and R
    themselves to agree, contradicting the contact on that line. -/
theorem hs_root_separates (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (ek : Aligned Q e k) (ke : Q k e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (ed : R e d) (da : R d a) (m : sc_pair Q A B) (df : A d f)
    (h : sc_pair Q H G) (ei : H e i) (ia : H i a) (je : G j e) :
    ¬ SameRow Q i j := by
  intro ij
  obtain ⟨b,fb⟩ := h.1.1 f
  obtain ⟨p,bp⟩ := rot.1.left b
  have pi := hs_root_commutes sym rot fe zero slide oe axes off h ei je ij fb fe bp ei
  obtain ⟨r,br⟩ := h.1.1 b
  obtain ⟨s,rs⟩ := rot.1.left r
  obtain ⟨l,pl⟩ := h.1.1 p
  have sl := hs_root_commutes sym rot fe zero slide oe axes off h ei je ij br bp rs pl
  have la := rw_pair_congr h pl ia pi
  have dr : SameRow Q d r := by
    intro t
    obtain ⟨u,tu⟩ := rot.1.left t
    exact (rot.1.edge da tu).trans (((sl u).trans (la u)).symm.trans (rot.1.edge rs tu).symm)
  obtain ⟨x,bx⟩ := slide.toParallel.total b
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have ob : Same Q e o b := by
    have qb := oc_quiet sym h fb (fun t et => hs_perp_line rot fe (rw_align et))
    exact fun t et => ⟨fun q => (zero t q).elim,fun q => (qb t et q).elim⟩
  have ex := (slide.toParallel.compare ne oe bx).mp ob
  obtain ⟨v,xv⟩ := rot.1.left x
  obtain ⟨y,yv⟩ := h.1.2.1 v
  have pv := hs_turn_same rot.1 fe bp xv (slide.along bx)
  have ey : Same Q e e y :=
    hs_pair_same sym h ei yv (fun t et => (pi t).symm.trans (pv t et))
  have dv := rsl_read sym m df (hs_turn_same rot.1 ed ed xv ex)
  have by' : Same Q f b y :=
    hs_pair_same sym h br yv (fun t ft => (dr t).symm.trans (dv t ft))
  have xy := hs_corner_row sym rot fe zero slide oe ek ke cover ed m df h fb bx ey by'
  have xk := ((rw_same sym).mpr ex k (rw_line.mpr ek)).mp (sym _ _ ke)
  obtain ⟨u,xu,hit⟩ := hs_contact_on_line sym zero axes off ek ke turn xk
  obtain ⟨t,ut,tx⟩ := total_aligned_flip xu
  have uy : Aligned Q u y := ⟨t,ut,fun q => (tx q).trans (xy q)⟩
  exact hs_perp_line rot xv (total_aligned_flip ((h.1.2.2 yv u).mp uy)) hit


/-- The separating pair comes from a square root of R² at the mark.
    No fourth-power law, ordering, field, or complex label is assumed. -/
theorem hs_phase_forced (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (ek : Aligned Q e k) (ke : Q k e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a) :
    ∃ P T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j := by
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  obtain ⟨d,ed⟩ := rot.1.left e
  obtain ⟨a,da⟩ := rot.1.left d
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  obtain ⟨z,zf⟩ := rot.1.right f
  have zn := hs_slide_preimage sym rot fe zero slide oe no zf
  have ez := (cover z).resolve_left (fun ⟨t,ft,zt⟩ =>
    zero t ((slide.along no t ft).mp ((zn t).mp zt)))
  have nz : ¬ Origin Q z := fun q => ne ((rot.1.origin fe).mp ((rot.1.origin zf).mp q))
  obtain ⟨U,V,g,ez'⟩ := (axes ez).resolve_left
    (fun oz => nz (fun t h => zero t ((oz t).mpr h)))
  have m := ir_pair rot.1 (rw_motion_reflect sym axes off g)
  have df : ir_push R U d f := ⟨e,z,ed,zf,ez'⟩
  have fd := (m.1.2.2 df f).mpr (rw_align (.inl rfl))
  have ea := (ir_aligned rot.1 fe da).mp fd
  have na : ¬ Origin Q a := fun q => ne ((rot.1.origin ed).mpr ((rot.1.origin da).mpr q))
  obtain ⟨H,G,i,p,ei,ia⟩ := (roots a ea).resolve_left na
  have h := rw_motion_reflect sym axes off p
  obtain ⟨j,je⟩ := h.2.1.2.1 e
  exact ⟨H,G,i,j,p,ei,je,hs_root_separates sym rot fe zero slide oe axes off
    ek ke cover turn ed da m df h ei ia je⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- On the e line, the f tests are empty. This needs the perpendicular
    motion and the paired action, but no arithmetic or cyclic paths. -/
theorem hs_axis_quiet (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (ex : Aligned Q e x) : sx_quiet Q f x := by
  rcases axes ex with ox|⟨H,J,p,ex'⟩
  · exact fun t _ h => zero t ((ox t).mpr h)
  exact oc_quiet sym (rw_motion_reflect sym axes off p) ex'
    (fun t ft et => rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))


/-- Derive the corresponding split on the other axis by transport. -/
theorem hs_axis_split (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (u : X) :
    (∃ t, Radial Q e t ∧ Q u t) ∨ sx_quiet Q e u := by
  obtain ⟨b,bu⟩ := rot.1.right u
  rcases cover b with ⟨t,ft,bt⟩|eb
  · obtain ⟨v,tv,_,ev⟩ := rot.1.ray fe ft
    exact .inl ⟨v,ev,(rot.1.edge bu tv).mp bt⟩
  exact .inr (rr_quiet rot.1 fe bu (hs_axis_quiet sym rot fe zero axes off eb))


/-- Match the chosen axial contact to a preimage of the origin under
    the slide. Saturation ensures that the origin itself is fixed. -/
theorem hs_match_slide (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ek : Aligned Q e k) (ke : Q k e) :
    ∃ A B, sc_pair Q A B ∧ A o o ∧ Chain A N k o := by
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => zero t ((slide.along no t ft).mp nt))
  obtain ⟨H,J,p,ek'⟩ := (axes ek).resolve_left (fun ok => zero e ((ok e).mpr ke))
  have live : ¬ SameRow Q o n := by
    intro onrow
    have eo := pmx_row sym (pmx_of slide.toParallel) oe no onrow
    exact ne (fun t h => zero t ((eo t).mp h))
  obtain ⟨U,V,m,en'⟩ := (axes en).resolve_left live
  have ab := sc_join (rb_shift_back (rw_motion_reflect sym axes off p))
    (rw_motion_reflect sym axes off m)
  obtain ⟨A,pair,sat⟩ := ge_saturate ab
  obtain ⟨v,ov⟩ := ab.1.1 o
  have zv := (sc_origin ab ov).mp zero
  have vo : SameRow Q v o := fun t => ⟨fun q => (zv t q).elim,fun q => (zero t q).elim⟩
  exact ⟨A,_,pair,sat _ _ _ ov vo,n,sat _ _ _ ⟨e,ek',en'⟩ (fun _ => Iff.rfl),no⟩


/-- A slide need not itself be the old shift. Precompose it with the
    paired line motion matching the axial contact to the incoming row. -/
theorem hs_access_step (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (line : ∀ u, Aligned Q e u → sx_quiet Q f u)
    (cuts : ∀ u, (∃ t, Radial Q e t ∧ Q u t) ∨ sx_quiet Q e u)
    (ek : Aligned Q e k) (ke : Q k e) :
    ∃ M, pmx_map Q M ∧ M o e ∧ rw_step Q e f M := by
  obtain ⟨A,B,p,oo,ko⟩ := hs_match_slide sym zero slide oe axes off cover ek ke
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have s := sx_graph sym zero ne
  have m := chain_parallel (parallel_under s.reverse (sc_link sym s p).parallel) slide.toParallel
  refine ⟨Chain A N,pmx_of m,⟨o,oo,oe⟩,?_⟩
  intro x u xu
  rcases cuts u with hit|quiet
  · exact .inl hit
  have uo : Same Q e u o := fun t et =>
    ⟨fun h => (quiet t et h).elim,fun h => (zero t h).elim⟩
  have xe := ((m.compare ne xu ko).mpr uo e (.inl rfl)).mpr ke
  refine .inr ⟨xe,?_⟩
  rcases cover u with ⟨t,ft,ut⟩|eu
  · obtain ⟨a,V,d,xa,ea⟩ := turn x xe
    exact .inr ⟨t,a,V,ft,ut,d,xa,ea⟩
  obtain ⟨y,xy,yu⟩ := xu
  have qu := line u eu
  have ey := (cover y).resolve_left (fun ⟨t,ft,yt⟩ => qu t ft ((slide.along yu t ft).mp yt))
  exact .inl ((p.1.2.2 xy e).mpr ey)


theorem hs_rebuild_step (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (ek : Aligned Q e k) (ke : Q k e) :
    ∃ M, pmx_map Q M ∧ M o e ∧ rw_step Q e f M := by
  exact hs_access_step sym zero slide oe axes off cover turn
    (fun _ => hs_axis_quiet sym rot fe zero axes off)
    (hs_axis_split sym rot fe zero axes off cover) ek ke


/-- The old shift and the entire path grid can be constructed together.
    This direction never uses a marked chart or a scalar theorem. -/
theorem hs_frame_restore (frame : hs_frame_input Q e o f R N) :
    ∃ M P, il_raw Q e o f M P := by
  obtain ⟨⟨sym,zero,level,rot,fe,slide,oe,cover,turn⟩,closed⟩ := frame
  have contact : ∃ k, Aligned Q e k ∧ Q k e := by
    rcases level with ee|⟨n,no,ne⟩
    · exact ⟨e,rw_align (.inl rfl),ee⟩
    exact ⟨n,(cover n).resolve_left (fun ⟨t,ft,nt⟩ => zero t ((slide.along no t ft).mp nt)),ne⟩
  obtain ⟨k,ek,ke⟩ := contact
  have quiet : sx_quiet Q e f := fun t et => hs_perp_line rot fe (rw_align et)
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z k (sym _ _ ke)
  have off := ge_off sym nf quiet
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have roots := (hs_closure_iff sym rot fe zero slide oe off ne).mp closed
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a :=
    fun al => hs_pencil_axes zero roots al
  obtain ⟨M,m,me,step⟩ := hs_rebuild_step sym rot fe zero slide oe axes off cover turn ek ke
  have phase := hs_phase_forced sym rot fe zero slide oe axes off ek ke cover turn roots
  obtain ⟨P,grid⟩ := hs_pencil_grid sym rot fe zero slide oe off phase roots
  exact ⟨M,P,sym,m,me,quiet,nf,step,grid⟩

end
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
open Concise.ContactInput (edgeReturn)

/-- The perpendicular symmetry may use a different representative of
    the transverse direction. Transfer the empty tests along its orbit. -/
theorem hs_frame_cover (w : rw_marked Q e o f M D P)
    (rot : hs_perp_motion Q R) (ge : R a e) (x : X) :
    (∃ t, Radial Q a t ∧ Q x t) ∨ Aligned Q e x := by
  have zero := ra_origin w
  have na : ¬ Origin Q a := fun z => pmx_live w.1 (ra_step w) ((rot.1.origin ge).mp z)
  rcases rsl_test w na x with hit|quiet
  · exact .inl hit
  have fa := (rsl_reverse_line w a).mp (fun t et => hs_perp_line rot ge (rw_align et))
  obtain ⟨U,V,p,fa'⟩ := rsl_orbit w (rsl_nf w) na fa
  have ox : Same Q a o x := fun t at' =>
    ⟨fun q => (zero t q).elim,fun q => (quiet t at' q).elim⟩
  have s := rsl_read w.1 (rb_shift_back p) fa' ox
  exact .inr ((rs_line w zero x).mp (fun t ft xt => zero t ((s t ft).mpr xt)))


/-- Relative to any recovered chart the same incoming row represents
    the additive opposite, even if the proposed mark has the wrong size. -/
theorem hs_slide_opposite (w : rw_marked Q a b c M D P)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e) (no : N n o) : IntrinsicSum Q e n b := by
  obtain ⟨z,zf⟩ := rot.1.right f
  have zn := hs_slide_preimage w.1 rot fe zero slide oe no zf
  exact (ag_rows w am_refl zn am_refl).mp (an_swap w (hs_motion_twice w rot zf fe))


/-- The mark is admissible precisely when it contacts itself or a
    predecessor of the origin. Either test uses just the original Q. -/
theorem hs_slide_level (w : rw_marked Q a b c M D P)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e) :
    rw_at Q e ↔ Q e e ∨ ∃ n, N n o ∧ Q n e := by
  apply Iff.trans ((un_mark_norm w).trans (un_level w))
  constructor
  · rintro (ee|⟨x,ex,xe⟩)
    · exact .inl ee
    obtain ⟨n,no⟩ := slide.toParallel.onto o
    have xn := an_unique w ex (hs_slide_opposite w rot fe zero slide oe no)
    exact .inr ⟨n,no,(xn e).mp xe⟩
  rintro (ee|⟨n,no,ne⟩)
  · exact .inl ee
  exact .inr ⟨n,hs_slide_opposite w rot fe zero slide oe no,ne⟩


/-- Conversely, the marked development supplies all inputs on Q.
    Only this direction invokes the recovered perpendicular motion. -/
theorem hs_frame_supply (w : rw_marked Q e o f M D P) :
    ∃ a R N, hs_frame_input Q e o a R N := by
  have zero := ra_origin w
  obtain ⟨R,rot,_⟩ := hs_perp_exists w
  obtain ⟨a,ae⟩ := rot.1.right e
  have na : ¬ Origin Q a := fun z => pmx_live w.1 (ra_step w) ((rot.1.origin ae).mp z)
  have same : Same Q a o e := by
    intro t at'
    exact ⟨fun h => (zero t h).elim,fun h =>
      (rot.2 a e ae t (total_aligned_flip (rw_align at')) (w.1 _ _ h)).elim⟩
  obtain ⟨N,slide,oe⟩ := ra_slides w a na o e same
  have grid := w.2.2.2.2.2.2.2
  have level := (hs_slide_level w rot ae zero slide oe).mp ⟨o,f,M,D,P,w⟩
  refine ⟨a,R,N,⟨w.1,zero,level,rot,ae,slide,oe,hs_frame_cover w rot ae,
    fun x _ => rs_turns w zero x⟩,hs_roots_close w.1 ?_⟩
  intro x ex
  rcases grid.2 x ex with xo|⟨H,J,i,_,_,pair,ei,ix,_⟩
  · exact .inl (fun t h => zero t ((xo t).mp h))
  exact .inr ⟨H,J,i,am_exact w pair,ei,ix⟩


/-- Equivalence is on the same binary relation. It does not identify
    individual choices of witnesses in the two presentations. -/
theorem hs_frame_iff : edgeReturn Q ↔ ∃ e o f R N, hs_frame_input Q e o f R N := by
  constructor
  · intro h
    obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp (ce_rows.mp h)
    exact ⟨e,o,hs_frame_supply w⟩
  rintro ⟨e,o,f,R,N,frame⟩
  obtain ⟨M,P,raw⟩ := hs_frame_restore frame
  exact ce_literal.mpr ⟨e,o,f,M,ce_iff.mpr ⟨P,raw⟩⟩


/-- The test identifies exactly those marks supporting a returned pair.
    The auxiliary marking introduced through edgeReturn need not use e. -/
theorem hs_frame_support :
    (∃ o f R N, hs_frame_input Q e o f R N) ↔ ∃ K L, rax_solution Q e K L := by
  apply Iff.trans _ un_support
  constructor
  · rintro ⟨o,f,R,N,frame⟩
    have h := hs_frame_iff.mpr ⟨e,o,f,R,N,frame⟩
    obtain ⟨a,b,c,M,D,P,w⟩ := rw_literal.mp (ce_rows.mp h)
    obtain ⟨_,zero,level,rot,fe,slide,oe,_⟩ := frame.1
    exact (hs_slide_level w rot fe zero slide oe).mpr level
  rintro ⟨o,f,M,D,P,w⟩
  exact ⟨o,hs_frame_supply w⟩

end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

-- Recording
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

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
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

-- Fold
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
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

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

-- RHNodes
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d x y z t s q u v k m n j : X}
variable {K L : X → X → X → Prop}
variable {r h g p l : X}

theorem denominator_cube (w : rw_marked Q e o f M D P)
    (rd : Aligned Q e d) : ∃ j, hs_cube Q e o d j ∧ Aligned Q e j := by
  obtain ⟨i,di,_⟩ := am_total w rd d
  obtain ⟨j,dj,_⟩ := am_total w rd i
  exact ⟨j,⟨i,di,dj⟩,am_closed w dj (am_closed w di rd)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHWordCube
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

theorem cube_input (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o a r) : Aligned Q e a ∧ Aligned Q e r := by
  obtain ⟨_,aa,at'⟩ := h
  exact ⟨ad_axis w aa,am_closed w at' (am_closed w aa (ad_axis w aa))⟩


theorem cube_positive (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o a r) (pa : ro_positive Q e o a) : ro_positive Q e o r := by
  have nr := fun z => pa.2 ((hs_cube_zero w h).mp z)
  obtain ⟨_,aa,at'⟩ := h
  exact ⟨ro_product w pa.1 (ro_product w pa.1 pa.1 aa) at',nr⟩


theorem cube_same (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o a x) (g : hs_cube Q e o a y) : SameRow Q x y := by
  obtain ⟨_,aa,ax⟩ := h
  obtain ⟨_,bb,by'⟩ := g
  exact am_congr w ax by' am_refl (am_congr w aa bb am_refl am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHKernelDiagonal
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

theorem compact_positive (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o true e x e x a) : ro_positive Q e o a := by
  obtain ⟨_,_,xx,st,sum⟩ := (hs_affine w).mp h
  exact ro_rise w (ro_diag w xx) (ro_unit w)
    (an_swap w ((ag_rows w am_refl (am_rev st) am_refl).mp sum))


theorem compact_entries (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    (∀ x y z, K x y z → Aligned Q e z) ∧
    (∀ x y a b, K x y a → K x y b → SameRow Q a b) ∧
    ∀ x, ∃ d, K x x d ∧ ro_positive Q e o d := by
  refine ⟨?_,?_,?_⟩
  · intro x y z h
    obtain ⟨_,_,cube⟩ := (hs_compact w).mp ((k' x y z).mp h)
    exact (cube_input w cube).2
  · intro x y a b ha hb
    obtain ⟨_,_,uniq⟩ := (ac_total w x y).1
    exact am_trans (uniq a ((k' x y a).mp ha)) (am_rev (uniq b ((k' x y b).mp hb)))
  intro x
  obtain ⟨_,xx⟩ := hs_total w true am_unit am_unit x x
  obtain ⟨d,cube,_⟩ := denominator_cube w (hs_axis w xx)
  exact ⟨d,(k' _ _ _).mpr ((hs_compact w).mpr ⟨_,xx,cube⟩),cube_positive w cube (compact_positive w xx)⟩


theorem partner_entries (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∀ x y z, L x y z → Aligned Q e z) ∧
    (∀ x y a b, L x y a → L x y b → SameRow Q a b) ∧
    ∀ x, rball Q e o x → ∃ d, L x x d ∧ ro_positive Q e o d := by
  refine ⟨?_,?_,?_⟩
  · intro x y z h
    obtain ⟨_,_,_,_,inv⟩ := (hs_partner w).mp ((l' x y z).mp h)
    rcases inv with ⟨_,z⟩|nz
    · exact am_along (am_null w) (am_rev z)
    exact ad_axis w (am_reverse w nz)
  · intro x y a b ha hb
    obtain ⟨_,_,uniq⟩ := (ac_total w x y).2
    exact am_trans (uniq a ((l' x y a).mp ha)) (am_rev (uniq b ((l' x y b).mp hb)))
  intro x hx
  obtain ⟨_,xx⟩ := hs_total w false am_unit am_unit x x
  obtain ⟨d,cube,rd⟩ := denominator_cube w (hs_axis w xx)
  have pd := cube_positive w cube ((hs_ball w xx).mp hx)
  obtain ⟨a,_,na,_,da,ad,_⟩ := am_inverse w rd pd.2
  exact ⟨a,(l' _ _ _).mpr ((hs_partner w).mpr ⟨_,d,xx,cube,.inr da⟩),
    ro_quot w pd.1 (ro_unit w).1 pd.2 ad,na⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPlaneFrame
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {R S T : X → X → Prop} {A B C E F G H I J N U V W Y Z : X}

/-- A pair of perpendicular directions of the same nonzero squared length.
    No spanning condition is imposed. -/
def PlaneFrame (Q : X → X → Prop) (e o n u v : X) :=
  ¬ SameRow Q n o ∧ ap_value Q e o u u n ∧ ap_value Q e o v v n ∧ ap_value Q e o u v o


/-- The determinant functional supplies an orthogonal companion at any radius. -/
theorem frame_complete (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x n) (live : ¬ SameRow Q n o) :
    ∃ y, PlaneFrame Q e o n x y ∧ wa Q e f o y x n ∧
      ∀ {u t}, wa Q e f o u x t → ap_value Q e o u y t := by
  obtain ⟨y,dir⟩ := hs_section_direction w x
  obtain ⟨a,yx,h⟩ := hs_section_dual w dir x
  have det := wa_compat w yx am_refl am_refl (ap_unique w h xx)
  exact ⟨y,⟨live,xx,dir det,dir (wa_self w x)⟩,det,dir⟩


/-- Lift only the proof of separation to three homogeneous coordinates. -/
theorem frame_separates (w : rw_marked Q e o f M D P) (basis : PlaneFrame Q e o n u v)
    (xu : ap_value Q e o x u a) (yu : ap_value Q e o y u a)
    (xv : ap_value Q e o x v b) (yv : ap_value Q e o y v b) : SameRow Q x y := by
  obtain ⟨live,uu,vv,uv⟩ := basis
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have lift {i j c : X} (h : ap_value Q e o i j c) :
      hs_form Q e o true (o,i) (o,j) c :=
    ⟨o,o,c,c,am_star_zero,am_zero_left,h,am_refl,(zero c).1⟩
  have first (i : X) : hs_form Q e o true (e,o) (o,i) o :=
    ⟨o,o,o,o,am_star_zero,am_one_left,ap_zero w i,am_refl,(zero o).1⟩
  have base : hs_frame Q e o true (e,o) (o,u) (o,v) :=
    ⟨(hs_basis_frame w true).1,fun h => live (hs_unique w (lift uu) h),
      fun h => live (hs_unique w (lift vv) h),first u,first v,lift uv⟩
  exact (hs_frame_compare w base (U:=(o,x)) (V:=(o,y))
    (hs_swap w (first x) am_star_zero) (hs_swap w (first y) am_star_zero)
    (lift xu) (lift yu) (lift xv) (lift yv)).2


def FrameSum (Q : X → X → Prop) (e o u v a b x : X) :=
  ∃ p q, am_mul Q e o a u p ∧ am_mul Q e o b v q ∧ IntrinsicSum Q p q x


theorem frame_sum_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (u v : X) :
    ∃ x, FrameSum Q e o u v a b x := by
  obtain ⟨p,au,_⟩ := am_total w ra u
  obtain ⟨q,bv,_⟩ := am_total w rb v
  obtain ⟨x,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨x,p,q,au,bv,pq⟩


theorem frame_sum_read (w : rw_marked Q e o f M D P) (basis : PlaneFrame Q e o n u v)
    (z : FrameSum Q e o u v a b x) (ai : am_mul Q e o a n i) (bj : am_mul Q e o b n j) :
    ap_value Q e o x u i ∧ ap_value Q e o x v j := by
  obtain ⟨_,uu,vv,uv⟩ := basis
  obtain ⟨p,q,au,bv,pq⟩ := z
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨ap_add w (ap_linear w uu au ai)
      (ap_linear w (ap_swap w uv am_star_zero) bv (am_zero_right w (ad_axis w bv))) pq (zero i).2,
    ap_add w (ap_linear w uv au (am_zero_right w (ad_axis w au)))
      (ap_linear w vv bv bj) pq (zero j).1⟩


theorem frame_expansion (w : rw_marked Q e o f M D P) (basis : PlaneFrame Q e o n u v) (x : X) :
    ∃ a b, FrameSum Q e o u v a b x := by
  obtain ⟨i,xu,_⟩ := ap_total w x u
  obtain ⟨j,xv,_⟩ := ap_total w x v
  obtain ⟨a,ai⟩ := ap_divide w basis.2.1.1 xu.1 basis.1
  obtain ⟨b,bj⟩ := ap_divide w basis.2.1.1 xv.1 basis.1
  obtain ⟨y,h⟩ := frame_sum_total w (ad_axis w ai) (ad_axis w bj) u v
  obtain ⟨yu,yv⟩ := frame_sum_read w basis h ai bj
  obtain ⟨p,q,au,bv,pq⟩ := h
  exact ⟨a,b,p,q,au,bv,(ag_rows w am_refl am_refl (frame_separates w basis yu xu yv xv)).mp pq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFrameAction
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {R S T : X → X → Prop} {A B C E F G H I J N U V W Y Z : X}

/-- Changing perpendicular frames preserves the pairing of any two
    linear combinations, including when either combination vanishes. -/
theorem frame_pair (w : rw_marked Q e o f M D P)
    (s : PlaneFrame Q e o n u v) (t : PlaneFrame Q e o n i j)
    (sx : FrameSum Q e o u v a b x) (ty : FrameSum Q e o i j a b y)
    (sp : FrameSum Q e o u v c d p) (tq : FrameSum Q e o i j c d q)
    (xp : ap_value Q e o x p r) : ap_value Q e o y q r := by
  obtain ⟨_,_,au,bv,pq⟩ := sx
  obtain ⟨m,an',_⟩ := am_total w (ad_axis w au) n
  obtain ⟨k,bn,_⟩ := am_total w (ad_axis w bv) n
  obtain ⟨xu,xv⟩ := frame_sum_read w s ⟨_,_,au,bv,pq⟩ an' bn
  obtain ⟨yi,yj⟩ := frame_sum_read w t ty an' bn
  obtain ⟨_,_,cu,dv,ss⟩ := sp
  obtain ⟨_,_,ci,dj,tt⟩ := tq
  obtain ⟨l,_,cl,_⟩ := am_star_total w (ad_axis w cu)
  obtain ⟨h,_,dh,_⟩ := am_star_total w (ad_axis w dv)
  obtain ⟨z,ml,_⟩ := am_total w xu.1 l
  obtain ⟨g,kh,_⟩ := am_total w xv.1 h
  obtain ⟨_,zg⟩ := (an_group w).reversible.toProbeSum.total z g
  have old := ah_add_right w (ah_right w xu cl cu ml) (ah_right w xv dh dv kh) ss zg
  have new := ah_add_right w (ah_right w yi cl ci ml) (ah_right w yj dh dj kh) tt zg
  exact ap_compat w new am_refl am_refl (ap_unique w old xp)


/-- Every pair of frames of equal squared length determines an action.
    Onto and the partner law follow from preservation of all pairings. -/
theorem frame_action (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : PlaneFrame Q e o n u v) (t : PlaneFrame Q e o n i j) :
    ∃ R, TableAction K R ∧ TableAction L R ∧ R u i ∧ R v j := by
  let F := fun x y => ∃ a b, FrameSum Q e o u v a b x ∧ FrameSum Q e o i j a b y
  have total (x : X) : ∃ y, F x y := by
    obtain ⟨a,b,h⟩ := frame_expansion w s x
    obtain ⟨_,_,au,bv,pq⟩ := h
    obtain ⟨y,h'⟩ := frame_sum_total w (ad_axis w au) (ad_axis w bv) i j
    exact ⟨y,a,b,⟨_,_,au,bv,pq⟩,h'⟩
  have names {x y z : X} (xy : F x y) (yz : SameRow Q y z) : F x z := by
    obtain ⟨a,b,old,p,q,ai,bj,pq⟩ := xy
    exact ⟨a,b,old,p,q,ai,bj,(ag_rows w am_refl am_refl yz).mp pq⟩
  have keep : ∀ {x p y q r}, F x y → F p q → ap_value Q e o x p r → ap_value Q e o y q r := by
    rintro x p y q r ⟨_,_,sx,ty⟩ ⟨_,_,sp,tq⟩
    exact frame_pair w s t sx ty sp tq
  have act := hs_pair_to_action w k' l' total names keep
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨F,act,(hs_same_group sol F).2.mp act,
    ⟨e,o,⟨u,o,am_one_left,am_zero_left,(zero u).2⟩,i,o,am_one_left,am_zero_left,(zero i).2⟩,
    ⟨o,e,⟨o,v,am_zero_left,am_one_left,(zero v).1⟩,o,j,am_zero_left,am_one_left,(zero j).1⟩⟩


/-- Two actions agreeing on a frame agree on all names of all points. -/
theorem frame_action_unique (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (t : PlaneFrame Q e o n i j)
    (r : TableAction K R) (s : TableAction K S) (ru : R u i) (rv : R v j)
    (su : S u i) (sv : S v j) : Equivalent R S := by
  obtain ⟨a,_⟩ := hs_action_linear w k' l' r
  obtain ⟨b,_⟩ := hs_action_linear w k' l' s
  have eq {x p q : X} (xp : R x p) (xq : S x q) : SameRow Q p q := by
    obtain ⟨_,xu,_⟩ := ap_total w x u
    obtain ⟨_,xv,_⟩ := ap_total w x v
    exact frame_separates w t (a xp ru xu) (b xq su xu) (a xp rv xv) (b xq sv xv)
  intro x y
  constructor
  · intro h
    obtain ⟨z,xz⟩ := s.total x
    exact s.respects am_refl ((hs_point_rows w k' l' z y).2.mp (am_rev (eq h xz))) xz
  intro h
  obtain ⟨z,xz⟩ := r.total x
  exact r.respects am_refl ((hs_point_rows w k' l' z y).2.mp (eq xz h)) xz

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFrameOrbit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {R S T : X → X → Prop} {A B C E F G H I J N U V W Y Z : X}

/-- An equal diagonal in either table already determines the full orbit.
    The second branch includes the totalized pole of the partner table. -/
theorem shell_orbit (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xx : ap_value Q e o x x n) :
    ((∃ z, K x x z ∧ K y y z) ∨ (∃ z, L x x z ∧ L y y z) ↔ ap_value Q e o y y n) ∧
    (ap_value Q e o y y n ↔ ∃ R, TableAction K R ∧ TableAction L R ∧ R x y) ∧
    ((∃ R, TableAction K R ∧ TableAction L R ∧ R x y) →
      (∀ a, K x x a ↔ K y y a) ∧ (∀ b, L x x b ↔ L y y b)) := by
  have move (yy : ap_value Q e o y y n) :
      ∃ R, TableAction K R ∧ TableAction L R ∧ R x y := by
    rcases ro_cases w n with z|live
    · have xy := am_trans ((ah_anisotropic w xx).mp z) (am_rev ((ah_anisotropic w yy).mp z))
      have act := (hs_phase_central w k' l' am_star_one am_one_left
        (R:=am_mul Q e o e) (fun _ _ => Iff.rfl)).1
      have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
      exact ⟨_,act,(hs_same_group sol _).2.mp act,am_move w am_one_left am_refl am_refl xy⟩
    obtain ⟨_,s,_⟩ := frame_complete w xx live
    obtain ⟨_,t,_⟩ := frame_complete w yy live
    obtain ⟨R,h,g,xy,_⟩ := frame_action w k' l' s t
    exact ⟨R,h,g,xy⟩
  refine ⟨⟨?_,?_⟩,⟨move,?_⟩,?_⟩
  · rintro (h|h)
    · exact hs_single_diagonal w (.inl k') h xx
    exact hs_single_diagonal w (.inr l') h xx
  · intro yy
    obtain ⟨R,h,_,xy⟩ := move yy
    obtain ⟨z,kx,_⟩ := (ac_total w x x).1
    have val := (k' x x z).mpr kx
    exact .inl ⟨z,val,(h.compares xy xy z).mp val⟩
  · rintro ⟨R,h,_,xy⟩
    exact (hs_action_linear w k' l' h).1 xy xy xx
  rintro ⟨R,h,g,xy⟩
  exact ⟨h.compares xy xy,g.compares xy xy⟩


/-- Holding the first direction fixed leaves just a unit phase on the
    second. Read it by dividing one mixed entry by the common diagonal. -/
theorem frame_phase (w : rw_marked Q e o f M D P)
    (s : PlaneFrame Q e o n u v) (t : PlaneFrame Q e o n u y) :
    ∃ a, NormAt Q e o a e ∧ am_mul Q e o a v y := by
  obtain ⟨m,yv,_⟩ := ap_total w y v
  obtain ⟨a,an'⟩ := ap_divide w s.2.1.1 yv.1 s.1
  have ra := ad_axis w an'
  obtain ⟨p,av,_⟩ := am_total w ra v
  have pv := ap_linear w s.2.2.1 av an'
  have pu := ap_linear w (ap_swap w s.2.2.2 am_star_zero) av (am_zero_right w ra)
  have py := frame_separates w s pu (ap_swap w t.2.2.2 am_star_zero) pv yv
  have ay := am_move w av am_refl am_refl py
  obtain ⟨g,b,ab,prod⟩ := scalar_norm w ra
  obtain ⟨h,gn,_⟩ := am_total w (am_closed w prod (am_star_axis w (am_star_rev w ab))) n
  have hn := ap_unique w (aq_norm w s.2.2.1 ay ab prod gn) t.2.2.1
  have ge := (am_cancel w s.1 (aq_comm w gn s.2.1.1) (am_one_right w s.2.1.1)).mpr hn
  exact ⟨a,⟨b,ab,am_move w prod am_refl am_refl ge⟩,ay⟩


theorem frame_twist (w : rw_marked Q e o f M D P)
    (s : PlaneFrame Q e o n u v) (unit : NormAt Q e o a e) (av : am_mul Q e o a v y) :
    PlaneFrame Q e o n u y := by
  obtain ⟨b,ab,prod⟩ := unit
  exact ⟨s.1,s.2.1,aq_norm w s.2.2.1 av ab prod am_one_left,
    aq_second w s.2.2.2 ab av (am_zero_right w (ad_axis w (am_reverse w prod)))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPlaneJacobian
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem area_right (w : rw_marked Q e o f M D P)
    (xy : wa Q e f o x y a) (xz : wa Q e f o x z b)
    (yz : IntrinsicSum Q y z u) (ab : IntrinsicSum Q a b c) : wa Q e f o x u c := by
  obtain ⟨i,ai,_⟩ := (an_group w).inverse a
  obtain ⟨j,bj,_⟩ := (an_group w).inverse b
  obtain ⟨k,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  exact wa_flip w (wa_add w (wa_flip w xy ai) (wa_flip w xz bj) yz ij)
    (an_swap w (raq_medial w ai bj ab ij zero))


theorem area_scale_right (w : rw_marked Q e o f M D P)
    (xy : wa Q e f o x y a) (by' : am_mul Q e o b y u)
    (ba : am_mul Q e o b a c) : wa Q e f o x u c := by
  obtain ⟨i,ai,_⟩ := (an_group w).inverse a
  obtain ⟨j,bi,_⟩ := am_total w (ad_axis w by') i
  exact wa_flip w (wa_scale w (wa_flip w xy ai) by' bi)
    (an_swap w (ag_distrib w ai ba bi (am_zero_right w (ad_axis w by'))))


/-- The two columns may be singular. The output is their signed area. -/
theorem area_change (w : rw_marked Q e o f M D P)
    (uv : wa Q e f o u v m) (left : FrameSum Q e o u v a b x)
    (right : FrameSum Q e o u v c d y)
    (minor : hp_minor Q e o a b c d n) (nm : am_mul Q e o n m r) :
    wa Q e f o x y r := by
  obtain ⟨i,j,au,bv,ij⟩ := left
  obtain ⟨k,l,cu,dv,kl⟩ := right
  obtain ⟨p,q,ad,bc,qn⟩ := minor
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨t,pm,_⟩ := am_total w (am_closed w ad (ad_axis w dv)) m
  obtain ⟨s,qm,_⟩ := am_total w (am_closed w bc (ad_axis w cu)) m
  obtain ⟨A,am',_⟩ := am_total w (ad_axis w au) m
  obtain ⟨C,cm,_⟩ := am_total w (ad_axis w cu) m
  obtain ⟨_,da,_⟩ := am_total w (ad_axis w dv) A
  have il := area_scale_right w (wa_scale w uv au am') dv
    (am_move w da am_refl am_refl (am_rev (am_assoc w (aq_comm w ad (ad_axis w dv)) am' pm da)))
  obtain ⟨_,bC,_⟩ := am_total w (ad_axis w bv) C
  have kj := area_scale_right w (wa_scale w uv cu cm) bv
    (am_move w bC am_refl am_refl (am_rev (am_assoc w bc cm qm bC)))
  have ik := area_scale_right w (wa_scale w (wa_self w u) au (am_zero_right w (ad_axis w au)))
    cu (am_zero_right w (ad_axis w cu))
  have jl := area_scale_right w (wa_scale w (wa_self w v) bv (am_zero_right w (ad_axis w bv)))
    dv (am_zero_right w (ad_axis w dv))
  obtain ⟨B,sB,_⟩ := (an_group w).inverse s
  have sr := ad_right w (an_group w) qn qm nm pm
  have tr := ro_back w (an_swap w sr) sB
  exact wa_add w (area_right w ik il kl (zero t).1)
    (area_right w (wa_flip w kj sB) jl kl (zero B).2) ij tr


def PlaneDet (Q : X → X → Prop) (e o f : X) (R : X → X → Prop) (s : X) :=
  ∃ x y, R e x ∧ R f y ∧ wa Q e f o x y s


/-- A graph that takes any two linear combinations to the corresponding
    combinations of the images of the basis scales all areas by its determinant. -/
theorem area_all (w : rw_marked Q e o f M D P)
    (det : PlaneDet Q e o f R d)
    (linear : ∀ a b x y u v, FrameSum Q e o e f a b x →
      R e u → R f v → R x y → FrameSum Q e o u v a b y)
    (xy : wa Q e f o x y n) (xp : R x p) (yq : R y q) (dn : am_mul Q e o d n r) :
    wa Q e f o p q r := by
  obtain ⟨u,v,eu,fv,uv⟩ := det
  obtain ⟨a,b,i,ra,rb,bi,ai⟩ := av_coordinates w x
  obtain ⟨c,k,j,rc,rk,kj,cj⟩ := av_coordinates w y
  have ax : FrameSum Q e o e f a b x := ⟨a,i,am_one_right w ra,bi,ai⟩
  have cy : FrameSum Q e o e f c k y := ⟨c,j,am_one_right w rc,kj,cj⟩
  obtain ⟨m,minor⟩ := hp_minor_total w ra rb c k
  have rm := hp_minor_axis w rc rk minor
  have mn := wa_unique w (area_change w (wa_unit w) ax cy minor (am_one_right w rm)) xy
  exact area_change w uv (linear _ _ _ _ _ _ ax eu fv xp)
    (linear _ _ _ _ _ _ cy eu fv yq) minor (aq_comm w (am_move w dn am_refl (am_rev mn) am_refl) rm)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHChartProbe
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Evaluation against a second point with the sign of the chosen face. -/
def SignedProbe (Q : X → X → Prop) (e o : X) (sign : Bool) (y x a : X) :=
  ∃ i, ap_value Q e o x y i ∧ hs_sign Q o sign i a


theorem signed_total (w : rw_marked Q e o f M D P) (sign : Bool) (y x : X) :
    ∃ a, SignedProbe Q e o sign y x a := by
  obtain ⟨i,r,_⟩ := ap_total w x y
  obtain ⟨a,s⟩ := hs_sign_total w sign i
  exact ⟨a,i,r,s⟩


theorem signed_axis (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign y x a) : Aligned Q e a := by
  obtain ⟨_,r,s⟩ := h
  exact hs_sign_axis w r.1 s


theorem signed_unique (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign y x a) (k : SignedProbe Q e o sign y x b) : SameRow Q a b := by
  obtain ⟨_,r,s⟩ := h
  obtain ⟨_,r',s'⟩ := k
  exact hs_sign_unique w s s' (ap_unique w r r')


theorem signed_scale (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign y x a) (ux : am_mul Q e o u x z)
    (ua : am_mul Q e o u a c) : SignedProbe Q e o sign y z c := by
  obtain ⟨i,r,s⟩ := h
  obtain ⟨j,ui,_⟩ := am_total w (ad_axis w ux) i
  exact ⟨j,ap_linear w r ux ui,hs_sign_scale w s ui ua⟩


theorem signed_sum (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign y x a) (k : SignedProbe Q e o sign y z b)
    (xz : IntrinsicSum Q x z u) (ab : IntrinsicSum Q a b c) : SignedProbe Q e o sign y u c := by
  obtain ⟨_,r,s⟩ := h
  obtain ⟨_,r',s'⟩ := k
  obtain ⟨i,jm,ic⟩ := hp_sign_sum w (hs_reverse_sign w s) (hs_reverse_sign w s') ab
  exact ⟨i,ap_add w r r' xz jm,ic⟩


theorem signed_base (w : rw_marked Q e o f M D P)
    (dxy : hs_pair Q e o sign e x e y d) (p : SignedProbe Q e o sign y x a) :
    IntrinsicSum Q e a d := by
  obtain ⟨i,b,xi,ib,eb⟩ := (hs_affine w).mp dxy
  exact (ag_rows w am_refl (signed_unique w (show SignedProbe Q e o sign y x b from ⟨i,xi,ib⟩) p)
    am_refl).mp eb


/-- I + x φ, where φ is the signed evaluation against y. -/
def Tilt (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v : X) :=
  ∃ a b, SignedProbe Q e o sign y u a ∧ am_mul Q e o a x b ∧ IntrinsicSum Q u b v


theorem tilt_total (w : rw_marked Q e o f M D P) (sign : Bool) (x y u : X) :
    ∃ v, Tilt Q e o sign x y u v := by
  obtain ⟨a,pa⟩ := signed_total w sign y u
  obtain ⟨b,ax,_⟩ := am_total w (signed_axis w pa) x
  obtain ⟨v,ub⟩ := (an_group w).reversible.toProbeSum.total u b
  exact ⟨v,a,b,pa,ax,ub⟩


theorem tilt_unique (w : rw_marked Q e o f M D P)
    (h : Tilt Q e o sign x y u v) (k : Tilt Q e o sign x y u z) : SameRow Q v z := by
  obtain ⟨_,_,p,b,c⟩ := h
  obtain ⟨_,_,p',b',c'⟩ := k
  exact (an_group w).single ((ag_rows w am_refl (am_congr w b b' (signed_unique w p p') am_refl)
    am_refl).mp c) c'


theorem tilt_scale (w : rw_marked Q e o f M D P)
    (h : Tilt Q e o sign x y u v) (au : am_mul Q e o a u p) (av : am_mul Q e o a v q) :
    Tilt Q e o sign x y p q := by
  obtain ⟨b,c,pb,bx,uc⟩ := h
  obtain ⟨i,ab,_⟩ := am_total w (ad_axis w au) b
  obtain ⟨j,ac,_⟩ := am_total w (ad_axis w au) c
  exact ⟨i,j,signed_scale w pb au ab,am_compose w ab bx ac,ag_distrib w uc au ac av⟩


theorem tilt_sum (w : rw_marked Q e o f M D P)
    (h : Tilt Q e o sign x y u v) (k : Tilt Q e o sign x y p q)
    (up : IntrinsicSum Q u p a) (vq : IntrinsicSum Q v q b) :
    Tilt Q e o sign x y a b := by
  obtain ⟨c,i,pc,cx,ui⟩ := h
  obtain ⟨d,j,pd,dx,pj⟩ := k
  obtain ⟨r,rr,cd,_⟩ := ah_sum w (ad_axis w cx) (ad_axis w dx)
  obtain ⟨s,rx,_⟩ := am_total w rr x
  exact ⟨r,s,signed_sum w pc pd up cd,rx,raq_medial w ui pj up
    (ad_right w (an_group w) cd cx dx rx) vq⟩


theorem tilt_linear (w : rw_marked Q e o f M D P)
    (s : FrameSum Q e o e f a b p)
    (eu : Tilt Q e o sign x y e u) (fv : Tilt Q e o sign x y f v)
    (pq : Tilt Q e o sign x y p q) : FrameSum Q e o u v a b q := by
  obtain ⟨i,j,ai,bj,ij⟩ := s
  obtain ⟨k,ak,_⟩ := am_total w (ad_axis w ai) u
  obtain ⟨l,bl,_⟩ := am_total w (ad_axis w bj) v
  obtain ⟨z,kl⟩ := (an_group w).reversible.toProbeSum.total k l
  have t := tilt_sum w (tilt_scale w eu ai ak) (tilt_scale w fv bj bl) ij kl
  exact ⟨k,l,ak,bl,(ag_rows w am_refl am_refl (tilt_unique w t pq)).mp kl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHChartArea
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Area of the two tilted basis columns. This computation only uses
    the evaluation, the two coordinates of x and bilinearity of area. -/
theorem tilt_basis (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d)
    (eu : Tilt Q e o sign x y e u) (fv : Tilt Q e o sign x y f v) : wa Q e f o u v d := by
  obtain ⟨a,i,pa,ax,ei⟩ := eu
  obtain ⟨b,j,pb,bx,fj⟩ := fv
  obtain ⟨p,q,k,rp,rq,qf,pk⟩ := av_coordinates w x
  obtain ⟨xe,xf⟩ := ap_coordinates w pk qf rp
  obtain ⟨s,ap,_⟩ := am_total w (ad_axis w ax) p
  obtain ⟨t,bq,_⟩ := am_total w (ad_axis w bx) q
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,st⟩ := add s t
  have pr := signed_sum w
    (signed_scale w pa (am_one_right w rp) (aq_comm w ap rp))
    (signed_scale w pb qf (aq_comm w bq rq)) pk st
  obtain ⟨l,es⟩ := add e s
  have lt := defect_assoc w es st (signed_base w base pr)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ux := wa_add w (wa_second w xf)
    (wa_scale w (wa_self w x) ax (am_zero_right w (ad_axis w ax))) ei (zero q).2
  have uf := wa_add w (wa_unit w) (wa_scale w (wa_first w xe) ax ap) ei es
  exact area_right w uf (area_scale_right w ux bx bq) fj lt


theorem tilt_area (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (uv : wa Q e f o u v a)
    (up : Tilt Q e o sign x y u p) (vq : Tilt Q e o sign x y v q)
    (da : am_mul Q e o d a b) : wa Q e f o p q b := by
  obtain ⟨i,ei⟩ := tilt_total w sign x y e
  obtain ⟨j,fj⟩ := tilt_total w sign x y f
  have det : PlaneDet Q e o f (Tilt Q e o sign x y) d :=
    ⟨i,j,ei,fj,tilt_basis w base ei fj⟩
  exact area_all w det (fun _ _ _ _ _ _ => tilt_linear w) uv up vq da


/-- Multiply both tilted columns by the same affine denominator.
    The graph makes sense also when the denominator vanishes. -/
def ChartBack (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v : X) :=
  ∃ d z, hs_pair Q e o sign e x e y d ∧ Tilt Q e o sign x y u z ∧ am_mul Q e o d z v


theorem back_total (w : rw_marked Q e o f M D P) (sign : Bool) (x y u : X) :
    ∃ v, ChartBack Q e o sign x y u v := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  obtain ⟨z,uz⟩ := tilt_total w sign x y u
  obtain ⟨v,dz,_⟩ := am_total w (hs_axis w base) z
  exact ⟨v,d,z,base,uz,dz⟩


theorem back_area (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (uv : wa Q e f o u v a)
    (up : ChartBack Q e o sign x y u p) (vq : ChartBack Q e o sign x y v q)
    (cube : hs_cube Q e o d c) (ca : am_mul Q e o c a b) : wa Q e f o p q b := by
  obtain ⟨_,i,base₁,ui,di⟩ := up
  obtain ⟨_,j,base₂,vj,dj⟩ := vq
  obtain ⟨z,dd,dz⟩ := cube
  have rd := hs_axis w base
  obtain ⟨l,da,_⟩ := am_total w rd a
  obtain ⟨m,dl,_⟩ := am_total w rd l
  obtain ⟨n,dm,_⟩ := am_total w rd m
  have ij := tilt_area w base uv ui vj da
  have pj := wa_scale w ij (am_move w di (hs_unique w base₁ base) am_refl am_refl) dl
  have nb := am_assoc w dz (am_compose w dd da dl) ca dm
  exact area_scale_right w pj (am_move w dj (hs_unique w base₂ base) am_refl am_refl)
    (am_move w dm am_refl am_refl (am_rev nb))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
