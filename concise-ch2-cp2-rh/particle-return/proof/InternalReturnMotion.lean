import InternalDirectionsAndRows

set_option autoImplicit false
set_option genInjectivity false

-- RHEarlyConjAdd
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Additive compatibility of the recovered adjoint. The two
    slides can be arbitrary witnesses of their sums. The proof
    uses comparisons at the transverse corner and its perpendicular. -/
theorem early_conj_add (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ex : Aligned Q e x) (ab : RawRead Q e a e b) (xy : RawRead Q e x e y)
    (sum : AxisSum Q f o a x u) (other : AxisSum Q f o b y v) :
    RawRead Q e u e v := by
  have ea := axis_sum_axis zero cover sum
  have eu := axis_sum_closed sym loop zero rot fe run cover sum ex
  have ev := axis_sum_closed sym loop zero rot fe run cover other (frame_direction.mp xy.1)
  obtain ⟨M,m,oa,xu⟩ := sum
  obtain ⟨G,g,ob,yv⟩ := other
  obtain ⟨p,fp⟩ := slide.toParallel.total f
  obtain ⟨d,pd⟩ := rot.1.left p
  have ne : ¬ Origin Q e := fun z => z e loop
  have of' : Same Q e o f := fun t et =>
    ⟨fun q => (zero t q).elim,fun q => (hs_perp_line rot fe (rw_align et) q).elim⟩
  have pe := ((slide.toParallel.compare ne oe fp).mp of' e (.inl rfl)).mp loop
  have nd : ¬ Origin Q d := fun z => (rot.1.origin pd).mpr z e pe
  obtain ⟨l,k,lk,lo,ol⟩ := early_conj_origin sym loop zero rot fe slide oe run cover both
    fp pd ea ab m g oa ob
  obtain ⟨b',i,j,xb,ij,xi,bj,io⟩ := early_conj_point sym loop zero rot fe slide oe run fp pd ex
  have yb := raw_unique sym loop run xy xb
  obtain ⟨z,w,zw,uz,vw,iz⟩ := early_conj_shift sym loop rot fe run cover m g ij xi
    (fun t et => (yb t).trans (bj t et)) xu yv
  have zl := early_conj_parallel rot m g nd zw lk iz ol io
  obtain ⟨c,r,s,uc,rs,ur,cs,ro⟩ := early_conj_point sym loop zero rot fe slide oe run fp pd eu
  have dr : Same Q d z r := fun t dt => (zl t dt).trans ((lo t dt).trans (ro t dt).symm)
  obtain ⟨_,_,h,ou,_⟩ := axis_sum_total sym loop zero run slide oe eu o
  have zr := early_two_reads sym loop zero rot fe run cover h ou uz ur pd (sym _ _ pe) dr
  have ws : Same Q e w s := hs_turn_same rot.1 fe zw rs (fun t _ => zr t)
  have cv : Same Q e c v := fun t et => (cs t et).trans ((ws t et).symm.trans (vw t et).symm)
  exact early_rename sym loop run uc
    (early_conj_line sym loop run loop (frame_direction.mp uc.1) ev cv)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyAddSkew
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Subtract the adjoint of a distinguished reading from the reading.
    Its difference is live and its adjoint is its additive inverse. -/
theorem axis_skew_difference (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j) :
    ∃ H G d u, sc_pair Q H G ∧ H e d ∧ G u e ∧ AxisSum Q f o d u o := by
  obtain ⟨_,_,a,b,p,h,k,diff⟩ := phase
  have ea := (p.1.2.2 h e).mp am_unit
  have eb := (p.2.1.2.2 k e).mpr am_unit
  have ab := early_adjoint sym loop run p h k
  have ba := early_adjoint sym loop run (rb_shift_back (sc_swap sym p)) k h
  obtain ⟨d,ed,bd⟩ := axis_sum_subtract sym loop zero rot fe run cover slide oe eb ea
  have live : ¬ Origin Q d := by
    intro zd
    have row : SameRow Q d o := fun t => ⟨fun r => (zd t r).elim,fun r => (zero t r).elim⟩
    exact diff (axis_sum_single sym loop zero rot fe run cover both
      (axis_sum_move sym bd am_refl row am_refl) (axis_sum_right sym loop zero run slide oe eb))
  obtain ⟨H,G,q,hd⟩ := (contact_reach sym loop run ed).resolve_left live
  obtain ⟨u,ue⟩ := q.2.1.2.1 e
  obtain ⟨v,av⟩ := axis_sum_total sym loop zero run slide oe ea u
  have du := early_adjoint sym loop run q hd ue
  have av' := early_conj_add sym loop zero rot fe slide oe run cover both ed ba du bd av
  have vb := raw_unique sym loop run av' ab
  have db := axis_sum_comm sym loop zero rot fe run cover both slide oe bd ed
  obtain ⟨g,dg,_,ga⟩ := axis_sum_reverse db
  have ag := axis_sum_comm sym loop zero rot fe run cover both slide oe ga ea
  have ug := axis_sum_cancel_left sym loop zero rot fe run cover both av ag vb
  exact ⟨H,G,d,u,q,hd,ue,axis_sum_move sym dg am_refl (am_rev ug) am_refl⟩


/-- A crossed square on the live difference is a self-paired motion.
    Its square sends the unit to the negative unit, since applying
    the partner to the cancelling difference sends its adjoint to e. -/
theorem axis_skew_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j) :
    ∃ D i j n, sc_pair Q D D ∧ D e i ∧ D i n ∧ D j e ∧
      AxisSum Q f o e n o ∧ AxisSum Q f o i j o := by
  obtain ⟨H,G,d,u,p,hd,ue,du⟩ := axis_skew_difference sym loop zero rot fe run cover both
    slide oe phase
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have closed := repeat_closure sym loop run
  obtain ⟨_,D,_,q,sq,_⟩ := hs_cross_squares sym (early_order sym loop zero rot fe run slide oe)
    (fun h => hs_closure_axes zero sym closed h) off closed (fun z => z e loop) p
  obtain ⟨i,ei⟩ := q.1.1 e
  obtain ⟨n,step⟩ := q.1.1 i
  obtain ⟨j,je⟩ := q.1.2.1 e
  obtain ⟨b,db⟩ := p.2.1.1 d
  obtain ⟨z,oz⟩ := p.2.1.1 o
  have row {w} (zw : Origin Q w) : SameRow Q w o :=
    fun t => ⟨fun h => (zw t h).elim,fun h => (zero t h).elim⟩
  have g := sc_swap sym p
  have be := axis_sum_pair sym zero g du db ue oz
  have ne := axis_sum_move sym be (am_rev (sq e d b hd db i n ei step))
    am_refl (row ((sc_origin g oz).mp zero))
  have en := axis_sum_comm sym loop zero rot fe run cover both slide oe ne am_unit
  obtain ⟨s,so⟩ := q.1.2.1 o
  have ij := axis_sum_pair sym zero (rb_shift_back q) ne step je so
  exact ⟨D,i,j,n,q,ei,step,je,en,axis_sum_move sym ij am_refl am_refl
    (row ((sc_origin q so).mpr zero))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyNormalizePair
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- If r is fixed by the adjoint, rotating r in opposite senses
    gives an adjoint pair with zero sum and product r squared. -/
theorem axis_rotate_pair (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j)
    (fixed : am_star Q e o r r) (sq : am_mul Q e o r r u) :
    ∃ x y, am_star Q e o x y ∧ AxisSum Q f o y x o ∧ am_mul Q e o x y u := by
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  have er := ((early_star_iff sym loop run zero off).mp fixed).1
  obtain ⟨D,i,j,_,p,ei,_,je,_,ij⟩ := axis_skew_motion sym loop zero rot fe run cover both
    slide oe phase
  obtain ⟨x,rx⟩ := p.1.1 r
  obtain ⟨y,yr⟩ := p.1.2.1 r
  have ix := am_of (o := o) p ei rx
  have ri := early_mul_comm sym loop run zero off comm er ix
  have rj := early_mul_comm sym loop run zero off comm er (am_of (rb_shift_back p) je yr)
  have ro : am_mul Q e o r o o := early_mul_comm sym loop run zero off comm er am_zero_left
  have sum := axis_sum_distrib sym loop run zero off ij ri rj ro
  have product := early_compose sym loop run zero off ri (am_of p ei yr) sq
  have ey := (p.1.2.2 yr e).mpr (frame_direction.mp er)
  refine ⟨x,y,?_,axis_sum_comm sym loop zero rot fe run cover both slide oe sum ey,product⟩
  have ex := early_product_axis sym loop run zero off ix er
  obtain ⟨z,xz,_,_⟩ := raw_involution sym loop run ex
  have star : am_star Q e o i j := .inr ⟨D,D,pmv_of p,ei,je⟩
  have rz := early_star_product sym loop run zero off ix star fixed
    ((early_star_iff sym loop run zero off).mpr ⟨ex,xz⟩)
  have zy := early_single sym loop run zero off rz rj
  exact (early_star_iff sym loop run zero off).mpr ⟨ex,early_rename sym loop run xz zy⟩


/-- A cancellation inside two consecutive sums leaves the
    starting value unchanged. -/
theorem axis_sum_undo (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (yx : AxisSum Q f o y x o) (xu : AxisSum Q f o x u v) : AxisSum Q f o y v u := by
  obtain ⟨_,m,oy,xo⟩ := yx
  obtain ⟨t,vt⟩ := m.toParallel.total v
  have yv : AxisSum Q f o y v t := ⟨_,m,oy,vt⟩
  have tu := axis_sum_assoc sym loop zero rot fe run cover both ⟨_,m,oy,xo⟩ xu yv
    (axis_sum_left o f u)
  exact axis_sum_move sym yv am_refl am_refl tu

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyAddFixed
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem axis_fixed_row (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (aa : RawRead Q e a e a)
    (ab : SameRow Q a b) (bc : RawRead Q e b e c) : SameRow Q a c := by
  have m : Contact.Match Q b e a e :=
    fun _ _ p _ _ bi aj => rw_pair_congr (repeat_paired.mp p) bi aj (am_rev ab) e
  exact raw_unique sym loop run (raw_of_match sym loop run aa.1 (raw_chain m aa.2.1)) bc


/-- Both square roots of minus one are exchanged by reversal.
    If either is fixed, the unit must be its own negative. -/
theorem axis_no_fixed_root (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j)
    (ne : ¬ AxisSum Q f o e e o) (en : AxisSum Q f o e n o)
    (ii : am_mul Q e o i i n) : ¬ am_star Q e o i i := by
  intro fixed
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  obtain ⟨ei,ri⟩ := (early_star_iff sym loop run zero off).mp fixed
  obtain ⟨D,a,b,t,p,ea,step,be,et,ab⟩ := axis_skew_motion sym loop zero rot fe run cover both
    slide oe phase
  have nt := axis_sum_cancel_left sym loop zero rot fe run cover both en et am_refl
  have sq := early_mul_move sym loop run zero off ii am_refl am_refl nt
  have ra := early_adjoint sym loop run p ea be
  have rb := early_adjoint sym loop run (rb_shift_back (sc_swap sym p)) be ea
  have ae := (p.1.2.2 ea e).mp am_unit
  have row : SameRow Q a b := by
    rcases axis_two_roots sym loop zero rot fe run cover both slide oe ae
      (frame_direction.mp ei) (am_of p ea step) sq with ai|inv
    · have ib := axis_fixed_row sym loop run ri (am_rev ai) ra
      exact am_trans ai ib
    have ib := axis_sum_cancel_left sym loop zero rot fe run cover both inv ab am_refl
    have ia := axis_fixed_row sym loop run ri ib rb
    exact am_trans (am_rev ia) ib
  have te := rw_pair_congr p step be row
  exact ne (axis_sum_move sym et am_refl te am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyConjSquare
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Two perpendicular changes commute with every paired scale.
    Passing through the first turn changes the scale to the inverse
    partner. Passing through the second restores it. -/
theorem early_conj_twice (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (h : sc_pair Q H G) (xy : R x y) (yz : R y z)
    (xu : H x u) (uv : R u v) (va : R v a) (zb : H z b) :
    SameRow Q a b := by
  obtain ⟨p,py⟩ := h.2.1.2.1 y
  obtain ⟨q,pq⟩ := rot.1.left p
  have vp := early_conj_motion sym loop zero rot fe slide oe run h xu xy uv py
  have qb := early_conj_motion sym loop zero rot fe slide oe run
    (rb_shift_back (sc_swap sym h)) py yz pq zb
  intro t
  obtain ⟨s,st⟩ := rot.1.right t
  exact (rot.1.edge va st).symm.trans ((vp s).trans ((rot.1.edge pq st).trans (qb t)))


/-- The scale sending e to its double turn also sends the incoming
    point n to e. Apply it to the reversed slide to obtain another
    unit slide. The two predecessors must have the same row. -/
theorem early_square_mark (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (nf : R n f) (ed : R e d) (da : R d a) : SameRow Q n a := by
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have zn : ¬ Origin Q n := fun z => (rot.1.origin fe).mp ((rot.1.origin nf).mp z) e loop
  obtain ⟨U,_,p,move⟩ := (contact_reach sym loop run en).resolve_left zn
  have pushed := ir_pair rot.1 p
  have df := (pushed.1.2.2 (show ir_push R U d f from ⟨e,n,ed,nf,move⟩) f).mpr am_unit
  have ea := (ir_aligned rot.1 fe da).mp df
  have za : ¬ Origin Q a := fun z => (rot.1.origin ed).mpr ((rot.1.origin da).mpr z) e loop
  obtain ⟨_,_,h,eh⟩ := (contact_reach sym loop run ea).resolve_left za
  obtain ⟨b,nb⟩ := h.1.1 n
  obtain ⟨u,bu⟩ := rot.1.left b
  obtain ⟨v,uv⟩ := rot.1.left u
  have va := early_conj_twice sym loop zero rot fe slide oe run h nf fe nb bu uv eh
  have be : SameRow Q b e := by
    intro t
    obtain ⟨i,ti⟩ := rot.1.left t
    obtain ⟨j,ij⟩ := rot.1.left i
    exact (rot.1.edge bu ti).trans ((rot.1.edge uv ij).trans
      ((va j).trans ((rot.1.edge da ij).symm.trans (rot.1.edge ed ti).symm)))
  obtain ⟨l,lo⟩ := slide.toParallel.onto o
  have nl := hs_slide_preimage sym rot fe zero slide oe lo nf
  have sum : AxisSum Q f o n e o :=
    axis_sum_move sym ⟨_,axis_slide_back slide,lo,oe⟩ (am_rev nl) am_refl am_refl
  obtain ⟨r,orr⟩ := h.1.1 o
  have zr := (sc_origin h orr).mp zero
  have ro : SameRow Q r o := fun t => ⟨fun k => (zr t k).elim,fun k => (zero t k).elim⟩
  obtain ⟨_,m,om,ao⟩ := axis_sum_move sym (axis_sum_pair sym zero h sum nb eh orr) be am_refl ro
  exact hs_slide_preimage sym rot fe zero m om ao nf

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyConjPeriod
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem early_turn_rows (rot : hs_perp_motion Q R) (xu : R x u) (yv : R y v)
    (xy : SameRow Q x y) : SameRow Q u v := by
  intro t
  obtain ⟨s,st⟩ := rot.1.right t
  exact (rot.1.edge xu st).symm.trans ((xy s).trans (rot.1.edge yv st))


/-- The orbit n, f, e, d, a closes because n and a are both
    predecessors of the unit slide. Two turns commute with every
    scale, so four turns fix the entire reference direction. -/
theorem early_four_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ex : Aligned Q e x) (xy : R x y) (yz : R y z) (zu : R z u) (uv : R u v) :
    SameRow Q x v := by
  rcases contact_reach sym loop run ex with zx|⟨_,_,h,k⟩
  · have zz := (rot.1.origin yz).mp ((rot.1.origin xy).mp zx)
    have zv := (rot.1.origin uv).mp ((rot.1.origin zu).mp zz)
    exact fun t => ⟨fun q => (zx t q).elim,fun q => (zv t q).elim⟩
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨d,ed⟩ := rot.1.left e
  obtain ⟨a,da⟩ := rot.1.left d
  have na := early_square_mark sym loop zero rot fe slide oe run cover nf ed da
  obtain ⟨b,nb⟩ := h.1.1 n
  obtain ⟨c,ac⟩ := h.1.1 a
  have zc := early_conj_twice sym loop zero rot fe slide oe run h ed da k xy yz ac
  have bz := am_trans (rw_pair_congr h nb ac na) (am_rev zc)
  obtain ⟨p,bp⟩ := rot.1.left b
  obtain ⟨q,pq⟩ := rot.1.left p
  have qx := early_conj_twice sym loop zero rot fe slide oe run h nf fe nb bp pq k
  exact am_trans (am_rev qx) (early_turn_rows rot pq uv (early_turn_rows rot bp zu bz))


theorem early_four_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xy : R x y) (yz : R y z) (zu : R z u) (uv : R u v) : Same Q e x v := by
  intro t et
  obtain ⟨i,ti⟩ := rot.1.left t
  obtain ⟨j,ij⟩ := rot.1.left i
  obtain ⟨k,jk⟩ := rot.1.left j
  obtain ⟨l,kl⟩ := rot.1.left k
  have tl := early_four_axis sym loop zero rot fe slide oe run cover (rw_align et) ti ij jk kl
  have first := (rot.1.edge xy ti).trans (rot.1.edge yz ij)
  have last := (rot.1.edge zu jk).trans (rot.1.edge uv kl)
  exact first.trans (last.trans (rw_column sym tl).symm)


/-- Four perpendicular turns restore every row, even before any
    diagonal or placement requirement is imposed. -/
theorem early_four_turns (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (xy : R x y) (yz : R y z) (zu : R z u) (uv : R u v) : SameRow Q x v := by
  obtain ⟨b,vb⟩ := rot.1.left v
  have first := early_four_read sym loop zero rot fe slide oe run cover xy yz zu uv
  have next := early_four_read sym loop zero rot fe slide oe run cover yz zu uv vb
  exact both x v ((frame_directional sym).mpr first)
    ((frame_directional sym).mpr (hs_turn_same rot.1.flip fe xy vb next))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyPeriod
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The nontrivial interchange is exactly the exclusion of a
    self-cancelling unit. This test also covers characteristic two. -/
theorem early_interchange (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    (∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e) ↔
    ¬ AxisSum Q f o e e o := by
  constructor
  · rintro ⟨x,_,_,ne,p,ex,xe⟩ ee
    have ex' := (p.1.2.2 ex e).mp am_unit
    have one := am_of (o := o) (sc_refl Q) (x := e) (e := e) rfl rfl
    have canc := (axis_two_roots sym loop zero rot fe run cover both slide oe
      am_unit ex' one (am_of p ex xe)).resolve_left ne
    exact ne (axis_sum_cancel_left sym loop zero rot fe run cover both ee canc am_refl)
  intro two
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  have en : AxisSum Q f o e n o := ⟨_,slide,oe,no⟩
  have ne : AxisSum Q f o n e o := ⟨_,axis_slide_back slide,no,oe⟩
  have diff : ¬ SameRow Q e n := fun h => two (axis_sum_move sym en am_refl (am_rev h) am_refl)
  have live : ¬ Origin Q n := by
    intro z
    have no' : SameRow Q n o := fun t => ⟨fun h => (z t h).elim,fun h => (zero t h).elim⟩
    exact zero e ((pmx_row sym (pmx_of slide.toParallel) no oe no' e).mpr loop)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (axis_sum_axis zero cover ne)).resolve_left live
  obtain ⟨u,nu⟩ := p.1.1 n
  obtain ⟨r,orr⟩ := p.1.1 o
  have zr := (sc_origin p orr).mp zero
  have ro : SameRow Q r o := fun t => ⟨fun q => (zr t q).elim,fun q => (zero t q).elim⟩
  have ue := axis_sum_cancel_left sym loop zero rot fe run cover both
    (axis_sum_pair sym zero p en h nu orr) ne ro
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact ⟨n,_,_,diff,q,sat _ _ _ h am_refl,sat _ _ _ nu ue⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyNorm
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Every product with its adjoint is a square of a fixed scalar.
    Take the backward crossing of the original paired motion. -/
theorem early_norm_square (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e) (slide : Slide Q f T) (oe : T o e)
    (bd : am_star Q e o b d) (mul : am_mul Q e o b d u) :
    ∃ i, am_star Q e o i i ∧ am_mul Q e o i i u := by
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  rcases bd with ⟨bo,do'⟩|⟨H,G,r,eb,de⟩
  · exact ⟨o,am_star_zero,early_mul_move sym loop run zero off mul bo do' am_refl⟩
  have p := early_reflect sym loop run zero off r
  have closed := repeat_closure sym loop run
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  obtain ⟨A,_,m,_,_,sq⟩ := hs_cross_squares sym comm
    (fun h => hs_closure_axes zero sym closed h) (fun h => off (fun t => frame_direction.mpr (h t)))
    closed (fun z => z e loop) p
  obtain ⟨j,jb⟩ := p.2.1.2.1 b
  have dj := am_of (o := o) (rb_shift_back (sc_swap sym p)) de jb
  have db := early_mul_comm sym loop run zero off comm
    (frame_direction.mpr ((p.2.1.2.2 de e).mpr am_unit)) mul
  have ju := early_single sym loop run zero off dj db
  obtain ⟨i,ei⟩ := m.1.1 e
  obtain ⟨v,iv⟩ := m.1.1 i
  exact ⟨i,.inr ⟨_,_,pmv_of m,ei,ei⟩,early_mul_move sym loop run zero off (am_of m ei iv)
    am_refl am_refl (am_trans (sq e b j eb jb i v ei iv) ju)⟩


/-- A live order distinction and the exclusion of a self-cancelling
    unit rule out cancellation of the unit by a norm. -/
theorem early_norm_live (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j)
    (ne : ¬ AxisSum Q f o e e o) (bd : am_star Q e o b d)
    (mul : am_mul Q e o b d u) (sum : AxisSum Q f o e u a) : ¬ Origin Q a := by
  intro za
  have ao : SameRow Q a o := fun t => ⟨fun h => (za t h).elim,fun h => (zero t h).elim⟩
  have neg := axis_sum_move sym sum am_refl am_refl ao
  obtain ⟨i,fix,sq⟩ := early_norm_square sym loop zero rot fe run slide oe bd mul
  exact axis_no_fixed_root sym loop zero rot fe run cover both slide oe phase ne neg sq fix

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyNormalize
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- For an adjoint pair x and y with y + x = 0, distributing twice
    gives (1 + x)(1 + y) = 1 + xy. -/
theorem axis_shift_norm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (star : am_star Q e o x y) (cancel : AxisSum Q f o y x o)
    (xy : am_mul Q e o x y u) (sum : AxisSum Q f o e u a) :
    ∃ j k, am_star Q e o j k ∧ am_mul Q e o j k a := by
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  obtain ⟨ex,read⟩ := (early_star_iff sym loop run zero off).mp star
  obtain ⟨j,ej⟩ := axis_sum_total sym loop zero run slide oe am_unit x
  obtain ⟨k,ek⟩ := axis_sum_total sym loop zero run slide oe am_unit y
  have je := axis_sum_closed sym loop zero rot fe run cover ej (frame_direction.mp ex)
  have ke := axis_sum_closed sym loop zero rot fe run cover ek (frame_direction.mp read.1)
  have kdir := frame_direction.mpr ke
  have ee : RawRead Q e e e e :=
    raw_of_match sym loop run (.inl (fun _ => Iff.rfl)) raw_self
  have jk := early_conj_add sym loop zero rot fe slide oe run cover both
    (frame_direction.mp ex) ee read ej ek
  refine ⟨j,k,(early_star_iff sym loop run zero off).mpr ⟨frame_direction.mpr je,jk⟩,?_⟩
  obtain ⟨v,xk⟩ := early_total sym loop run zero ex k
  have xe := early_mul_comm sym loop run zero off comm ex am_one_left
  have xu := axis_sum_distrib sym loop run zero off ek xe xy xk
  have yv := axis_sum_undo sym loop zero rot fe run cover both cancel xu
  have kv := axis_sum_join sym loop zero rot fe run cover both ek yv sum
  obtain ⟨z,kj⟩ := early_total sym loop run zero kdir j
  have unit := early_mul_comm sym loop run zero off comm kdir am_one_left
  have kx := early_mul_comm sym loop run zero off comm kdir xk
  have kz := axis_sum_distrib sym loop run zero off ej unit kx kj
  have za := axis_sum_single sym loop zero rot fe run cover both kz kv
  exact early_mul_comm sym loop run zero off comm (frame_direction.mpr je)
    (early_mul_move sym loop run zero off kj am_refl am_refl za)


/-- The length needed to normalize a point contacting the unit
    exists. It is constructed from a fixed root of the norm of b
    and a skew root of minus one. -/
theorem axis_one_norm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j)
    (bd : am_star Q e o b d) (mul : am_mul Q e o b d u) (sum : AxisSum Q f o e u a) :
    ∃ j k, am_star Q e o j k ∧ am_mul Q e o j k a := by
  obtain ⟨r,fixed,sq⟩ := early_norm_square sym loop zero rot fe run slide oe bd mul
  obtain ⟨x,y,star,cancel,xy⟩ := axis_rotate_pair sym loop zero rot fe run cover both
    slide oe phase fixed sq
  exact axis_shift_norm sym loop zero rot fe run cover both slide oe star cancel xy sum

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyNormalizePoint
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Normalize a point by undoing the scale whose norm is its
    diagonal reading. The partner change carries the comparison
    at the unit to the one used in the diagonal test. -/
theorem axis_normalize (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (r : RawRead Q e x x a) (nz : ¬ Origin Q a)
    (jk : am_star Q e o j k) (mul : am_mul Q e o j k a) :
    ∃ H G c, sc_pair Q H G ∧ H c x ∧ Q c c := by
  rcases jk with ⟨jo,_⟩|⟨H,G,h,ej,ke⟩
  · have row := early_single sym loop run zero off mul (show am_mul Q e o j k o from .inl ⟨jo,am_refl⟩)
    exact (nz (fun t hit => zero t ((row t).mp hit))).elim
  have p := early_reflect sym loop run zero off h
  obtain ⟨b,kb⟩ := p.1.1 k
  have ba := early_single sym loop run zero off (am_of p ej kb) mul
  obtain ⟨c,cx⟩ := p.1.2.1 x
  obtain ⟨v,cv⟩ := p.2.1.1 c
  have q := sc_join (rb_shift_back p) (sc_swap sym p)
  obtain ⟨i,ei⟩ := q.1.1 e
  have ib := (q.2.2 ei ⟨k,ke,kb⟩).mp loop
  have ia := (rw_column sym ba).mp ib
  have vx := (r.2.1 _ _ (repeat_paired.mpr q) v i ⟨c,cx,cv⟩ ei).mpr ia
  exact ⟨H,G,c,p,cx,(p.2.2 cx cv).mpr (sym _ _ vx)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyCorner
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- If the square root of the double perpendicular turn agrees
    with its inverse partner at the mark, it coincides with the
    perpendicular turn on this one translated point, up to rows.
    Every diagonal test there must then miss. -/
theorem early_root_corner (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ed : R e d) (da : R d a) (m : sc_pair Q A B) (df : A d f)
    (h : sc_pair Q H G) (ei : H e i) (ia : H i a) (je : G j e)
    (fb : H f b) (bx : N b x) :
    Q x e ∧ (SameRow Q i j → RawRead Q e x x o) := by
  have ne : ¬ Origin Q e := fun z => z e loop
  have ob : Same Q e o b := by
    have qb := oc_quiet sym h fb (fun t et => hs_perp_line rot fe (rw_align et))
    exact fun t et => ⟨fun q => (zero t q).elim,fun q => (qb t et q).elim⟩
  have ex := (slide.toParallel.compare ne oe bx).mp ob
  refine ⟨(ex e (.inl rfl)).mp loop,?_⟩
  intro ij
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have axes : ∀ {u}, Aligned Q e u → SameRow Q o u ∨ ∃ L J, pmv_pair Q L J ∧ L e u :=
    fun hu => hs_closure_axes zero sym (repeat_closure sym loop run) hu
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
  obtain ⟨v,xv⟩ := rot.1.left x
  obtain ⟨y,yv⟩ := h.1.2.1 v
  have pv := hs_turn_same rot.1 fe bp xv (slide.along bx)
  have ey : Same Q e e y :=
    hs_pair_same sym h ei yv (fun t et => (pi t).symm.trans (pv t et))
  have dv := rsl_read sym m df (hs_turn_same rot.1 ed ed xv ex)
  have by' : Same Q f b y :=
    hs_pair_same sym h br yv (fun t ft => (dr t).symm.trans (dv t ft))
  have xy := hs_corner_row sym rot fe zero slide oe am_unit loop cover ed m df h fb bx ey by'
  refine ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inl zero⟩
  intro U V pair u z xu _
  have line := ((repeat_paired.mp pair).1.2.2 xu x).mp am_unit
  obtain ⟨t,ut,tx⟩ := total_aligned_flip line
  have uy : Aligned Q u y := ⟨t,ut,fun q => (tx q).trans (xy q)⟩
  have miss := hs_perp_line rot xv (total_aligned_flip ((h.1.2.2 yv u).mp uy))
  exact ⟨fun q => (miss (sym _ _ q)).elim,fun q => (zero z (sym _ _ q)).elim⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyPhase
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The diagonal test needed for separation concerns just one
    point x. It is obtained by applying the root to f and then
    taking the slide. The point necessarily contacts e. -/
theorem early_phase_local (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) :
    ∃ d a H G i j b x, R e d ∧ R d a ∧ sc_pair Q H G ∧
      H e i ∧ H i a ∧ G j e ∧ H f b ∧ N b x ∧ Q x e ∧
      (SameRow Q i j → RawRead Q e x x o) := by
  have ne : ¬ Origin Q e := fun z => z e loop
  obtain ⟨d,ed⟩ := rot.1.left e
  obtain ⟨a,da⟩ := rot.1.left d
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  obtain ⟨z,zf⟩ := rot.1.right f
  have zn := hs_slide_preimage sym rot fe zero slide oe no zf
  have ez := (cover z).resolve_left (fun ⟨t,ft,zt⟩ =>
    zero t ((slide.along no t ft).mp ((zn t).mp zt)))
  have nz : ¬ Origin Q z := fun q => ne ((rot.1.origin fe).mp ((rot.1.origin zf).mp q))
  obtain ⟨U,V,g,ez'⟩ := (contact_reach sym loop run ez).resolve_left nz
  have m := ir_pair rot.1 g
  have df : ir_push R U d f := ⟨e,z,ed,zf,ez'⟩
  have fd := (m.1.2.2 df f).mpr am_unit
  have ea := (ir_aligned rot.1 fe da).mp fd
  have na : ¬ Origin Q a := fun q => ne ((rot.1.origin ed).mpr ((rot.1.origin da).mpr q))
  obtain ⟨H,G,i,p,ei,ia⟩ := (repeat_roots sym loop run a ea).resolve_left na
  obtain ⟨j,je⟩ := p.2.1.2.1 e
  obtain ⟨b,fb⟩ := p.1.1 f
  obtain ⟨x,bx⟩ := slide.toParallel.total b
  exact ⟨d,a,H,G,i,j,b,x,ed,da,p,ei,ia,je,fb,bx,
    early_root_corner sym loop zero rot fe slide oe run cover ed da m df p ei ia je fb bx⟩


/-- Anisotropy only at contacts of the unit suffices for the
    separating pair. Placement of these contacts is unnecessary. -/
theorem early_phase (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) :
    ∃ P T i j, sc_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j := by
  obtain ⟨_,_,P,T,i,j,_,x,_,_,p,ei,_,je,_,_,xe,silent⟩ :=
    early_phase_local sym loop zero rot fe slide oe ((raw_whole sym loop).mp whole).1 cover
  exact ⟨P,T,i,j,p,ei,je,fun ij => diag x o xe (silent ij) zero⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlySeparation
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- All asymmetry is already visible in the comparison of a reference
    name and the unit. This implication uses the whole table. -/
theorem early_distinction (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) :
    (∃ x y, ¬ Contact.Match Q x y y x) ↔
      ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  constructor
  · rintro ⟨x,y,ne⟩
    obtain ⟨i,r⟩ := total x y
    have diff : ¬ Contact.Match Q i e e i :=
      fun m => ne (raw_chain r.2.1 (raw_flip (raw_chain (raw_transpose sym r.2.1) m)))
    rcases contact_reach sym loop run (frame_direction.mp r.1) with z|⟨H,G,p,h⟩
    · apply False.elim
      apply diff
      intro A B q a b ia _
      have blank := (sc_origin (repeat_paired.mp q) ia).mp z
      exact ⟨fun t => (blank e t).elim,fun t => (z b (sym _ _ t)).elim⟩
    obtain ⟨j,je⟩ := p.2.1.2.1 e
    exact ⟨H,G,i,j,p,h,je,fun ij => diff (early_rename sym loop run
      (early_adjoint sym loop run p h je) (am_rev ij)).2.1⟩
  rintro ⟨_,_,i,_,p,ei,je,ne⟩
  have dir := frame_direction.mpr ((p.1.2.2 ei e).mp am_unit)
  exact ⟨i,e,fun m => ne (raw_unique sym loop run
    (raw_of_match sym loop run dir m) (early_adjoint sym loop run p ei je))⟩


/-- A difference in the two readings supplies a single motion for
    both slots whose square moves the reference. This extracts the
    unit-preserving motion from the paired changes. -/
theorem early_common (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e) (slide : Slide Q f N) (oe : N o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j) :
    ∃ D r t, Contact.Paired Q D D ∧ D e r ∧ D r t ∧ ¬ Contact.Row Q e t := by
  obtain ⟨H,G,i,j,p,ei,je,ne⟩ := phase
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have closed := repeat_closure sym loop run
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  obtain ⟨_,D,_,d,sq,_⟩ := hs_cross_squares sym comm
    (fun h => hs_closure_axes zero sym closed h) off closed (fun z => z e loop) p
  obtain ⟨r,er⟩ := d.1.1 e
  obtain ⟨t,rt⟩ := d.1.1 r
  obtain ⟨u,iu⟩ := p.2.1.1 i
  have tu := sq e i u ei iu r t er rt
  exact ⟨D,r,t,repeat_paired.mpr d,er,rt,fun et =>
    ne ((ge_rows (sc_swap sym p) iu je).mpr (am_rev (am_trans et tu)))⟩


/-- A local diagonal test yields the order distinction and the full
    path grid before geometric placement or construction of a chart. -/
theorem early_grid (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) :
    (∃ x y, ¬ Contact.Match Q x y y x) ∧
    (∃ D r t, Contact.Paired Q D D ∧ D e r ∧ D r t ∧ ¬ Contact.Row Q e t) ∧
    ∃ U, dc_grid Q e o U := by
  have phase := early_phase sym loop zero rot fe slide oe whole cover diag
  have run := ((raw_whole sym loop).mp whole).1
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  refine ⟨(early_distinction sym loop whole).mpr phase,
    early_common sym loop zero rot fe run slide oe phase,?_⟩
  obtain ⟨_,_,i,j,p,ei,je,ne⟩ := phase
  apply hs_order_grid sym (early_order sym loop zero rot fe run slide oe) zero off
    ⟨_,_,i,j,pmv_of p,ei,je,ne⟩
  intro a ea
  rcases repeat_roots sym loop run a ea with z|⟨_,_,u,q,eu,ua⟩
  · exact .inl z
  exact .inr ⟨_,_,u,pmv_of q,eu,ua⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyConjSilent
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- At a point contacting e, any live point on the same line has
    a contact along e. Pull that contact back to the unit to find a
    paired change carrying x to the point, up to its row. -/
theorem early_line_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (xt : Aligned Q x t) (live : ¬ Origin Q t) :
    ∃ U V, sc_pair Q U V ∧ U x t := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun u eu => hs_perp_line rot fe (rw_align eu))
  have axes : ∀ {v}, Aligned Q e v → SameRow Q o v ∨ ∃ L J, pmv_pair Q L J ∧ L e v :=
    fun hv => hs_closure_axes zero sym (repeat_closure sym loop run) hv
  rcases hs_axis_split sym rot fe zero axes off cover t with ⟨k,ek,tk⟩|quiet
  · obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align ek)).resolve_left
      (fun z => z t (sym _ _ tk))
    obtain ⟨y,yt⟩ := p.2.1.2.1 t
    have ye := (p.2.2 h yt).mpr (sym _ _ tk)
    have along := (p.2.1.2.2 yt x).mpr xt
    have xy := ge_touch along xe (sym _ _ ye)
    obtain ⟨z,xz⟩ := p.2.1.1 x
    have q := sc_swap sym p
    obtain ⟨_,r,sat⟩ := ge_saturate q
    exact ⟨_,_,r,sat _ _ _ xz (rw_pair_congr q xz yt xy)⟩
  obtain ⟨u,ut⟩ := rot.1.right t
  have fu := rr_quiet rot.1.flip fe ut quiet
  have eu := (cover u).resolve_left (fun ⟨v,fv,uv⟩ => fu v fv uv)
  obtain ⟨U,_,p,h⟩ := (contact_reach sym loop run eu).resolve_left
    (fun z => live ((rot.1.origin ut).mp z))
  obtain ⟨d,ed⟩ := rot.1.left e
  have move : ir_push R U d t := ⟨e,u,ed,ut,h⟩
  have xd := ((ir_pair rot.1 p).1.2.2 move x).mpr xt
  exact (hs_perp_line rot ed (total_aligned_flip xd) (sym _ _ xe)).elim


/-- On a unit contact, a blank diagonal report means that the
    entire line is silent. This conclusion needs no placement. -/
theorem early_diag_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (read : RawRead Q e x x o) : Same Q x x o := by
  intro t xt
  refine ⟨?_,fun q => (zero t q).elim⟩
  intro q
  obtain ⟨_,_,p,h⟩ := early_line_motion sym loop zero rot fe run cover xe (rw_align xt)
    (fun z => z x (sym _ _ q))
  obtain ⟨j,ej⟩ := p.1.1 e
  have jo := (read.2.1 _ _ (repeat_paired.mpr p) t j h ej).mp (sym _ _ q)
  exact (zero j (sym _ _ jo)).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyConjRead
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The transverse reference has the same unit test. Every live
    test in its direction is reached by moving a reference test
    through the perpendicular motion. -/
theorem early_transverse_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (m : Contact.Match Q f x f y) : Same Q f x y := by
  intro t ft
  obtain ⟨u,tu⟩ := rot.1.left t
  have eu := (ir_aligned rot.1 fe tu).mp (rw_align ft)
  rcases contact_reach sym loop run eu with z|⟨H,_,p,h⟩
  · have blank := (rot.1.origin tu).mpr z
    exact ⟨fun q => (blank x (sym _ _ q)).elim,fun q => (blank y (sym _ _ q)).elim⟩
  have ht : ir_push (fun i j => R j i) H f t := ⟨e,u,fe,tu,h⟩
  have hit := m _ _ (repeat_paired.mpr (ir_pair rot.1.flip p)) t t ht ht
  exact ⟨fun q => sym _ _ (hit.mp (sym _ _ q)),fun q => sym _ _ (hit.mpr (sym _ _ q))⟩


/-- Along the unit direction every point contacting e reads
    exactly the same values as e itself. -/
theorem early_unit_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (xe : Q x e) (ea : Contact.A Q e a) :
    Contact.Match Q x a e a := by
  have run := ((raw_whole sym loop).mp whole).1
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,h,k⟩
  · exact fun _ _ _ i j _ _ =>
      ⟨fun q => (z i (sym _ _ q)).elim,fun q => (z j (sym _ _ q)).elim⟩
  have read := (raw_contact sym loop whole x e).mp xe
  exact raw_second read.2.1 (rb_shift_back (sc_swap sym h)) k k


/-- At any contact of e, the reading of a cell is precisely the
    reference representative of its second input in that direction. -/
theorem early_contact_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (ea : Contact.A Q e a) : RawRead Q e x y a ↔ Same Q x y a := by
  have run := ((raw_whole sym loop).mp whole).1
  have unit := early_unit_match sym loop whole xe ea
  constructor
  · intro read t xt
    have m := raw_chain read.2.1 (raw_flip unit)
    have test (nt : ¬ Origin Q t) : Q y t ↔ Q a t := by
      obtain ⟨_,_,p,h⟩ := early_line_motion sym loop zero rot fe run cover xe (rw_align xt) nt
      have eq := m _ _ (repeat_paired.mpr p) t t h h
      exact ⟨fun q => sym _ _ (eq.mp (sym _ _ q)),fun q => sym _ _ (eq.mpr (sym _ _ q))⟩
    exact ⟨fun q => (test (fun z => z y (sym _ _ q))).mp q,
      fun q => (test (fun z => z a (sym _ _ q))).mpr q⟩
  intro same
  apply raw_of_match sym loop run ea
  intro H G p i j xi ej
  have along := ((repeat_paired.mp p).1.2.2 xi x).mp am_unit
  exact (hs_read_aligned sym same along).trans (unit H G p i j xi ej)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyConjNorm
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- If b is the transverse reading of x and d its adjoint, place
    b on the transverse axis. The resulting point has the transverse
    reading of x and reports the product b d against x. -/
theorem early_transverse_value (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (read : RawRead Q e f x b) (bd : am_star Q e o b d) (mul : am_mul Q e o b d u) :
    ∃ w, Same Q e o w ∧ Same Q f x w ∧ RawRead Q e x w u := by
  have run := ((raw_whole sym loop).mp whole).1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  rcases (early_action sym loop run zero off).mp mul with ⟨zb,zu⟩|⟨H,G,h,eb,du⟩
  · have match0 : Contact.Match Q f o e b := fun _ _ _ i j _ _ =>
      ⟨fun q => (zero i (sym _ _ q)).elim,fun q => (zb j (sym _ _ q)).elim⟩
    refine ⟨o,fun _ _ => Iff.rfl,early_transverse_agree sym loop rot fe run
      (raw_chain read.2.1 (raw_flip match0)),.inr (fun ⟨t,_,ut⟩ => zu t ut),?_,.inl zu⟩
    exact fun _ _ _ i j _ _ =>
      ⟨fun q => (zero i (sym _ _ q)).elim,fun q => (zu j (sym _ _ q)).elim⟩
  obtain ⟨w,fw⟩ := h.1.1 f
  have ff := (rot.1.edge fe fe).mpr loop
  have unit := (raw_contact sym loop whole f f).mp ff
  have inv := rb_shift_back (sc_swap sym h)
  have fw' := raw_second unit.2.1 inv fw eb
  have dx := ((early_star_iff sym loop run zero off).mp bd).2
  have xf := raw_chain (raw_transpose sym read.2.1) dx.2.1
  have eu := early_product_axis sym loop run zero off mul dx.1
  have quiet := oc_quiet sym h fw (fun t et => hs_perp_line rot fe (rw_align et))
  exact ⟨w,fun t et => ⟨fun q => (zero t q).elim,fun q => (quiet t et q).elim⟩,
    early_transverse_agree sym loop rot fe run (raw_chain read.2.1 (raw_flip fw')),
    raw_of_match sym loop run eu (raw_second xf inv fw du)⟩


/-- At every contact of the reference mark, the diagonal is one
    plus the product of the transverse reading with its adjoint.
    The only slide used is the witness for this addition. -/
theorem early_contact_norm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (xe : Q x e) (read : RawRead Q e f x b) (bd : am_star Q e o b d)
    (mul : am_mul Q e o b d u) (sum : AxisSum Q f o e u a) :
    RawRead Q e x x a := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨w,ow,xw,val⟩ := early_transverse_value sym loop zero rot fe whole read bd mul
  have wu := (early_contact_read sym loop zero rot fe whole cover xe val.1).mp val
  have ea := axis_sum_closed sym loop zero rot fe run cover sum (frame_direction.mp val.1)
  obtain ⟨_,m,oe,ua⟩ := sum
  obtain ⟨z,wz⟩ := m.toParallel.total w
  have ez := (m.toParallel.compare (fun q => q e loop) oe wz).mp ow
  have ex := rb_shift_meet sym loop xe
  have xz := both x z ((frame_directional sym).mpr
    (fun t et => (ex t et).symm.trans (ez t et)))
    ((frame_directional sym).mpr (fun t ft => (xw t ft).trans (m.along wz t ft)))
  have za := (m.toParallel.compare (fun q => q e xe) wz ua).mp wu
  exact (early_contact_read sym loop zero rot fe whole cover xe (frame_direction.mpr ea)).mpr
    (fun t xt => (xz t).trans (za t xt))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyConjRealize
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Every axial value occurs as the transverse reading of a point
    contacting the reference. -/
theorem early_realize (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (eb : Contact.A Q e b) : ∃ x, Q x e ∧ RawRead Q e f x b := by
  have run := ((raw_whole sym loop).mp whole).1
  have rep : ∃ w, Same Q e o w ∧ Contact.Match Q f w e b := by
    rcases contact_reach sym loop run (frame_direction.mp eb) with zb|⟨H,G,h,k⟩
    · exact ⟨o,fun _ _ => Iff.rfl,fun _ _ _ i j _ _ =>
        ⟨fun q => (zero i (sym _ _ q)).elim,fun q => (zb j (sym _ _ q)).elim⟩⟩
    obtain ⟨w,fw⟩ := h.1.1 f
    have quiet := oc_quiet sym h fw (fun t et => hs_perp_line rot fe (rw_align et))
    have unit := (raw_contact sym loop whole f f).mp ((rot.1.edge fe fe).mpr loop)
    exact ⟨w,fun t et => ⟨fun q => (zero t q).elim,fun q => (quiet t et q).elim⟩,
      raw_second unit.2.1 (rb_shift_back (sc_swap sym h)) fw k⟩
  obtain ⟨w,ow,read⟩ := rep
  obtain ⟨x,wx⟩ := slide.toParallel.total w
  have ex := (slide.toParallel.compare (fun q => q e loop) oe wx).mp ow
  refine ⟨x,(ex e (.inl rfl)).mp loop,raw_of_match sym loop run eb ?_⟩
  intro H G p i j fi ej
  have line := ((repeat_paired.mp p).1.2.2 fi f).mp am_unit
  exact (hs_read_aligned sym (slide.along wx) line).symm.trans (read H G p i j fi ej)


/-- A live diagonal at every contact of e is equivalent to the
    impossibility of cancelling the unit by a scalar times its adjoint. -/
theorem early_no_norm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) :
    (∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) ↔
      ¬ ∃ b d u, am_star Q e o b d ∧ am_mul Q e o b d u ∧ AxisSum Q f o e u o := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  constructor
  · rintro diag ⟨b,d,u,bd,mul,sum⟩
    have eb := ((early_star_iff sym loop run zero off).mp bd).1
    obtain ⟨x,xe,read⟩ := early_realize sym loop zero rot fe slide oe whole eb
    exact diag x o xe (early_contact_norm sym loop zero rot fe whole cover both xe read bd mul sum) zero
  intro no x a xe read za
  obtain ⟨b,fx⟩ := total f x
  obtain ⟨d,star,_,_⟩ := raw_involution sym loop run fx.1
  have bd := (early_star_iff sym loop run zero off).mpr ⟨fx.1,star⟩
  obtain ⟨u,mul⟩ := early_total sym loop run zero fx.1 d
  obtain ⟨v,uv⟩ := slide.toParallel.total u
  have sum : AxisSum Q f o e u v := ⟨_,slide,oe,uv⟩
  have value := early_contact_norm sym loop zero rot fe whole cover both xe fx bd mul sum
  have va := raw_unique sym loop run value read
  have ao : SameRow Q a o := fun t => ⟨fun h => (za t h).elim,fun h => (zero t h).elim⟩
  exact no ⟨b,d,u,bd,mul,axis_sum_move sym sum am_refl am_refl (am_trans va ao)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyCross
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Changing both inputs by the same contact symmetry carries a
    slide to a slide fixing the transported direction. -/
theorem early_push (d : Bridge Q Q R) (fe : R f e) (m : Slide Q f M) :
    Slide Q e (fun x y => ∃ a b, R a x ∧ M a b ∧ R b y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨a,ax⟩ := d.right x
    obtain ⟨b,ab⟩ := m.toParallel.total a
    obtain ⟨y,by'⟩ := d.left b
    exact ⟨y,a,b,ax,ab,by'⟩
  · intro y
    obtain ⟨b,by'⟩ := d.right y
    obtain ⟨a,ab⟩ := m.toParallel.onto b
    obtain ⟨x,ax⟩ := d.left a
    exact ⟨x,a,b,ax,ab,by'⟩
  · rintro k x y u v nk ⟨a,b,ax,ab,bu⟩ ⟨c,l,cy,cl,lv⟩
    obtain ⟨t,tk⟩ := d.right k
    have nt : ¬ Origin Q t := fun z => nk ((d.origin tk).mp z)
    have cmp := m.toParallel.compare nt ab cl
    exact ⟨fun h => hs_turn_same d tk bu lv (cmp.mp (hs_turn_same d.flip tk ax cy h)),
      fun h => hs_turn_same d tk ax cy (cmp.mpr (hs_turn_same d.flip tk bu lv h))⟩
  rintro x y ⟨a,b,ax,ab,by'⟩
  exact hs_turn_same d fe ax by' (m.along ab)


/-- The first coordinate of any point is reached by a slide of the
    blank. A positive test suffices to construct the representative. -/
theorem early_coordinate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (x : X) :
    ∃ A a, Slide Q f A ∧ A o a ∧ Same Q e x a := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  rcases hs_axis_split sym rot fe zero (hs_closure_axes zero sym (repeat_closure sym loop run))
    off cover x with ⟨t,et,xt⟩|silent
  · obtain ⟨a,ea,xa⟩ := reading_hit sym loop run (frame_direction.mpr (rw_align et)) xt
    obtain ⟨_,A,m,oa,_⟩ := axis_sum_total sym loop zero run slide oe (frame_direction.mp ea) o
    exact ⟨A,a,m,oa,(frame_directional sym).mp xa⟩
  obtain ⟨A,m,oo,_⟩ := axis_sum_left (Q:=Q) o f o
  exact ⟨A,o,m,oo,fun t et =>
    ⟨fun h => (silent t et h).elim,fun h => (zero t h).elim⟩⟩


/-- Rotate a first-coordinate slide to obtain the second coordinate.
    The common starting point is any chosen blank. -/
theorem early_coordinate_other (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (x : X) :
    ∃ B b, Slide Q e B ∧ B o b ∧ Same Q f x b := by
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨u,ux⟩ := rot.1.right x
  obtain ⟨A,a,m,oa,ua⟩ := early_coordinate sym loop zero rot fe run cover slide oe u
  obtain ⟨r,ro⟩ := rot.1.right o
  have zr := (rot.1.origin ro).mpr zero
  have er : SameRow Q o r := fun t =>
    ⟨fun q => (zero t q).elim,fun q => (zr t q).elim⟩
  obtain ⟨v,rv⟩ := m.toParallel.total r
  have av := pmx_row sym (pmx_of m.toParallel) oa rv er
  obtain ⟨b,vb⟩ := rot.1.left v
  have uv : Same Q e u v := fun t et => (ua t et).trans (av t)
  exact ⟨_,b,early_push rot.1 fe m,⟨r,v,ro,rv,vb⟩,hs_turn_same rot.1 nf ux vb (rsl_read sym p h uv)⟩


/-- Compose the two slides. Together they carry the blank onto the
    requested point, including the chosen output name. -/
theorem early_cross_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) (x : X) :
    ∃ A B, Slide Q f A ∧ Slide Q e B ∧ Chain A B o x := by
  obtain ⟨A,a,m,oa,xa⟩ := early_coordinate sym loop zero rot fe run cover slide oe x
  obtain ⟨B,b,n,ob,xb⟩ := early_coordinate_other sym loop zero rot fe run cover slide oe x
  obtain ⟨v,av⟩ := n.toParallel.total a
  have live : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have bv := (n.toParallel.compare live ob av).mp (m.along oa)
  have xv := both x v
    ((frame_directional sym).mpr (fun t et => (xa t et).trans (n.along av t et)))
    ((frame_directional sym).mpr (fun t ft => (xb t ft).trans (bv t ft)))
  exact ⟨A,_,m,axis_slide_sat n,a,oa,v,av,am_rev xv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyRay
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A live diagonal can be detected by an actual paired test.
    Otherwise comparison with the blank would succeed identically. -/
theorem early_diagonal_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (whole : WholeReading Q e) (live : ¬ RawRead Q e c c o) :
    ∃ H G i, sc_pair Q H G ∧ H c i ∧ Q i c := by
  obtain ⟨_,m⟩ := ((raw_whole sym loop).mp whole).2 c c
  rcases m.2.2 with z|⟨_,_,i,p,h,q⟩
  · apply False.elim
    apply live
    refine ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inl zero⟩
    intro H G r a b ca eb
    exact ⟨fun ab => (z b (sym _ _ ((m.2.1 H G r a b ca eb).mp ab))).elim,
      fun bo => (zero b (sym _ _ bo)).elim⟩
  exact ⟨_,_,i,repeat_paired.mp p,h,q⟩


/-- Every c-reading can be represented by a point silent along its
    perpendicular. Only the diagonal at c is tested. -/
theorem early_perp_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o) (x : X) :
    ∃ z, Same Q c x z ∧ Same Q d o z := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  obtain ⟨_,m⟩ := total c x
  rcases m.2.2 with blank|⟨_,_,t,p,ct,tx⟩
  · refine ⟨o,?_,fun _ _ => Iff.rfl⟩
    intro t along
    refine ⟨?_,fun h => (zero t h).elim⟩
    intro h
    obtain ⟨_,_,q,kt⟩ := early_line_motion sym loop zero rot fe run cover ce (rw_align along)
      (fun z => z x (sym _ _ h))
    obtain ⟨j,ej⟩ := q.1.1 e
    exact (blank j (sym _ _ ((m.2.1 _ _ (repeat_paired.mpr q) t j kt ej).mp (sym _ _ h)))).elim
  obtain ⟨_,_,i,q,ci,ic⟩ := early_diagonal_hit sym loop zero whole live
  have pair := repeat_paired.mp p
  have change := sc_join (rb_shift_back q) pair
  obtain ⟨z,cz⟩ := change.2.1.1 c
  have tz := (change.2.2 ⟨c,ci,ct⟩ cz).mp ic
  have read := rsl_read sym (rb_shift_back pair) ct (rb_shift_meet sym (sym _ _ tx) (sym _ _ tz))
  have miss : sx_quiet Q d z := oc_quiet sym (sc_swap sym change) cz
    (fun u du => hs_perp_line rot cd (rw_align du))
  exact ⟨z,read,fun u du =>
    ⟨fun h => (zero u h).elim,fun h => (miss u du h).elim⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyAcross
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A common transverse reading can be subtracted. The remaining
    points lie on the marked axis, where a single live test separates. -/
theorem early_separate_f (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (pe : Q p e) : Generation.Separates Q f p := by
  intro x y fx px
  obtain ⟨B,b,n,ob,xb⟩ := early_coordinate_other sym loop zero rot fe run cover slide oe x
  obtain ⟨u,ux⟩ := n.toParallel.onto x
  obtain ⟨v,vy⟩ := n.toParallel.onto y
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have np : ¬ Origin Q p := fun z => z e pe
  have uo := (n.toParallel.compare nf ux ob).mpr xb
  have vo := (n.toParallel.compare nf vy ob).mpr
    (fun t ft => (fx t ft).symm.trans (xb t ft))
  have eu := (cover u).resolve_left (fun ⟨t,ft,ut⟩ => zero t ((uo t ft).mp ut))
  have ev := (cover v).resolve_left (fun ⟨t,ft,vt⟩ => zero t ((vo t ft).mp vt))
  exact pmx_row sym (pmx_of n.toParallel) ux vy
    (early_conj_line sym loop run (sym _ _ pe) eu ev ((n.toParallel.compare np ux vy).mpr px))


/-- One live diagonal allows two arbitrary readings to be crossed.
    Translate the first point back to the blank, find the second
    reading there, and return by the same translation. -/
theorem early_cross_perp (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o) : Generation.Crossing Q d c := by
  have run := ((raw_whole sym loop).mp whole).1
  have nc : ¬ Origin Q c := fun z => z e ce
  have nd : ¬ Origin Q d := fun z => nc ((rot.1.origin cd).mpr z)
  intro x y
  obtain ⟨A,B,m,n,ox⟩ := early_cross_total sym loop zero rot fe run cover both slide oe x
  have p := chain_parallel m.toParallel n.toParallel
  obtain ⟨u,uy⟩ := p.onto y
  obtain ⟨z,uz,oz⟩ := early_perp_read sym loop zero rot fe whole cover ce cd live u
  obtain ⟨v,zv⟩ := p.total z
  exact ⟨v,(p.compare nd ox zv).mp oz,
    (p.compare nc zv uy).mp (fun t ct => (uz t ct).symm)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyCrossComm
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Pulling two slides back through the perpendicular symmetry
    transfers commutativity to the other direction. -/
theorem early_other_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (m : Slide Q e M) (n : Slide Q e N) (xy : M x y) (yz : N y z)
    (xu : N x u) (uv : M u v) : SameRow Q z v := by
  obtain ⟨a,ax⟩ := rot.1.right x
  obtain ⟨b,by'⟩ := rot.1.right y
  obtain ⟨c,cz⟩ := rot.1.right z
  obtain ⟨d,du⟩ := rot.1.right u
  obtain ⟨i,iv⟩ := rot.1.right v
  apply (ir_push_row rot.1 cz iv).mp
  exact axis_slide_comm sym loop zero rot fe run cover both slide oe
    (early_push rot.1.flip fe m) (early_push rot.1.flip fe n)
    ⟨x,y,ax,xy,by'⟩ ⟨y,z,by',yz,cz⟩ ⟨x,u,ax,xu,du⟩ ⟨u,v,du,uv,iv⟩


/-- Test the two compositions at the first direction. The two
    second-coordinate slides drop out of this comparison. -/
theorem early_cross_first (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (a : Slide Q f A) (b : Slide Q e B) (m : Slide Q f M) (n : Slide Q e N)
    (xy : Chain A B x y) (yz : Chain M N y z) (xu : Chain M N x u) (uv : Chain A B u v) :
    Same Q e z v := by
  obtain ⟨i,xi,iy⟩ := xy
  obtain ⟨j,yj,jz⟩ := yz
  obtain ⟨p,xp,pu⟩ := xu
  obtain ⟨q,uq,qv⟩ := uv
  obtain ⟨r,ir⟩ := m.toParallel.total i
  obtain ⟨s,ps⟩ := a.toParallel.total p
  have rs := axis_slide_comm sym loop zero rot fe run cover both slide oe a m xi ir xp ps
  have ne : ¬ Origin Q e := fun h => h e loop
  have rj := (m.toParallel.compare ne ir yj).mp (b.along iy)
  have sq := (a.toParallel.compare ne ps uq).mp (n.along pu)
  exact fun t et =>
    ((rj t et).trans (n.along jz t et)).symm.trans
      ((rs t).trans ((sq t et).trans (b.along qv t et)))


/-- The transverse test sees just the other two slides.
    Together the readings prove the equality of rows. -/
theorem early_cross_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (a : Slide Q f A) (b : Slide Q e B) (m : Slide Q f M) (n : Slide Q e N)
    (xy : Chain A B x y) (yz : Chain M N y z) (xu : Chain M N x u) (uv : Chain A B u v) :
    SameRow Q z v := by
  have first := early_cross_first sym loop zero rot fe run cover both slide oe a b m n xy yz xu uv
  refine both z v ((frame_directional sym).mpr first) ((frame_directional sym).mpr ?_)
  obtain ⟨i,xi,iy⟩ := xy
  obtain ⟨j,yj,jz⟩ := yz
  obtain ⟨p,xp,pu⟩ := xu
  obtain ⟨q,uq,qv⟩ := uv
  obtain ⟨r,xr⟩ := b.toParallel.total x
  obtain ⟨s,xs⟩ := n.toParallel.total x
  obtain ⟨c,rc⟩ := n.toParallel.total r
  obtain ⟨d,sd⟩ := b.toParallel.total s
  have cd := early_other_comm sym loop zero rot fe run cover both slide oe b n xr rc xs sd
  have nf : ¬ Origin Q f := fun h => (rot.1.origin fe).mp h e loop
  have ry := (b.toParallel.compare nf xr iy).mp (a.along xi)
  have su := (n.toParallel.compare nf xs pu).mp (m.along xp)
  have cz := (n.toParallel.compare nf rc jz).mp
    (fun t ft => (ry t ft).trans (m.along yj t ft))
  have dv := (b.toParallel.compare nf sd qv).mp
    (fun t ft => (su t ft).trans (a.along uq t ft))
  exact fun t ft => (cz t ft).symm.trans ((cd t).trans (dv t ft))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlySum
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Read a sum using a pair of slides in the two marked directions.
    The same composite takes the blank to x and y to its output. -/
def CrossSum (Q : X → X → Prop) (e f o x y z : X) : Prop :=
  ∃ A B, Slide Q f A ∧ Slide Q e B ∧ Chain A B o x ∧ Chain A B y z


theorem early_sum_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) (x y : X) :
    ∃ z, CrossSum Q e f o x y z := by
  obtain ⟨A,B,a,b,ox⟩ := early_cross_total sym loop zero rot fe run cover both slide oe x
  obtain ⟨z,yz⟩ := (chain_parallel a.toParallel b.toParallel).total y
  exact ⟨z,A,B,a,b,ox,yz⟩


theorem early_sum_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (xy : CrossSum Q e f o x y z) (yx : CrossSum Q e f o y x u) :
    SameRow Q z u := by
  obtain ⟨_,_,a,b,ox,yz⟩ := xy
  obtain ⟨_,_,m,n,oy,xu⟩ := yx
  exact early_cross_comm sym loop zero rot fe run cover both slide oe m n a b oy yz ox xu


theorem early_sum_single (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (xy : CrossSum Q e f o x y z) (xy' : CrossSum Q e f o x y u) :
    SameRow Q z u := by
  obtain ⟨_,yx⟩ := early_sum_total sym loop zero rot fe run cover both slide oe y x
  exact am_trans (early_sum_comm sym loop zero rot fe run cover both slide oe xy yx)
    (am_rev (early_sum_comm sym loop zero rot fe run cover both slide oe xy' yx))


/-- At any fixed first point a single composite works for all
    second points. This proves preservation and reflection of every
    live directional reading. -/
theorem early_sum_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (nk : ¬ Origin Q k) (xy : CrossSum Q e f o x y z) (xu : CrossSum Q e f o x u v) :
    Same Q k y u ↔ Same Q k z v := by
  obtain ⟨A,B,a,b,ox,yz⟩ := xy
  have c := chain_parallel a.toParallel b.toParallel
  obtain ⟨w,uw⟩ := c.total u
  have wv := early_sum_single sym loop zero rot fe run cover both slide oe ⟨A,B,a,b,ox,uw⟩ xu
  exact (c.compare nk yz uw).trans
    ⟨fun h t kt => (h t kt).trans (wv t),fun h t kt => (h t kt).trans (wv t).symm⟩


/-- Every blank name is a two-sided neutral input. -/
theorem early_sum_zero (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (blank : Origin Q a) (x : X) : CrossSum Q e f o a x x ∧ CrossSum Q e f o x a x := by
  have oa : SameRow Q o a := fun t =>
    ⟨fun h => (zero t h).elim,fun h => (blank t h).elim⟩
  obtain ⟨A,m,oa',xx⟩ := axis_sum_move sym (axis_sum_left o f x) oa am_refl am_refl
  have id : Slide Q e Eq := by
    refine ⟨⟨fun y => ⟨y,rfl⟩,fun y => ⟨y,rfl⟩,?_⟩,?_⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ rfl _ _
    exact Iff.rfl
  refine ⟨⟨A,Eq,m,id,⟨a,oa',rfl⟩,x,xx,rfl⟩,?_⟩
  obtain ⟨M,N,p,q,i,oi,ix⟩ := early_cross_total sym loop zero rot fe run cover both slide oe x
  obtain ⟨j,aj⟩ := p.toParallel.total a
  obtain ⟨y,jy⟩ := q.toParallel.total j
  have ij := pmx_row sym (pmx_of p.toParallel) oi aj oa
  have xy := pmx_row sym (pmx_of q.toParallel) ix jy ij
  exact ⟨M,_,p,axis_slide_sat q,⟨i,oi,x,ix,am_refl⟩,j,aj,y,jy,am_rev xy⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactCorner
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A neutral, compatible total relation reads a corner of two
    consecutive perpendicular directions. Neither an opposite nor
    any algebraic law of the relation is an input. -/
theorem contact_corner {W : X → X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (probe : ProbeSum Q W)
    (entry : W e f x) : Same Q e x e ∧ Same Q f x f := by
  have ne : ¬ Origin Q e := fun z => z e loop
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have f0 : Same Q e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have e0 : Same Q f e o := fun t ft =>
    ⟨fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  exact ⟨probe.compatible ne (fun _ _ => Iff.rfl) f0 entry (probe.zero zero e).2,
    probe.compatible nf e0 (fun _ _ => Iff.rfl) entry (probe.zero zero f).1⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyProbe
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- All contacts along a direction respect the constructed addition.
    The two inputs are compared by commuting the translations once. -/
theorem early_probe (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) : ProbeSum Q (CrossSum Q e f o) := by
  refine ⟨early_sum_total sym loop zero rot fe run cover both slide oe,
    fun blank => early_sum_zero sym loop zero rot fe run cover both slide oe blank,?_⟩
  intro k x u y v z w nk xu yv xy uv
  obtain ⟨c,uy⟩ := early_sum_total sym loop zero rot fe run cover both slide oe u y
  obtain ⟨d,yx⟩ := early_sum_total sym loop zero rot fe run cover both slide oe y x
  obtain ⟨a,yu⟩ := early_sum_total sym loop zero rot fe run cover both slide oe y u
  have zd := early_sum_comm sym loop zero rot fe run cover both slide oe xy yx
  have ac := early_sum_comm sym loop zero rot fe run cover both slide oe yu uy
  have da := (early_sum_read sym loop zero rot fe run cover both slide oe nk yx yu).mp xu
  have cw := (early_sum_read sym loop zero rot fe run cover both slide oe nk uy uv).mp yv
  exact fun t kt => (zd t).trans ((da t kt).trans ((ac t).trans (cw t kt)))


/-- Given the first argument, the second can be solved from any
    output, and agreement in each live direction is reflected. -/
theorem early_reversible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    Seed.Reversible Q (CrossSum Q e f o) := by
  refine ⟨early_probe sym loop zero rot fe run cover both slide oe,?_,
    fun nk xy xu => (early_sum_read sym loop zero rot fe run cover both slide oe nk xy xu).mpr⟩
  intro x z
  obtain ⟨A,B,a,b,ox⟩ := early_cross_total sym loop zero rot fe run cover both slide oe x
  obtain ⟨y,yz⟩ := (chain_parallel a.toParallel b.toParallel).onto z
  exact ⟨y,A,B,a,b,ox,yz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactDirections
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The converse needs no predetermined choice of transverse mark.
    Its movement is supplied by the solution itself. -/
theorem contact_directions (s : rax_solution Q e K L) (loop : Q e e) :
    DirectionTests Q e := by
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨f,R,N,⟨_,zero,_,rot,fe,slide,oe,_,turn⟩,_⟩ := hs_frame_supply w
  obtain ⟨j,ej⟩ := rot.1.left e
  have run := ((repeat_support loop).mp ⟨K,L,s⟩).1
  have ne : ¬ Origin Q e := fun z => z e loop
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have off := ge_off w.1 nf (fun t et => hs_perp_line rot fe (rw_align et))
  refine ⟨w.1,loop,run,?_,R,R,f,j,contact_transport rot.1,fe,ej,(rot.1.edge ej ej).mp loop,
    fun _ _ h _ a => rot.2 _ _ h _ (frame_direction.mp a),contact_joint w loop rot fe,?_,?_⟩
  · intro x
    obtain ⟨a,v,_⟩ := ap_total w x e
    have move := (calibration_left w (ap_scalar w v.1)).mpr v
    have ax := (calibration_move w).mp move ne
    exact ⟨a,frame_direction.mpr v.1,
      (frame_directional w.1).mpr (fun t et => (ax t et).symm)⟩
  · obtain ⟨y,fy⟩ := slide.toParallel.total f
    have fo : Same Q e f o := fun t et =>
      ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
    exact ⟨N,y,⟨slide.toParallel.total,
      fun nk xu yv => (slide.toParallel.compare nk xu yv).mp,slide.along⟩,
      fy,((slide.toParallel.compare ne fy oe).mp fo e (.inl rfl)).mpr loop⟩
  intro x xe
  obtain ⟨a,V,d,xa,ea⟩ := turn x xe
  obtain ⟨i,ei⟩ := d.left e
  have quiet := hs_axis_quiet w.1 rot fe zero
    (hs_closure_axes zero w.1 (repeat_closure w.1 loop run)) off ea
  refine ⟨V,V,a,i,contact_transport d,xa,ei,(d.edge xa ei).mp xe,?_⟩
  intro t ft at'
  obtain ⟨u,fu,au⟩ := rw_hit w.1 (rw_line.mpr (frame_direction.mp ft)) at'
  exact quiet u fu au


theorem contact_direction_iff :
    DirectionTests Q e ↔ Q e e ∧ ∃ K L, rax_solution Q e K L := by
  refine ⟨fun h => ⟨h.2.1,hs_frame_support.mp (contact_frame h)⟩,?_⟩
  rintro ⟨loop,_,_,s⟩
  exact contact_directions s loop

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactUnique
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Build the chart directly from the restored frame, before
    constructing either cubic table. -/
theorem contact_chart (h : DirectionTests Q e) : rw_at Q e := by
  obtain ⟨o,f,R,N,frame⟩ := contact_frame h
  obtain ⟨M,P,raw⟩ := hs_frame_restore frame
  have edge := ce_literal.mpr ⟨e,o,f,M,ce_iff.mpr ⟨P,raw⟩⟩
  obtain ⟨_,_,_,_,_,_,w⟩ := rw_literal.mp (ce_rows.mp edge)
  obtain ⟨_,zero,level,rot,fe,slide,oe,_⟩ := frame.1
  exact (hs_slide_level w rot fe zero slide oe).mpr level

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyAddChart
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- An axial increment of a compatible operation preserves the
    transverse reading. -/
theorem axis_sum_forward (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    {W : X → X → X → Prop} (probe : ProbeSum Q W)
    (ea : Aligned Q e a) : ContactForward Q f (W a) := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have silent := hs_axis_quiet sym rot fe zero
    (fun al => hs_closure_axes zero sym (repeat_closure sym loop run) al) off ea
  have oa : Same Q f o a := fun t ft =>
    ⟨fun h => (zero t h).elim,fun h => (silent t ft h).elim⟩
  exact
    ⟨probe.total a,fun nk h k s => probe.compatible nk (fun _ _ => Iff.rfl) s h k,
      fun {_ _} h => probe.compatible nf oa (fun _ _ => Iff.rfl) (probe.zero zero _).1 h⟩


/-- Any operation preserving all directional comparisons and having
    the blank as identity agrees with the constructed slides. The
    operation itself provides the unit slide. -/
theorem axis_sum_probe (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    {W : X → X → X → Prop} (probe : ProbeSum Q W) (ax : W a x u)
    (ea : Aligned Q e a) : AxisSum Q f o a x u := by
  have fw := axis_sum_forward sym loop zero rot fe run probe ea
  have step := axis_sum_forward sym loop zero rot fe run probe am_unit
  have slide := early_slide sym loop zero rot fe run cover both step (probe.zero zero e).2
  have oe : ∃ z, W e o z ∧ SameRow Q z e := ⟨e,(probe.zero zero e).2,am_refl⟩
  obtain ⟨v,_,m,ma,xv⟩ := axis_sum_total sym loop zero run slide oe ea x
  have uv := early_coincide sym loop zero rot fe run cover both
    fw (probe.zero zero a).2 m ma ax xv
  exact axis_sum_move sym ⟨_,m,ma,xv⟩ am_refl am_refl (am_rev uv)


/-- In a recovered geometry the slide construction gives exactly
    intrinsic addition by an axial value, including on ambient inputs. -/
theorem axis_sum_iff (h : DirectionTests Q e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) :
    AxisSum Q f o a x u ↔ Aligned Q e a ∧ IntrinsicSum Q a x u := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  have probe := (an_group w).reversible.toProbeSum
  have cover := hs_frame_cover w rot fe
  have both := contact_joint w h.2.1 rot fe
  constructor
  · intro ax
    have ea := axis_sum_axis zero cover ax
    obtain ⟨v,av⟩ := probe.total a x
    have vu := axis_sum_single h.1 h.2.1 zero rot fe h.2.2.1 cover both
      (axis_sum_probe h.1 h.2.1 zero rot fe h.2.2.1 cover both probe av ea) ax
    exact ⟨ea,(ag_rows w am_refl am_refl vu).mp av⟩
  rintro ⟨ea,ax⟩
  exact axis_sum_probe h.1 h.2.1 zero rot fe h.2.2.1 cover both probe ax ea

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyIntrinsic
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The first-coordinate test of every compatible operation is
    forced by the axial slides. -/
theorem early_probe_coordinate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    {W Z : X → X → X → Prop} (p : ProbeSum Q W) (q : ProbeSum Q Z)
    (xy : W x y u) (xy' : Z x y v) : Same Q e u v := by
  obtain ⟨A,a,m,oa,xa⟩ := early_coordinate sym loop zero rot fe run cover slide oe x
  have ea := axis_sum_axis zero cover (show AxisSum Q f o a o a from ⟨A,m,oa,oa⟩)
  obtain ⟨i,ai⟩ := p.total a y
  obtain ⟨j,aj⟩ := q.total a y
  have ij := axis_sum_single sym loop zero rot fe run cover both
    (axis_sum_probe sym loop zero rot fe run cover both p ai ea)
    (axis_sum_probe sym loop zero rot fe run cover both q aj ea)
  have ne : ¬ Origin Q e := fun z => z e loop
  have ui := p.compatible ne xa (fun _ _ => Iff.rfl) xy ai
  have vj := q.compatible ne xa (fun _ _ => Iff.rfl) xy' aj
  exact fun t et => (ui t et).trans ((ij t).trans (vj t et).symm)


/-- Rotating both candidate operations tests the second coordinate
    by the same argument. No placement of arbitrary inputs is used. -/
theorem early_probe_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    {W Z : X → X → X → Prop} (p : ProbeSum Q W) (q : ProbeSum Q Z)
    (xy : W x y u) (xy' : Z x y v) : SameRow Q u v := by
  obtain ⟨a,xa⟩ := rot.1.left x
  obtain ⟨b,yb⟩ := rot.1.left y
  obtain ⟨i,ui⟩ := rot.1.left u
  obtain ⟨j,vj⟩ := rot.1.left v
  have ij := early_probe_coordinate sym loop zero rot fe run cover both slide oe
    (push_probe rot.1 p) (push_probe rot.1 q)
    ⟨x,y,u,xa,yb,ui,xy⟩ ⟨x,y,v,xa,yb,vj,xy'⟩
  exact both u v
    ((frame_directional sym).mpr (early_probe_coordinate sym loop zero rot fe run cover both slide oe p q xy xy'))
    ((frame_directional sym).mpr (hs_turn_same rot.1.flip fe ui vj ij))


/-- The two slides compute precisely the intrinsic point sum.
    Saturation recovers each possible name for an output row. -/
theorem early_intrinsic (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) (x y z : X) :
    IntrinsicSum Q x y z ↔ CrossSum Q e f o x y z := by
  have p := early_probe sym loop zero rot fe run cover both slide oe
  refine ⟨?_,fun h => ⟨_,p,h⟩⟩
  rintro ⟨_,q,h⟩
  obtain ⟨w,xy⟩ := p.total x y
  have wz := early_probe_agree sym loop zero rot fe run cover both slide oe p q xy h
  obtain ⟨A,B,a,b,⟨i,oi,ix⟩,j,yj,jw⟩ := xy
  exact ⟨A,_,a,axis_slide_sat b,⟨i,oi,x,ix,am_refl⟩,j,yj,w,jw,wz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyLaws
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Solvability and cancellation of directional readings for the
    intrinsic operation, before the four-direction condition. -/
theorem early_intrinsic_reversible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    Seed.Reversible Q (IntrinsicSum Q) := by
  have eq := early_intrinsic sym loop zero rot fe run cover both slide oe
  have r := early_reversible sym loop zero rot fe run cover both slide oe
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro x y
    obtain ⟨z,h⟩ := r.toProbeSum.total x y
    exact ⟨z,(eq _ _ _).mpr h⟩
  · intro a za x
    exact ⟨(eq _ _ _).mpr (r.toProbeSum.zero za x).1,(eq _ _ _).mpr (r.toProbeSum.zero za x).2⟩
  · intro k x u y v z w nk xu yv xy uv
    exact r.toProbeSum.compatible nk xu yv ((eq _ _ _).mp xy) ((eq _ _ _).mp uv)
  · intro x z
    obtain ⟨y,h⟩ := r.onto x z
    exact ⟨y,(eq _ _ _).mpr h⟩
  intro k x y z u v nk xy xu
  exact r.back nk ((eq _ _ _).mp xy) ((eq _ _ _).mp xu)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyBalance
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- On the contacts of the mark a nonzero diagonal is equivalent
    to two simultaneous observable distinctions. No placement. -/
theorem early_balance (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    (∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) ↔
      (∃ x y, ¬ Contact.Match Q x y y x) ∧ (∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e) := by
  have run := ((raw_whole sym loop).mp whole).1
  have eq := early_no_norm sym loop zero rot fe slide oe whole cover both
  have step := early_interchange sym loop zero rot fe run cover both slide oe
  constructor
  · intro diag
    refine ⟨(early_grid sym loop zero rot fe slide oe whole cover diag).1,step.mpr ?_⟩
    intro ee
    exact eq.mp diag ⟨e,e,e,am_star_one,am_one_left,ee⟩
  rintro ⟨sep,move⟩
  apply eq.mpr
  rintro ⟨b,d,u,bd,mul,sum⟩
  exact early_norm_live sym loop zero rot fe run cover both slide oe
    ((early_distinction sym loop whole).mp sep) (step.mp move) bd mul sum zero


/-- Every point contacting the reference lies on a line containing
    a self-contacting representative. The normalization is constructed
    from the transverse reading and a skew square root. -/
theorem early_unitize (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) (xe : Q x e) :
    ∃ H G c, sc_pair Q H G ∧ H c x ∧ Q c c := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have sep := ((early_balance sym loop zero rot fe whole cover both slide oe).mp diag).1
  have phase := (early_distinction sym loop whole).mp sep
  obtain ⟨b,read⟩ := total f x
  obtain ⟨d,star,_,_⟩ := raw_involution sym loop run read.1
  have bd := (early_star_iff sym loop run zero off).mpr ⟨read.1,star⟩
  obtain ⟨u,mul⟩ := early_total sym loop run zero read.1 d
  obtain ⟨a,sum⟩ := axis_sum_total sym loop zero run slide oe am_unit u
  have r := early_contact_norm sym loop zero rot fe whole cover both xe read bd mul sum
  obtain ⟨j,k,jk,prod⟩ := axis_one_norm sym loop zero rot fe run cover both slide oe phase bd mul sum
  exact axis_normalize sym loop run zero off r (diag x a xe r) jk prod

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyScale
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The second slot transforms by precisely the original scalar.
    This applies to every vector, including the blank. -/
theorem early_scale_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (r : RawRead Q e x y a) (ky : am_mul Q e o k y z) (ka : am_mul Q e o k a b) :
    RawRead Q e x z b := by
  rcases (early_action sym loop run zero off).mp ky with ⟨zk,zz⟩|⟨_,_,p,h,g⟩
  · have bo := early_single sym loop run zero off ka
      ((early_action sym loop run zero off).mpr (.inl ⟨zk,zero⟩))
    have zb : Origin Q b := fun t u => zero t ((bo t).mp u)
    exact ⟨.inr (fun ⟨i,_,u⟩ => zb i u),fun _ _ _ i j _ _ =>
      ⟨fun t => (zz i (sym _ _ t)).elim,fun t => (zb j (sym _ _ t)).elim⟩,.inl zb⟩
  obtain ⟨t,at'⟩ := p.1.1 a
  have tb := early_single sym loop run zero off (am_of p h at') ka
  have et := frame_direction.mpr ((p.1.2.2 at' e).mp (frame_direction.mp r.1))
  exact early_rename sym loop run
    (raw_of_match sym loop run et (raw_second r.2.1 (rb_shift_back (sc_swap sym p)) g at')) tb


/-- Scaling the unit and the blank. -/
theorem early_scale_mark (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ea : Contact.A Q e a) : am_mul Q e o a e a ∧ am_mul Q e o a o o := by
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
  · exact ⟨(early_action sym loop run zero off).mpr (.inl ⟨z,z⟩),
      (early_action sym loop run zero off).mpr (.inl ⟨z,zero⟩)⟩
  obtain ⟨r,orr⟩ := p.1.1 o
  have zr := (sc_origin p orr).mp zero
  have ro : SameRow Q r o := fun t => ⟨fun u => (zr t u).elim,fun u => (zero t u).elim⟩
  exact ⟨am_of p h h,early_mul_move sym loop run zero off (am_of p h orr) am_refl am_refl ro⟩


/-- An orthogonal pair of self-contacting points reads exactly the
    unit on the diagonal and the blank in both other cells. -/
theorem early_orthogonal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (whole : WholeReading Q e)
    (cc : Q c c) (cd : R c d) :
    RawRead Q e c c e ∧ RawRead Q e d d e ∧ RawRead Q e c d o ∧ RawRead Q e d c o := by
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,h⟩ => zero t h)
  refine ⟨(raw_contact sym loop whole c c).mp cc,
    (raw_contact sym loop whole d d).mp ((rot.1.edge cd cd).mp cc),⟨eo,?_,.inl zero⟩,
    ⟨eo,?_,.inl zero⟩⟩
  · intro H G p i j ci _
    have ici := ((repeat_paired.mp p).1.2.2 ci c).mp am_unit
    exact ⟨fun h => (rot.2 c d cd i (total_aligned_flip ici) h).elim,
      fun h => (zero j (sym _ _ h)).elim⟩
  intro H G p i j di _
  have di' := ((repeat_paired.mp p).1.2.2 di d).mp am_unit
  exact ⟨fun h => (hs_perp_line rot cd di' (sym _ _ h)).elim,fun h => (zero j (sym _ _ h)).elim⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyIndependent
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The unit direction and the perpendicular of any contact of the
    unit separate all rows. -/
theorem early_unit_perp (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (ce : Q c e) (cd : R c d) :
    Generation.Separates Q e d := by
  intro x y ex dx
  obtain ⟨u,ux⟩ := rot.1.right x
  obtain ⟨v,vy⟩ := rot.1.right y
  exact (ir_push_row rot.1 ux vy).mp (early_separate_f sym loop zero rot fe run cover slide oe ce
    (hs_turn_same rot.1.flip fe ux vy ex) (hs_turn_same rot.1.flip cd ux vy dx))


/-- A point missed by c and its perpendicular is blank when the
    diagonal at c is live. Any positive marked reading would put
    the point in the paired orbit of c, contradicting that diagonal. -/
theorem early_perp_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o)
    (cx : Same Q c x o) (dx : Same Q d x o) : SameRow Q x o := by
  have sep : Generation.Separates Q e d := early_unit_perp sym loop zero rot fe run cover slide oe ce cd
  refine sep ?_ dx
  intro t et
  refine ⟨?_,fun q => (zero t q).elim⟩
  intro xt
  obtain ⟨a,ea,xa⟩ := reading_hit sym loop run (frame_direction.mpr (rw_align et)) xt
  have read := (frame_directional sym).mp xa
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp ea)).resolve_left
    (fun z => z t ((read t et).mp xt))
  obtain ⟨w,cw⟩ := p.1.1 c
  have wa := hs_pair_same sym (rb_shift_back p) cw h (rb_shift_meet sym ce loop)
  have silent : sx_quiet Q d w :=
    oc_quiet sym p cw (fun l dl => hs_perp_line rot cd (rw_align dl))
  have xw := sep (fun l el => (read l el).trans (wa l el).symm) (fun l dl =>
    ⟨fun q => (zero l ((dx l dl).mp q)).elim,fun q => (silent l dl q).elim⟩)
  obtain ⟨v,ov⟩ := p.1.1 o
  have zv := (sc_origin p ov).mp zero
  have co : Same Q c c o := hs_pair_same sym p cw ov (fun l cl =>
    ⟨fun q => (zero l ((cx l cl).mp ((xw l).mpr q))).elim,fun q => (zv l q).elim⟩)
  apply False.elim
  apply live
  refine ⟨.inr (fun ⟨l,_,ol⟩ => zero l ol),?_,.inl zero⟩
  intro H G r i j ci _
  have line := (r.1.2.2 ci c).mp (.inl (fun _ => Iff.rfl))
  exact ⟨fun hit => (zero i (((frame_directional sym).mpr co i line).mp (sym _ _ hit))).elim,
    fun hit => (zero j (sym _ _ hit)).elim⟩


/-- A pair of points sharing both readings can be translated back
    to a point missed by both directions and the blank itself. -/
theorem early_perp_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o) :
    Generation.Separates Q c d := by
  intro x y cx dx
  obtain ⟨A,B,m,n,oy⟩ := early_cross_total sym loop zero rot fe run cover both slide oe y
  have p := chain_parallel m.toParallel n.toParallel
  obtain ⟨u,ux⟩ := p.onto x
  have nc : ¬ Origin Q c := fun z => z e ce
  have nd : ¬ Origin Q d := fun z => nc ((rot.1.origin cd).mpr z)
  have uo := early_perp_blank sym loop zero rot fe run cover slide oe ce cd live
    ((p.compare nc ux oy).mpr cx) ((p.compare nd ux oy).mpr dx)
  exact pmx_row sym (pmx_of p) ux oy uo


/-- Arbitrary readings in the two directions are jointly realized
    and they determine a unique row. -/
theorem early_perp_coordinates (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o) :
    Generation.Crossing Q c d ∧ Generation.Separates Q c d := by
  have run := ((raw_whole sym loop).mp whole).1
  refine ⟨?_,early_perp_separate sym loop zero rot fe run cover both slide oe ce cd live⟩
  intro x y
  obtain ⟨z,yz,zx⟩ := early_cross_perp sym loop zero rot fe whole cover both slide oe ce cd live y x
  exact ⟨z,fun t ct => (zx t ct).symm,fun t dt => (yz t dt).symm⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyBasis
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A comparison on any paired preimage of the first direction
    tests every live point along that direction. -/
theorem early_basis_first (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (p : sc_pair Q H G) (cx : H c x)
    (read : Contact.Match Q c u c v) : Same Q x u v := by
  intro t xt
  have test (nt : ¬ Origin Q t) : Q t u ↔ Q t v := by
    obtain ⟨_,_,q,h⟩ := early_line_motion sym loop zero rot fe run cover xe (rw_align xt) nt
    exact read _ _ (repeat_paired.mpr (sc_join p q)) t t ⟨x,cx,h⟩ ⟨x,cx,h⟩
  exact ⟨fun a => sym _ _ ((test (fun z => z u (sym _ _ a))).mp (sym _ _ a)),
    fun b => sym _ _ ((test (fun z => z v (sym _ _ b))).mpr (sym _ _ b))⟩


/-- Pull a test along the perpendicular direction back to the
    first direction, then transport the paired action itself. -/
theorem early_basis_second (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (p : sc_pair Q H G) (cx : H c x) (cd : R c d) (xy : R x y)
    (read : Contact.Match Q d u d v) : Same Q y u v := by
  intro t yt
  obtain ⟨i,it⟩ := rot.1.right t
  have line := (ir_aligned rot.1 xy it).mpr (rw_align yt)
  have test (nt : ¬ Origin Q t) : Q t u ↔ Q t v := by
    obtain ⟨_,_,q,h⟩ := early_line_motion sym loop zero rot fe run cover xe line
      (fun z => nt ((rot.1.origin it).mp z))
    have r := ir_pair rot.1 (sc_join p q)
    exact read _ _ (repeat_paired.mpr r) t t ⟨c,i,cd,it,x,cx,h⟩ ⟨c,i,cd,it,x,cx,h⟩
  exact ⟨fun a => sym _ _ ((test (fun z => z u (sym _ _ a))).mp (sym _ _ a)),
    fun b => sym _ _ ((test (fun z => z v (sym _ _ b))).mpr (sym _ _ b))⟩


/-- The two comparisons on a rescaled point and its perpendicular
    already determine every row. -/
theorem early_basis_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False)
    (xe : Q x e) (p : sc_pair Q H G) (cx : H c x) (cd : R c d) :
    ∀ {u v}, Contact.Match Q c u c v → Contact.Match Q d u d v → SameRow Q u v := by
  intro u v first second
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨y,xy⟩ := rot.1.left x
  have sep : Generation.Separates Q x y := (early_perp_coordinates sym loop zero rot fe whole cover both slide oe
    xe xy (fun h => diag x o xe h zero)).2
  exact sep (early_basis_first sym loop zero rot fe run cover xe p cx first)
    (early_basis_second sym loop zero rot fe run cover xe p cx cd xy second)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyPairMove
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Moving the first slot by H moves its reading by the inverse
    partner. Use commutativity to pass H through each test. -/
theorem early_pair_first (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (comm : hs_pair_order Q)
    (h : sc_pair Q H G) (xu : H x u) (ba : G b a) (r : RawRead Q e x y a) :
    RawRead Q e u y b := by
  have eb := (h.2.1.2.2 ba e).mpr (frame_direction.mp r.1)
  apply raw_of_match sym loop run (frame_direction.mpr eb)
  intro A B p i j ui ej
  obtain ⟨k,ek⟩ := h.1.1 e
  obtain ⟨v,kv⟩ := p.1.1 k
  obtain ⟨l,jl⟩ := h.1.1 j
  have q := repeat_paired.mp p
  have vl := comm h q ek kv ej jl
  have read := r.2.1 _ _ (repeat_paired.mpr (sc_join h q)) i v ⟨u,xu,ui⟩ ⟨k,ek,kv⟩
  exact read.trans ((vl a).trans (h.2.2 jl ba).symm)


/-- Turning both arguments transposes the cell. The same test
    moves across the perpendicular motion by pencil balance. -/
theorem early_pair_turn (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (xu : R x u) (yv : R y v) : Contact.Match Q u v y x := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ L J, pmv_pair Q L J ∧ L e a :=
    fun h => hs_closure_axes zero sym (repeat_closure sym loop run) h
  intro H G p i j ui yj
  obtain ⟨l,jl⟩ := rot.1.left j
  have test := hs_pencil_balance sym rot fe zero slide oe axes off (repeat_paired.mp p) ui yj yv jl
  exact test.trans ((rot.1.edge xu jl).symm.trans ⟨sym _ _,sym _ _⟩)


/-- A point can be moved to a contact of e by a paired change,
    or it misses the entire reference direction. -/
theorem early_pair_split (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (x : X) :
    Same Q e x o ∨ ∃ H G u, sc_pair Q H G ∧ H x u ∧ Q u e := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  rcases hs_axis_split sym rot fe zero
    (hs_closure_axes zero sym (repeat_closure sym loop run)) off cover x with ⟨k,ek,xk⟩|quiet
  · obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align ek)).resolve_left
      (fun z => z x (sym _ _ xk))
    obtain ⟨u,ux⟩ := p.2.1.2.1 x
    exact .inr ⟨_,_,u,rb_shift_back (sc_swap sym p),ux,((sc_swap sym p).2.2 ux h).mpr xk⟩
  exact .inl (fun t et => ⟨fun q => (quiet t et q).elim,fun q => (zero t q).elim⟩)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyPairHit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- At a contact of the unit, add the two representatives and
    compare with the sum of the original arguments. Agreement in
    that direction suffices. -/
theorem early_pair_unit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (xe : Q x e) (r : RawRead Q e x y a) (s : RawRead Q e x z b)
    (sum : IntrinsicSum Q y z t) (add : AxisSum Q f o a b u) : RawRead Q e x t u := by
  have run := ((raw_whole sym loop).mp whole).1
  have ya := (early_contact_read sym loop zero rot fe whole cover xe r.1).mp r
  have zb := (early_contact_read sym loop zero rot fe whole cover xe s.1).mp s
  obtain ⟨_,p,yz⟩ := sum
  obtain ⟨v,ab⟩ := p.total a b
  have tv := p.compatible (fun q => q e xe) ya zb yz ab
  have vu := axis_sum_single sym loop zero rot fe run cover both
    (axis_sum_probe sym loop zero rot fe run cover both p ab (frame_direction.mp r.1)) add
  have eu := axis_sum_closed sym loop zero rot fe run cover add (frame_direction.mp s.1)
  exact (early_contact_read sym loop zero rot fe whole cover xe (frame_direction.mpr eu)).mpr
    (fun i xi => (tv i xi).trans (vu i))


/-- Normalize the first slot to a unit contact, add there and
    undo the paired change on the result. -/
theorem early_pair_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (comm : hs_pair_order Q) (h : sc_pair Q H G) (xv : H x v) (ve : Q v e)
    (r : RawRead Q e x y a) (s : RawRead Q e x z b)
    (sum : IntrinsicSum Q y z t) (add : AxisSum Q f o a b u) : RawRead Q e x t u := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨i,ia⟩ := h.2.1.2.1 a
  obtain ⟨j,jb⟩ := h.2.1.2.1 b
  obtain ⟨k,ku⟩ := h.2.1.2.1 u
  have ij := axis_sum_pair sym zero (rb_shift_back (sc_swap sym h)) add ia jb ku
  have first := early_pair_first sym loop run comm h xv ia r
  have second := early_pair_first sym loop run comm h xv jb s
  have read := early_pair_unit sym loop zero rot fe whole cover both ve first second sum ij
  exact early_pair_first sym loop run comm (rb_shift_back h) xv ku read


/-- The reading of a blank first input is blank at every point. -/
theorem early_pair_zero (zero : Origin Q x)
    (r : RawRead Q e x y a) : Origin Q a := by
  rcases r.2.2 with z|⟨_,_,i,p,h,q⟩
  · exact z
  exact ((sc_origin (repeat_paired.mp p) h).mp zero y q).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyPairLinear
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Add in the second slot at arbitrary points. When the direct
    normalization misses, turn all arguments together. The turned
    readings are the adjoints, which already preserve addition. -/
theorem early_linear (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (r : RawRead Q e x y a) (s : RawRead Q e x z b)
    (sum : IntrinsicSum Q y z t) (add : AxisSum Q f o a b u) : RawRead Q e x t u := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  rcases early_pair_split sym loop zero rot fe run cover x with xo|⟨_,_,_,h,xv,ve⟩
  · obtain ⟨c,xc⟩ := rot.1.left x
    rcases early_pair_split sym loop zero rot fe run cover c with co|⟨_,_,_,h,cv,ve⟩
    · obtain ⟨q,oq⟩ := rot.1.left o
      have zq := (rot.1.origin oq).mp zero
      have cq : Same Q e c q := fun i ei => (co i ei).trans
        ⟨fun p => (zero i p).elim,fun p => (zq i p).elim⟩
      have row := both x o ((frame_directional sym).mpr xo)
        ((frame_directional sym).mpr (hs_turn_same rot.1.flip fe xc oq cq))
      have zx : Origin Q x := fun i p => zero i ((row i).mp p)
      have za := early_pair_zero zx r
      have zb := early_pair_zero zx s
      obtain ⟨l,read⟩ := total x t
      have zl := early_pair_zero zx read
      have oa : SameRow Q o a := fun i => ⟨fun p => (zero i p).elim,fun p => (za i p).elim⟩
      have lu := axis_sum_single sym loop zero rot fe run cover both
        (axis_sum_move sym (axis_sum_left o f b) oa am_refl
          (show SameRow Q b l from fun i => ⟨fun p => (zb i p).elim,fun p => (zl i p).elim⟩)) add
      exact early_rename sym loop run read lu
    obtain ⟨i,yi⟩ := rot.1.left y
    obtain ⟨j,zj⟩ := rot.1.left z
    obtain ⟨k,tk⟩ := rot.1.left t
    obtain ⟨m,am,_,left⟩ := raw_involution sym loop run r.1
    obtain ⟨n,bn,_,right⟩ := raw_involution sym loop run s.1
    have first := raw_of_match sym loop run am.1 (raw_chain
      (early_pair_turn sym loop zero rot fe slide oe run xc yi) ((left _ _).mp r).2.1)
    have second := raw_of_match sym loop run bn.1 (raw_chain
      (early_pair_turn sym loop zero rot fe slide oe run xc zj) ((right _ _).mp s).2.1)
    obtain ⟨l,mn⟩ := axis_sum_total sym loop zero run slide oe (frame_direction.mp am.1) n
    have result := early_pair_hit sym loop zero rot fe whole cover both comm h cv ve first second
      (push_sum rot.1 yi zj tk sum) mn
    have ul := early_conj_add sym loop zero rot fe slide oe run cover both
      (frame_direction.mp s.1) am bn add mn
    have tx := raw_chain (raw_flip (early_pair_turn sym loop zero rot fe slide oe run xc tk))
      result.2.1
    have eu := axis_sum_closed sym loop zero rot fe run cover add (frame_direction.mp s.1)
    exact raw_of_match sym loop run (frame_direction.mpr eu)
      (raw_transpose sym (raw_chain tx (raw_flip ul.2.1)))
  exact early_pair_hit sym loop zero rot fe whole cover both comm h xv ve r s sum add

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyExpansion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Construct the point having prescribed readings in an orthogonal
    pair by adding scalar multiples of its two columns. -/
theorem early_synthesis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ortho : RawRead Q e i i e ∧ RawRead Q e j j e ∧ RawRead Q e i j o ∧ RawRead Q e j i o)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) :
    ∃ u v z, am_mul Q e o a i u ∧ am_mul Q e o b j v ∧ IntrinsicSum Q u v z ∧
      RawRead Q e i z a ∧ RawRead Q e j z b := by
  have run := ((raw_whole sym loop).mp whole).1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  obtain ⟨ii,jj,ij,ji⟩ := ortho
  obtain ⟨u,ai⟩ := early_total sym loop run zero ea i
  obtain ⟨v,bj⟩ := early_total sym loop run zero eb j
  obtain ⟨ae,ao⟩ := early_scale_mark sym loop run zero off ea
  obtain ⟨be,bo⟩ := early_scale_mark sym loop run zero off eb
  obtain ⟨z,uv⟩ := (early_intrinsic_reversible sym loop zero rot fe run cover both slide oe).toProbeSum.total u v
  exact ⟨u,v,z,ai,bj,uv,
    early_linear sym loop zero rot fe slide oe whole cover both
      (early_scale_read sym loop run zero off ii ai ae)
      (early_scale_read sym loop run zero off ij bj bo) uv
      (axis_sum_right sym loop zero run slide oe (frame_direction.mp ea)),
    early_linear sym loop zero rot fe slide oe whole cover both
      (early_scale_read sym loop run zero off ji ai ao)
      (early_scale_read sym loop run zero off jj bj be) uv (axis_sum_left o f b)⟩


/-- Expansion in any orthogonal pair that separates points. Reversed
    readings of the first input supply conjugation intrinsically. -/
theorem early_expansion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ortho : RawRead Q e i i e ∧ RawRead Q e j j e ∧ RawRead Q e i j o ∧ RawRead Q e j i o)
    (sep : ∀ {p q}, Contact.Match Q i p i q → Contact.Match Q j p j q → SameRow Q p q)
    (xi : RawRead Q e x i a) (xj : RawRead Q e x j b)
    (iy : RawRead Q e i y c) (jy : RawRead Q e j y d)
    (ca : am_mul Q e o c a u) (db : am_mul Q e o d b v)
    (add : AxisSum Q f o u v z) : RawRead Q e x y z := by
  have run := ((raw_whole sym loop).mp whole).1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  obtain ⟨s,t,w,ci,dj,st,iw,jw⟩ := early_synthesis sym loop zero rot fe whole cover both slide oe
    ortho iy.1 jy.1
  have wy := sep (raw_chain iw.2.1 (raw_flip iy.2.1)) (raw_chain jw.2.1 (raw_flip jy.2.1))
  have xs := early_scale_read sym loop run zero off xi ci ca
  have xt := early_scale_read sym loop run zero off xj dj db
  have xw := early_linear sym loop zero rot fe slide oe whole cover both xs xt st add
  exact raw_of_match sym loop run xw.1 (fun _ _ p _ _ h g =>
    (rw_column sym wy).symm.trans (xw.2.1 _ _ p _ _ h g))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyChange
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A second orthogonal pair that separates rows gives a change
    preserving the entire table. The relation between the two frames
    is just equality of the two corresponding readings. -/
theorem early_change (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ortho : RawRead Q e i i e ∧ RawRead Q e j j e ∧ RawRead Q e i j o ∧ RawRead Q e j i o)
    (sep : ∀ {p q}, Contact.Match Q i p i q → Contact.Match Q j p j q → SameRow Q p q) :
    let V := fun x y => Contact.Match Q i x e y ∧ Contact.Match Q j x f y
    (∀ x, ∃ u, V x u) ∧ (∀ u, ∃ x, V x u) ∧
      ∀ {x y p q}, V x p → V y q → Contact.Match Q x y p q := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have ff := (rot.1.edge fe fe).mpr loop
  obtain ⟨ff',ee,fo,eo⟩ := early_orthogonal sym loop zero rot whole ff fe
  have base : RawRead Q e e e e ∧ RawRead Q e f f e ∧ RawRead Q e e f o ∧ RawRead Q e f e o :=
    ⟨ee,ff',eo,fo⟩
  have det : ∀ {p q}, Contact.Match Q e p e q → Contact.Match Q f p f q → SameRow Q p q :=
    fun {p q} a b => both p q (raw_agree sym loop run a)
      ((frame_directional sym).mpr (early_transverse_agree sym loop rot fe run b))
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨a,ix⟩ := total i x
    obtain ⟨b,jx⟩ := total j x
    obtain ⟨_,_,y,_,_,_,ey,fy⟩ := early_synthesis sym loop zero rot fe whole cover both slide oe
      base ix.1 jx.1
    exact ⟨y,raw_chain ix.2.1 (raw_flip ey.2.1),raw_chain jx.2.1 (raw_flip fy.2.1)⟩
  · intro y
    obtain ⟨a,ey⟩ := total e y
    obtain ⟨b,fy⟩ := total f y
    obtain ⟨_,_,x,_,_,_,ix,jx⟩ := early_synthesis sym loop zero rot fe whole cover both slide oe
      ortho ey.1 fy.1
    exact ⟨x,raw_chain ix.2.1 (raw_flip ey.2.1),raw_chain jx.2.1 (raw_flip fy.2.1)⟩
  intro x y p q xp yq
  obtain ⟨a,xi⟩ := total x i
  obtain ⟨b,xj⟩ := total x j
  obtain ⟨c,iy⟩ := total i y
  obtain ⟨d,jy⟩ := total j y
  have pe := raw_of_match sym loop run xi.1
    (raw_chain (raw_flip (raw_transpose sym xp.1)) xi.2.1)
  have pf := raw_of_match sym loop run xj.1
    (raw_chain (raw_flip (raw_transpose sym xp.2)) xj.2.1)
  have eq := raw_of_match sym loop run iy.1 (raw_chain (raw_flip yq.1) iy.2.1)
  have fq := raw_of_match sym loop run jy.1 (raw_chain (raw_flip yq.2) jy.2.1)
  obtain ⟨u,ca⟩ := early_total sym loop run zero iy.1 a
  obtain ⟨v,db⟩ := early_total sym loop run zero jy.1 b
  have eu := early_product_axis sym loop run zero off ca xi.1
  obtain ⟨z,sum⟩ := axis_sum_total sym loop zero run slide oe (frame_direction.mp eu) v
  have xy := early_expansion sym loop zero rot fe whole cover both slide oe
    ortho sep xi xj iy jy ca db sum
  have pq := early_expansion sym loop zero rot fe whole cover both slide oe
    base det pe pf eq fq ca db sum
  exact raw_chain xy.2.1 (raw_flip pq.2.1)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyPlacement
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Carry a contact to the reference direction without changing a
    single reading of any cell. This constructs the motion whose
    existence was previously required by the placement test. -/
theorem early_placement (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) (xe : Q x e) :
    ∃ V a, Bridge Q Q V ∧ V x a ∧ Aligned Q e a ∧
      ∀ {y z u v}, V y u → V z v → ∀ b, RawRead Q e y z b ↔ RawRead Q e u v b := by
  obtain ⟨H,G,c,p,cx,cc⟩ := early_unitize sym loop zero rot fe whole cover both slide oe diag xe
  obtain ⟨d,cd⟩ := rot.1.left c
  have ortho := early_orthogonal sym loop zero rot whole cc cd
  obtain ⟨left,right,keep⟩ := early_change sym loop zero rot fe whole cover both slide oe ortho
    (early_basis_separate sym loop zero rot fe whole cover both slide oe diag xe p cx cd)
  let V := fun y u => Contact.Match Q c y e u ∧ Contact.Match Q d y f u
  have map : Bridge Q Q V :=
    ⟨left,right,fun {y z u v} h k => keep h k _ _ (repeat_paired.mpr (sc_refl Q)) y u rfl rfl⟩
  have base := early_orthogonal sym loop zero rot whole ((rot.1.edge fe fe).mpr loop) fe
  have ce : V c e := ⟨ortho.1.2.1,raw_chain ortho.2.2.2.2.1 (raw_flip base.2.2.1.2.1)⟩
  obtain ⟨a,xa⟩ := map.left x
  have ea := (ir_aligned map ce xa).mp ((p.1.2.2 cx c).mp am_unit)
  have run := ((raw_whole sym loop).mp whole).1
  refine ⟨V,a,map,xa,ea,?_⟩
  intro y z u v h k b
  have eq := keep h k
  exact ⟨fun r => raw_of_match sym loop run r.1 (raw_chain (raw_flip eq) r.2.1),
    fun r => raw_of_match sym loop run r.1 (raw_chain eq r.2.1)⟩


/-- The original directional formulation of placement follows
    with the very same transport in both slots. -/
theorem early_transport (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) :
    ∀ x, Q x e → ∃ U V a i, ContactTransport Q U V ∧
      U x a ∧ U e i ∧ Q a i ∧ ∀ t, Contact.A Q f t → ¬ Q a t := by
  intro x xe
  obtain ⟨V,a,map,xa,ea,_⟩ := early_placement sym loop zero rot fe whole cover both slide oe diag xe
  obtain ⟨i,ei⟩ := map.left e
  have run := ((raw_whole sym loop).mp whole).1
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  refine ⟨V,V,a,i,contact_transport map,xa,ei,(map.edge xa ei).mp xe,
    ?_⟩
  have quiet := hs_axis_quiet sym rot fe zero
    (fun q => hs_closure_axes zero sym (repeat_closure sym loop run) q) off ea
  have same : Same Q f a o := fun t ft =>
    ⟨fun h => (quiet t ft h).elim,fun h => (zero t h).elim⟩
  exact fun t ft hit => zero t (((frame_directional sym).mpr same t ft).mp hit)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReadingPair
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Each of the five comparison steps preserves the reading under
    every paired change. The mark is in the first slot in RawRead,
    hence the reversed arguments on the chart. -/
theorem raw_path (loop : Q e e) (run : Contact.Reproduce Q e)
    (w : rw_marked Q e o f M D P) (v : ap_value Q e o y x a) :
    RawRead Q e x y a := by
  obtain ⟨axis,q,t,p,aq,et,qp,tx,py⟩ := (calibration_value w).mpr v
  have sym := w.1
  have zero := ra_origin w
  apply raw_of_match sym loop run axis
  intro H G r i j xi ej
  have pair := repeat_paired.mp r
  obtain ⟨u,tu⟩ := pair.1.1 t
  have l := (contact_move_image sym zero aq pair ej).trans
    (contact_move_pair sym zero et pair ej tu)
  have mid := contact_move_image sym zero qp pair tu
  have right := (contact_move_pair sym zero tx pair tu xi).trans
    (contact_move_image sym zero py pair xi)
  have eq := l.trans (mid.trans right)
  exact ⟨fun h => sym _ _ (eq.mpr (sym _ _ h)),fun h => sym _ _ (eq.mp (sym _ _ h))⟩


/-- Reconstruct exactly the later pairing from Q. -/
theorem raw_pair (loop : Q e e) (run : Contact.Reproduce Q e)
    (w : rw_marked Q e o f M D P) (x y a : X) :
    RawRead Q e x y a ↔ ap_value Q e o y x a := by
  refine ⟨?_,raw_path loop run w⟩
  intro h
  obtain ⟨b,v,_⟩ := ap_total w y x
  exact ap_compat w v am_refl am_refl (raw_unique w.1 loop run (raw_path loop run w v) h)


theorem raw_complete (h : DirectionTests Q e) : WholeReading Q e := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  refine (raw_whole h.1 h.2.1).mpr ⟨h.2.2.1,?_⟩
  intro x y
  obtain ⟨a,v,_⟩ := ap_total w y x
  exact ⟨a,raw_path h.2.1 h.2.2.1 w v⟩


/-- A self-paired motion whose square moves the unit distinguishes
    the two orders without using any scalar notation. -/
theorem raw_detect_turn (loop : Q e e) (p : Contact.Paired Q H H)
    (ei : H e i) (step : H i n) (ne : ¬ Contact.Row Q e n) :
    ¬ Contact.Match Q i e e i := by
  intro m
  have ii := (p.2.2 ei ei).mp loop
  have hit := (m H H p n i step ei).mpr ii
  have dir := (p.1.2.2 step e).mp ((p.1.2.2 ei e).mp (.inl (fun _ => Iff.rfl)))
  exact ne (ge_touch (frame_direction.mp dir) loop hit)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Obtain a blank and a reversible step without any diagonal,
    placement, asymmetry or growth requirement. -/
theorem early_prepare (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (tr : ContactTransport Q R S)
    (fe : R f e) (ej : R e j) (jj : Q j j)
    (quiet : ∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) :
    hs_perp_motion Q R ∧ ∃ o T, Origin Q o ∧ Slide Q f T ∧ T o e ∧
      ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  have off : ¬ ∀ t, Contact.A Q e t := fun all => quiet f e fe e (all f) loop
  have rot := contact_perp sym loop off run tr ej jj quiet
  obtain ⟨o,zero⟩ := reading_blank sym loop rot fe run both m fy ye
  have cover := contact_cover sym loop zero rot fe run both (fun x =>
    (raw_projection sym loop whole x).imp
      (fun _ r => ⟨frame_direction.mp r.1,(frame_directional sym).mp r.2⟩))
  obtain ⟨u,ou⟩ := m.1 o
  have row := contact_land sym loop zero rot fe both m fy ye ou
  have sat := contact_saturate m
  have step : ∃ z, M o z ∧ SameRow Q z e := ⟨u,ou,row⟩
  exact ⟨rot,o,_,zero,early_slide sym loop zero rot fe run cover both sat step,
    ⟨e,step,am_refl⟩,cover⟩


/-- This is the forward direction of the new criterion. It is
    replayed independently of the older chart and the cubic tables. -/
theorem early_recover (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (tr : ContactTransport Q R S)
    (fe : R f e) (ej : R e j) (jj : Q j j)
    (quiet : ∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (sep : ∃ x y, ¬ Contact.Match Q x y y x)
    (move : ∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e) : DirectionTests Q e := by
  obtain ⟨rot,_,_,zero,slide,oe,cover⟩ := early_prepare sym loop whole tr fe ej jj quiet both m fy ye
  have diag := (early_balance sym loop zero rot fe whole cover both slide oe).mpr ⟨sep,move⟩
  have place := early_transport sym loop zero rot fe whole cover both slide oe diag
  exact ⟨sym,loop,((raw_whole sym loop).mp whole).1,raw_projection sym loop whole,
    R,S,f,j,tr,fe,ej,jj,quiet,both,⟨M,y,m,fy,ye⟩,place⟩


/-- A single self-paired orbit can supply both distinctions.
    The same change acts in both slots and preserves every direction. -/
theorem early_orbit (loop : Q e e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) :
    (∃ x y, ¬ Contact.Match Q x y y x) ∧ (∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e) := by
  obtain ⟨H,i,n,b,p,ei,step,nb,be,ne⟩ := turn
  have q := repeat_paired.mp p
  exact ⟨⟨i,e,raw_detect_turn loop p ei step ne⟩,
    ⟨n,_,_,ne,sc_join q q,⟨i,ei,step⟩,⟨b,nb,be⟩⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEarlyCycle
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The two distinct observations combine into one orbit.
    Its first return to the unit row is after four applications. -/
theorem early_cycle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    (∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) ↔ ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n := by
  have run := ((raw_whole sym loop).mp whole).1
  have balance := early_balance sym loop zero rot fe whole cover both slide oe
  refine ⟨?_,fun orbit => balance.mpr (early_orbit loop orbit)⟩
  intro diag
  obtain ⟨sep,move⟩ := balance.mp diag
  have phase := (early_distinction sym loop whole).mp sep
  have two := (early_interchange sym loop zero rot fe run cover both slide oe).mp move
  obtain ⟨D,i,j,n,p,ei,step,je,en,ij⟩ := axis_skew_motion sym loop zero rot fe run cover both
    slide oe phase
  obtain ⟨u,nu⟩ := p.1.1 n
  obtain ⟨r,orr⟩ := p.1.1 o
  have zr := (sc_origin p orr).mp zero
  have ro : SameRow Q r o := fun t => ⟨fun q => (zr t q).elim,fun q => (zero t q).elim⟩
  have uj := axis_sum_cancel_left sym loop zero rot fe run cover both
    (axis_sum_pair sym zero p en ei nu orr) ij ro
  obtain ⟨_,q,sat⟩ := hs_expand_common sym p
  exact ⟨_,i,n,j,repeat_paired.mpr q,sat _ _ _ ei am_refl,sat _ _ _ step am_refl,
    sat _ _ _ nu uj,sat _ _ _ je am_refl,fun h => two (axis_sum_move sym en am_refl (am_rev h) am_refl)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReadingDecide
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R M : X → X → Prop}
variable {e f o x y : X}

/-- A representative decides whether this row has any contact
    on the marked direction. The paired change supplies a witness. -/
theorem reading_available (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (read : ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) :
    (∃ t, Contact.A Q e t ∧ Q x t) ∨ ¬ ∃ t, Contact.A Q e t ∧ Q x t := by
  obtain ⟨a,ea,xa⟩ := read
  rcases contact_reach sym loop run (frame_direction.mp ea) with zero|⟨_,_,p,h⟩
  · exact .inr (fun ⟨t,et,xt⟩ => zero t ((xa t et).mp xt))
  obtain ⟨t,ht⟩ := p.2.1.1 e
  have et := frame_direction.mpr ((p.2.1.2.2 ht e).mp am_unit)
  exact .inl ⟨t,et,(xa t et).mpr ((p.2.2 h ht).mp loop)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReadingGeometry
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A diagonal reading can be blank precisely at a blank input. -/
theorem raw_diagonal (h : DirectionTests Q e) (d : RawRead Q e x x a) :
    Origin Q a ↔ Origin Q x := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  have val := (raw_pair h.2.1 h.2.2.1 w x x a).mp d
  exact (am_is_zero w).trans ((ah_anisotropic w val).trans (am_is_zero w).symm)


/-- For a proposed whole-table rule the remaining geometric tests
    are visible in the theorem statement. No new definition of the
    primitive datum is needed. -/
theorem raw_criterion :
    DirectionTests Q e ↔ (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) ∧
      ∀ x, Q x e → ∃ U V a i, ContactTransport Q U V ∧
        U x a ∧ U e i ∧ Q a i ∧ ∀ t, Contact.A Q f t → ¬ Q a t := by
  refine ⟨fun h => ⟨h.1,h.2.1,raw_complete h,h.2.2.2.2⟩,?_⟩
  rintro ⟨sym,loop,all,rest⟩
  exact ⟨sym,loop,((raw_whole sym loop).mp all).1,raw_projection sym loop all,rest⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactArithmetic
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Multiplication by a scalar is the paired change with the indicated
    first image. Blank input and output give the zero branch. -/
theorem contact_multiply (h : DirectionTests Q e) (zero : Origin Q o) (a x z : X) :
    am_mul Q e o a x z ↔ (Origin Q a ∧ Origin Q z) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x z := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  constructor
  · rintro (⟨ao,zo⟩|⟨H,G,p,ea,xz⟩)
    · exact .inl ⟨fun t h => zero t ((ao t).mp h),fun t h => zero t ((zo t).mp h)⟩
    exact .inr ⟨H,G,repeat_paired.mpr (am_exact w p),ea,xz⟩
  rintro (⟨za,zz⟩|⟨H,G,p,ea,xz⟩)
  · have row {u} (zu : Origin Q u) : SameRow Q u o := fun t =>
      ⟨fun h => (zu t h).elim,fun h => (zero t h).elim⟩
    exact .inl ⟨row za,row zz⟩
  exact am_of (repeat_paired.mp p) ea xz

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLocalAnchor
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A local reading diagram. The first axis gives a, its reading at
    the common contact d gives b on the other axis. Crossing b with
    the unit gives c. Read c back at d on the first axis to get u.
    The two final readings of z are then prescribed. -/
def LocalAnchor (Q : X → X → Prop) (e f d x z : X) :=
  Contact.Agree Q f x z ∧
    ∃ a b c u, Contact.A Q e a ∧ Contact.Agree Q e x a ∧
      Contact.A Q f b ∧ Contact.Agree Q d a b ∧
      Q c e ∧ Contact.Agree Q f b c ∧
      Contact.A Q e u ∧ Contact.Agree Q d u c ∧ Contact.Agree Q e z u


/-- The second axis also has its rows distinguished by any one
    direction meeting its mark. Pull the readings onto the first axis. -/
theorem local_other_line (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (df : Q d f) (fx : Contact.A Q f x) (fy : Contact.A Q f y)
    (same : Contact.Agree Q d x y) : SameRow Q x y := by
  obtain ⟨p,dp⟩ := rot.1.left d
  obtain ⟨u,xu⟩ := rot.1.left x
  obtain ⟨v,yv⟩ := rot.1.left y
  have uv := early_conj_line sym loop run ((rot.1.edge fe dp).mp (sym _ _ df))
    ((ir_aligned rot.1 fe xu).mp (frame_direction.mp fx))
    ((ir_aligned rot.1 fe yv).mp (frame_direction.mp fy))
    (hs_turn_same rot.1 dp xu yv ((frame_directional sym).mp same))
  exact (ir_push_row rot.1 xu yv).mpr uv


/-- Each corner lies in the same row. The local diagram is independent
    of that row's name, even before a forward change is available. -/
theorem local_corner (sym : ∀ x y, Q x y → Q y x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (de : Q d e) (df : Q d f) (pe : Q p e) (pf : Q p f) :
    SameRow Q d p :=
  both d p ((frame_directional sym).mpr (rb_shift_meet sym de pe))
    ((frame_directional sym).mpr (rb_shift_meet sym df pf))


theorem local_rename (dp : SameRow Q d p) (h : LocalAnchor Q e f d x z) :
    LocalAnchor Q e f p x z := by
  obtain ⟨fx,a,b,c,u,ea,xa,fb,ab,ce,bc,eu,uc,zu⟩ := h
  have incl : ∀ t, Contact.A Q p t → Contact.A Q d t := fun _ pt =>
    frame_direction.mpr (total_aligned_flip
      (am_along (total_aligned_flip (frame_direction.mp pt)) (am_rev dp)))
  exact ⟨fx,a,b,c,u,ea,xa,fb,fun t pt => ab t (incl t pt),ce,bc,eu,
    fun t pt => uc t (incl t pt),zu⟩


/-- Gluing is forced. Compare the two diagrams successively at
    the first axis, second axis, crossing, first axis and output. -/
theorem local_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (de : Q d e) (df : Q d f) (l : LocalAnchor Q e f d x y)
    (r : LocalAnchor Q e f d x z) : SameRow Q y z := by
  obtain ⟨xy,a,b,c,u,ea,xa,fb,ab,ce,bc,eu,uc,yu⟩ := l
  obtain ⟨xz,i,j,k,v,ei,xi,fj,ij,ke,jk,ev,vk,zv⟩ := r
  have ai := early_conj_line sym loop run loop (frame_direction.mp ea) (frame_direction.mp ei)
    ((frame_directional sym).mp (fun t et => (xa t et).symm.trans (xi t et)))
  have bj := local_other_line sym loop rot fe run df fb fj
    (fun t dt => (ab t dt).symm.trans ((ai t).trans (ij t dt)))
  have ck := both c k ((frame_directional sym).mpr (rb_shift_meet sym ce ke))
    (fun t ft => (bc t ft).symm.trans ((bj t).trans (jk t ft)))
  have uv := early_conj_line sym loop run (sym _ _ de) (frame_direction.mp eu) (frame_direction.mp ev)
    ((frame_directional sym).mp (fun t dt => (uc t dt).trans ((ck t).trans (vk t dt).symm)))
  exact both y z (fun t et => (yu t et).trans ((uv t).trans (zv t et).symm))
    (fun t ft => (xy t ft).symm.trans (xz t ft))


/-- Each common contact itself completes the transverse mark's
    diagram. The two initial projections are blank. -/
theorem local_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (de : Q d e) (df : Q d f) : LocalAnchor Q e f d f d := by
  have ff := (rot.1.edge fe fe).mpr loop
  exact ⟨(frame_directional sym).mpr (rb_shift_meet sym ff df),o,o,e,e,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),
    fun t et => ⟨fun h => (hs_perp_line rot fe (frame_direction.mp et) h).elim,
      fun h => (zero t h).elim⟩,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ _ => Iff.rfl,loop,
    fun t ft => ⟨fun h => (zero t h).elim,fun h =>
      (rot.2 f e fe t (total_aligned_flip (frame_direction.mp ft)) (sym _ _ h)).elim⟩,
    .inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl,
    (frame_directional sym).mpr (rb_shift_meet sym de loop)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLocalGlue
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The common contact identifies a point on the second axis for
    every first-axis reading. The blank requires no paired motion. -/
theorem local_balance (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (de : Q d e) (df : Q d f) (ea : Contact.A Q e a) :
    ∃ b, Contact.A Q f b ∧ Same Q d a b ∧ sx_quiet Q e b := by
  rcases contact_reach sym loop run (frame_direction.mp ea) with za|⟨_,_,p,h⟩
  · exact ⟨a,.inr (fun ⟨t,_,at'⟩ => za t at'),fun _ _ => Iff.rfl,fun t _ => za t⟩
  obtain ⟨b,fb⟩ := p.1.1 f
  have ef := rb_shift_meet sym (sym _ _ de) (sym _ _ df)
  exact ⟨b,frame_direction.mpr ((p.1.2.2 fb f).mp am_unit),
    hs_pair_same sym (rb_shift_back p) h fb ef,
    oc_quiet sym p fb (fun t et => hs_perp_line rot fe (rw_align et))⟩


/-- A compatible change completes the diagram at each point for
    every possible name of the common contact. -/
theorem local_from_change (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (de : Q d e) (df : Q d f) (xz : M x z) : LocalAnchor Q e f d x z := by
  have run := ((raw_whole sym loop).mp whole).1
  have read := raw_projection sym loop whole
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run read
  have cover := contact_cover sym loop zero rot fe run both (fun p =>
    (read p).imp (fun _ r => ⟨frame_direction.mp r.1,(frame_directional sym).mp r.2⟩))
  obtain ⟨a,ea,xa⟩ := read x
  obtain ⟨b,fb,ab,quiet⟩ := local_balance sym loop rot fe run de df ea
  obtain ⟨u,au⟩ := m.1 a
  obtain ⟨c,bc⟩ := m.1 b
  have ne : ¬ Origin Q e := fun h => h e loop
  have nd : ¬ Origin Q d := fun h => h e de
  have bf : Same Q e b f := fun t et =>
    ⟨fun h => (quiet t et h).elim,fun h => (hs_perp_line rot fe (rw_align et) h).elim⟩
  have ce := (m.2.1 ne bc fy bf e (.inl rfl)).mpr ye
  have fa : sx_quiet Q f a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with za|⟨_,_,p,h⟩
    · exact fun t _ => za t
    exact oc_quiet sym p h (fun t ft et =>
      rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))
  have eu := (cover u).resolve_left (fun ⟨t,ft,ut⟩ => fa t ft ((m.2.2 au t ft).mpr ut))
  exact ⟨(frame_directional sym).mpr (m.2.2 xz),a,b,c,u,ea,xa,fb,
    (frame_directional sym).mpr ab,ce,(frame_directional sym).mpr (m.2.2 bc),
    frame_direction.mpr eu,(frame_directional sym).mpr (m.2.1 nd au bc ab),
    (frame_directional sym).mpr (m.2.1 ne xz au ((frame_directional sym).mp xa))⟩


/-- Every corner passes each simultaneous test. -/
theorem local_forward_pair (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fa : M f a) (ae : Q a e) (de : Q d e) (df : Q d f) :
    ∀ k x y, (¬ ∀ t, ¬ Q k t) → Contact.Agree Q k x y →
      ∃ u v, LocalAnchor Q e f d x u ∧ LocalAnchor Q e f d y v ∧ Contact.Agree Q k u v := by
  intro k x y nk same
  obtain ⟨u,xu⟩ := m.1 x
  obtain ⟨v,yv⟩ := m.1 y
  exact ⟨u,v,local_from_change sym loop whole rot fe both m fa ae de df xu,
    local_from_change sym loop whole rot fe both m fa ae de df yv,
    (frame_directional sym).mpr (m.2.1 nk xu yv ((frame_directional sym).mp same))⟩


/-- One compatible pair at a time suffices. Testing x against itself
    produces a completion. Uniqueness transfers every pair test to
    all completions without choosing any of their names. -/
theorem local_glue (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (de : Q d e) (df : Q d f)
    (test : ∀ k x y, (¬ ∀ t, ¬ Q k t) → Contact.Agree Q k x y →
      ∃ u v, LocalAnchor Q e f d x u ∧ LocalAnchor Q e f d y v ∧ Contact.Agree Q k u v) :
    ContactForward Q f (LocalAnchor Q e f d) := by
  refine ⟨?_,?_,fun h => (frame_directional sym).mp h.1⟩
  · intro x
    obtain ⟨u,_,xu,_⟩ := test e x x (fun z => z e loop) (fun _ _ => Iff.rfl)
    exact ⟨u,xu⟩
  intro k x y u v nk xu yv xy
  obtain ⟨p,q,xp,yq,pq⟩ := test k x y nk ((frame_directional sym).mpr xy)
  have up := local_unique sym loop rot fe run both de df xu xp
  have qv := local_unique sym loop rot fe run both de df yq yv
  exact (frame_directional sym).mp (fun t kt => (up t).trans ((pq t kt).trans (qv t)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLocalFibre
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Reproduction of contact as the unit reading in reverse order forces
    symmetry and calibrates the unit. The converse uses total return. -/
theorem local_unit (whole : WholeReading Q e) :
    (∀ x y, Q x y ↔ RawRead Q e y x e) ↔
      (∀ x y, Q x y → Q y x) ∧ Q e e := by
  constructor
  · intro same
    obtain ⟨_,_,_,_,eq⟩ := whole e e
    have w := (eq e).mp ⟨.inl (fun _ => Iff.rfl),raw_self⟩
    have loop : Q e e := by
      apply (same e e).mpr
      refine ⟨w.1,raw_self,?_⟩
      rcases w.2.2 with z|⟨H,G,i,p,vi,iu⟩
      · exact .inl z
      obtain ⟨j,ej⟩ := p.1.1 e
      exact .inr ⟨H,G,j,p,ej,(w.2.1 H G p i j vi ej).mp iu⟩
    exact ⟨fun x y h => (((same x y).mp h).2.1 Eq Eq
      (repeat_paired.mpr (sc_refl Q)) y e rfl rfl).mpr loop,loop⟩
  rintro ⟨sym,loop⟩ x y
  exact (Iff.intro (sym x y) (sym y x)).trans (raw_contact sym loop whole y x)


/-- Only one fibre of (5) is tested. The mark has a blank transverse
    reading. Every point with that reading should belong to (4) at e. -/
theorem local_cover (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (fibre : ∀ x, Contact.Agree Q f x e → Contact.A Q e x) (x : X) :
    (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  have read : ∀ y, ∃ a, Aligned Q e a ∧ Same Q e y a := fun y =>
    (raw_projection sym loop whole y).imp
      (fun _ h => ⟨frame_direction.mp h.1,(frame_directional sym).mp h.2⟩)
  obtain ⟨y,xy⟩ := rot.1.left x
  obtain ⟨a,ea,ya⟩ := read y
  rcases contact_reach sym loop run ea with blank|⟨H,G,p,h⟩
  · have fx := rr_quiet rot.1.flip fe xy (show sx_quiet Q e y from
      fun t et yt => blank t ((ya t et).mp yt))
    exact .inr (frame_direction.mp (fibre x ((frame_directional sym).mpr (fun t ft =>
      ⟨fun h => (fx t ft h).elim,fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim⟩))))
  obtain ⟨u,eu⟩ := p.2.1.1 e
  have along := (p.2.1.2.2 eu e).mp am_unit
  have yu := ((rw_same sym).mpr ya u (rw_line.mpr along)).mpr ((p.2.2 h eu).mp loop)
  obtain ⟨t,tu⟩ := rot.1.right u
  exact .inl (rw_hit sym (rw_line.mpr ((ir_aligned rot.1 fe tu).mpr along))
    ((rot.1.edge xy tu).mpr yu))


/-- Any direction meeting the first axis has all its readings
    represented there. Move one contact to the reference first. -/
theorem local_proxy (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (et : Radial Q e t) (kt : Q k t) (x : X) :
    ∃ a, Aligned Q e a ∧ Same Q k x a := by
  obtain ⟨run,read⟩ := (raw_whole sym loop).mp whole
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align et)).resolve_left
    (fun z => z k (sym _ _ kt))
  obtain ⟨u,uk⟩ := p.2.1.2.1 k
  have ue := (p.2.2 h uk).mpr (sym _ _ kt)
  obtain ⟨a,r⟩ := read u x
  have s := (early_contact_read sym loop zero rot fe whole cover (sym _ _ ue) r.1).mp r
  exact ⟨a,frame_direction.mp r.1,rsl_read sym (sc_swap sym p) uk s⟩


/-- The representatives of every live test can be found on one
    of the two axes. No joint separation is used. -/
theorem local_represent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (live : ¬ Origin Q k) (x : X) :
    ∃ a, (Aligned Q e a ∨ Aligned Q f a) ∧ Same Q k x a := by
  rcases cover k with ⟨t,ft,kt⟩|ek
  · obtain ⟨u,ku⟩ := rot.1.left k
    obtain ⟨v,xv⟩ := rot.1.left x
    obtain ⟨w,tw,_,ew⟩ := rot.1.ray fe ft
    obtain ⟨b,eb,vb⟩ := local_proxy sym loop zero rot fe whole cover ew
      ((rot.1.edge ku tw).mp kt) v
    obtain ⟨a,ab⟩ := rot.1.right b
    exact ⟨a,.inr ((ir_aligned rot.1 fe ab).mpr eb),hs_turn_same rot.1.flip ku xv ab vb⟩
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run ek).resolve_left live
  obtain ⟨a,ea,xa⟩ := raw_projection sym loop whole x
  exact ⟨a,.inl (frame_direction.mp ea),rsl_read sym p h ((frame_directional sym).mp xa)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLocalCompare
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The diagram at the blank has the unit as an output without
    requiring a specified common contact or any separation test. -/
theorem local_origin (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) : LocalAnchor Q e f d o e := by
  have oe : Contact.Agree Q f o e := fun t ft =>
    ⟨fun h => (zero t h).elim,fun h =>
      (rot.2 f e fe t (total_aligned_flip (frame_direction.mp ft)) (sym _ _ h)).elim⟩
  exact ⟨oe,o,o,e,e,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ _ => Iff.rfl,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ _ => Iff.rfl,loop,oe,
    .inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩


/-- A live direction missing the first axis is a rescaling of f.
    Its preimage and the preimage of f both lie on the first axis.
    Move between them there and transport the move back. -/
theorem local_transverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (live : ¬ Origin Q k) (silent : Same Q e k o) :
    ∃ A B, sc_pair Q A B ∧ A f k := by
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨u,uk⟩ := rot.1.right k
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  have fu := rr_quiet rot.1.flip fe uk (fun t et kt => zero t ((silent t et).mp kt))
  have eu := (cover u).resolve_left (fun ⟨t,ft,ut⟩ => fu t ft ut)
  obtain ⟨_,_,q,qn⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨_,_,p,pu⟩ := (contact_reach sym loop run eu).resolve_left
    (fun z => live ((rot.1.origin uk).mp z))
  exact ⟨_,_,ir_pair rot.1 (sc_join (rb_shift_back q) p),n,u,nf,uk,e,qn,pu⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLocalRigid
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The quiet fibre transports to the other axis. A forward change
    fixing the blank fixes that entire axis by a single reading there. -/
theorem local_other_fixed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oo : M o o)
    (fx : Aligned Q f x) (xy : M x y) : SameRow Q x y := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨u,ux⟩ := rot.1.right x
  obtain ⟨v,vy⟩ := rot.1.right y
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  have eu := (p.1.2.2 h u).mpr (total_aligned_flip ((ir_aligned rot.1 nf ux).mpr fx))
  have live : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym live (fun t et => hs_perp_line rot fe (rw_align et))
  have fu := hs_axis_quiet sym rot fe zero (hs_closure_axes zero sym (repeat_closure sym loop run))
    off (total_aligned_flip eu)
  have ex := rr_quiet rot.1 fe ux fu
  have yo := m.2.1 (show ¬ Origin Q e from fun z => z e loop) xy oo
    (fun t et => ⟨fun q => (ex t et q).elim,fun q => (zero t q).elim⟩)
  have fv := rr_quiet rot.1.flip fe vy (fun t et yt => zero t ((yo t et).mp yt))
  have ev := (cover v).resolve_left (fun ⟨t,ft,vt⟩ => fv t ft vt)
  have nv := hs_turn_same rot.1.flip nf ux vy (m.2.2 xy)
  exact (ir_push_row rot.1 ux vy).mp (early_conj_line sym loop run loop
    (total_aligned_flip eu) ev (rsl_read sym (rb_shift_back p) h nv))


/-- The fixed transverse mark detects any movement along the
    first axis without assuming separation. -/
theorem local_axis_fixed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oo : M o o)
    (ex : Aligned Q e x) (live : ¬ Origin Q x) (xy : M x y) : SameRow Q x y := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨v,fv⟩ := m.1 f
  have row := local_other_fixed sym loop zero rot fe whole cover m oo am_unit fv
  obtain ⟨_,_,p,px⟩ := (contact_reach sym loop run ex).resolve_left live
  have fx : sx_quiet Q f x := oc_quiet sym p px (fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))
  have ey := (cover y).resolve_left
    (fun ⟨t,ft,yt⟩ => fx t ft ((m.2.2 xy t ft).mpr yt))
  have ax := total_aligned_flip ((p.1.2.2 px y).mp (total_aligned_flip ey))
  rcases rw_line.mpr ax with same|apart
  · exact same
  have along : Aligned Q f x := by
    apply rw_align
    right
    rintro ⟨t,ft,xt⟩
    have nt : ¬ Origin Q t := fun z => z x (sym _ _ xt)
    have test := m.2.1 nt fv xy (rb_shift_meet sym ft xt)
    exact apart ⟨t,xt,(test t (.inl rfl)).mp ((row t).mp ft)⟩
  exact (rot.2 f e fe e (total_aligned_flip ((p.1.2.2 px f).mpr along)) loop).elim


/-- For a live direction, compare a point to a representative on
    a fixed axis. This suffices even for a change acting only forward. -/
theorem local_rigid (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oo : M o o) (xy : M x y) : SameRow Q x y := by
  have run := ((raw_whole sym loop).mp whole).1
  intro t
  have test (nt : ¬ Origin Q t) : Q x t ↔ Q y t := by
    obtain ⟨a,ax,xa⟩ := local_represent sym loop zero rot fe whole cover nt x
    obtain ⟨b,ab⟩ := m.1 a
    have fixed : Q a t ↔ Q b t := by
      rcases ax with ea|fa
      · rcases contact_reach sym loop run ea with blank|⟨_,_,p,h⟩
        · have bo := m.2.1 nt ab oo (fun u _ =>
            ⟨fun q => (blank u q).elim,fun q => (zero u q).elim⟩)
          exact (Iff.intro (fun q => (blank t q).elim) (fun q => (zero t q).elim)).trans
            (bo t (.inl rfl)).symm
        have live : ¬ Origin Q a := fun z => (sc_origin p h).mpr z e loop
        exact local_axis_fixed sym loop zero rot fe whole cover m oo ea live ab t
      exact local_other_fixed sym loop zero rot fe whole cover m oo fa ab t
    exact (xa t (.inl rfl)).trans (fixed.trans ((m.2.1 nt xy ab xa) t (.inl rfl)).symm)
  exact ⟨fun q => (test (fun z => z x (sym _ _ q))).mp q,
    fun q => (test (fun z => z y (sym _ _ q))).mpr q⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLocalSeparation
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Conjugate the shift to move to its predecessor. The composite
    fixes the blank, so rigidity proves reversibility before separation. -/
theorem local_slide (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oe : M o e) :
    Slide Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  have run := ((raw_whole sym loop).mp whole).1
  let A := fun x y => ∃ z, M x z ∧ SameRow Q z y
  have p : ContactForward Q f A := contact_saturate m
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,pair,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨H,q,sat⟩ := ge_saturate pair
  obtain ⟨r,orr⟩ := pair.1.1 o
  have zr := (sc_origin pair orr).mp zero
  have oo := sat o r o orr (fun t => ⟨fun h => (zr t h).elim,fun h => (zero t h).elim⟩)
  let N := fun x y => ∃ a b, H a x ∧ A a b ∧ H b y
  obtain ⟨b,surj⟩ := contact_conjugate sym p q
  have on' : N o n := ⟨o,e,oo,⟨e,oe,am_refl⟩,sat _ _ _ h am_refl⟩
  obtain ⟨z,nz⟩ := m.1 n
  have blank := contact_predecessor sym loop zero rot fe run cover nf m oe nz
  have no : A n o := ⟨z,nz,fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩⟩
  have id {x y z} (xy : N x y) (yz : A y z) : SameRow Q x z := by
    refine local_rigid (M:=Chain N A) sym loop zero rot fe whole cover
      ⟨?_,?_,?_⟩ ⟨n,on',no⟩ ⟨y,xy,yz⟩
    · intro u
      obtain ⟨v,uv⟩ := b.1 u
      obtain ⟨w,vw⟩ := p.1 v
      exact ⟨w,v,uv,vw⟩
    · rintro _ _ _ _ _ nk ⟨_,l,q⟩ ⟨_,r,s⟩ same
      exact p.2.1 nk q s (b.2.1 nk l r same)
    rintro a c ⟨_,l,q⟩ t ft
    exact (b.2.2 l t ft).trans (p.2.2 q t ft)
  have onto : ∀ y, ∃ x, A x y := by
    intro y
    obtain ⟨x,yx⟩ := b.1 y
    obtain ⟨u,xu⟩ := m.1 x
    exact ⟨x,u,xu,am_rev (id yx ⟨u,xu,am_refl⟩)⟩
  refine ⟨⟨p.1,onto,?_⟩,p.2.2⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.1 nk xu yv,?_⟩
  intro same
  obtain ⟨i,ix⟩ := surj onto x
  obtain ⟨j,jy⟩ := surj onto y
  exact b.2.1 nk ix jy (fun t kt =>
    (id ix xu t).trans ((same t kt).trans (id jy yv t).symm))


/-- A single fibre determines joint separation. Translate the
    common transverse reading to the blank and separate there. -/
theorem local_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (fibre : ∀ x, Contact.Agree Q f x e → Contact.A Q e x)
    (zero : Origin Q o) (m : ContactForward Q f M) (oe : M o e) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  have run := ((raw_whole sym loop).mp whole).1
  have cover := local_cover sym loop whole rot fe fibre
  have slide := local_slide sym loop zero rot fe whole cover m oe
  intro x y a b
  exact early_separate_f sym loop zero rot fe run cover slide ⟨e,oe,am_refl⟩ loop
    ((frame_directional sym).mp b) ((frame_directional sym).mp a)


/-- With separation the blank transverse fibre is exactly the
    direction of the unit, including all names of each row. -/
theorem local_polar (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (x : X) : Contact.Agree Q f x e ↔ Contact.A Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  have quiet (a : X) (ea : Contact.A Q e a) : Contact.Agree Q f a e := by
    have base : sx_quiet Q f e := fun t ft et =>
      rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et)
    have miss : sx_quiet Q f a := by
      rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
      · exact fun t _ => z t
      exact oc_quiet sym p h base
    exact (frame_directional sym).mpr (fun t ft =>
      ⟨fun q => (miss t ft q).elim,fun q => (base t ft q).elim⟩)
  refine ⟨?_,quiet x⟩
  intro s
  obtain ⟨a,ea,xa⟩ := raw_projection sym loop whole x
  have ax := both a x (fun t et => (xa t et).symm)
    (fun t ft => (quiet a ea t ft).trans (s t ft).symm)
  exact frame_direction.mpr (am_along (frame_direction.mp ea) ax)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLocalUnit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The same unit and the same inputs, on every occurrence of the
    diagram. The common contact can vary freely between evaluations. -/
def LocalStep (Q : X → X → Prop) (e f x u : X) :=
  ∃ d, Q d e ∧ Q d f ∧ LocalAnchor Q e f d x u


theorem local_step_of_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) :
    ContactForward Q f (LocalStep Q e f) := by
  have run := ((raw_whole sym loop).mp whole).1
  have yf := (m.2.2 fy f (.inl rfl)).mp ((rot.1.edge fe fe).mpr loop)
  have eq (x z : X) : LocalStep Q e f x z ↔ LocalAnchor Q e f y x z := by
    refine ⟨?_,fun h => ⟨y,ye,yf,h⟩⟩
    rintro ⟨d,de,df,h⟩
    exact local_rename (local_corner sym both de df ye yf) h
  have test := local_forward_pair sym loop whole rot fe both m fy ye ye yf
  have p := local_glue sym loop rot fe run both ye yf test
  refine ⟨fun x => (p.1 x).imp (fun z h => (eq x z).mpr h),?_,?_⟩
  · intro k x a u v nk xu av
    exact p.2.1 nk ((eq x u).mp xu) ((eq a v).mp av)
  intro x u xu
  exact p.2.2 ((eq x u).mp xu)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLocalPinAxis
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Normalize a positive axial reading that is silent in the transverse
    direction. Only the one fibre at the contact of e is tested. -/
theorem pin_split (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e)
    (pin : ∀ x, Q x e → sx_quiet Q f x → SameRow Q x e)
    (miss : sx_quiet Q f x) :
    Aligned Q e x ∨ sx_quiet Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨a,ea,xa⟩ := raw_projection sym loop whole x
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
  · exact .inr (fun t et xt => z t ((xa t (frame_direction.mpr (rw_align et))).mp xt))
  obtain ⟨b,k⟩ := p.2.1.1 e
  have eb := (p.2.1.2.2 k e).mp am_unit
  have xb := (xa b (frame_direction.mpr eb)).mpr ((p.2.2 h k).mp loop)
  obtain ⟨u,ux⟩ := p.1.2.1 x
  have ue := (p.2.2 ux k).mpr xb
  have row := pin u ue (oc_quiet sym (rb_shift_back p) ux miss)
  exact .inl ((p.1.2.2 ux e).mp (am_along am_unit (am_rev row)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLocalKernels
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A single cubic action on the original directional readings,
    in both orders. The inverse at a pole is treated separately. -/
theorem local_faces (w : rw_marked Q e o f M D P) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
      let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o))) := by
  intro S
  have unit (z a : X) : S z e a ↔ ac_shift Q e o z a := by
    have axis {c} (p : ac_shift Q e o z c) : Aligned Q e c := by
      obtain ⟨_,_,_,sq,cube⟩ := p
      exact am_closed w cube (am_closed w sq (ad_axis w sq))
    refine ⟨?_,fun p => ⟨a,p,am_one_right w (axis p)⟩⟩
    rintro ⟨c,p,m⟩
    exact hs_shift_move w p am_refl (am_congr w (am_one_right w (axis p)) m am_refl am_refl)
  have read (x y z : X) := raw_pair loop run w y x z
  constructor
  · intro x y a
    apply (k x y a).trans
    exact ⟨fun ⟨z,h,p⟩ => ⟨z,(read x y z).mpr h,(unit z a).mpr p⟩,
      fun ⟨z,h,p⟩ => ⟨z,(read x y z).mp h,(unit z a).mp p⟩⟩
  intro x y b
  apply (l x y b).trans
  constructor
  · rintro ⟨z,t,c,h,neg,p,⟨co,bo⟩|m⟩
    · exact ⟨z,t,(read x y z).mpr h,neg,.inr ⟨(unit t o).mpr (hs_shift_move w p am_refl co),bo⟩⟩
    exact ⟨z,t,(read x y z).mpr h,neg,.inl ⟨c,p,m⟩⟩
  rintro ⟨z,t,h,neg,⟨c,p,m⟩|⟨p,bo⟩⟩
  · exact ⟨z,t,c,(read x y z).mp h,neg,p,.inr m⟩
  exact ⟨z,t,o,(read x y z).mp h,neg,(unit t o).mp p,.inl ⟨am_refl,bo⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSelfReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The two opposite outputs already lie on the reference direction.
    Comparison on that direction supplies a value. No coverage clause. -/
theorem self_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (equal : ∀ x y, ∃ u v, Contact.Opposite (RawRead Q e) (RawRead Q e) u v ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    WholeReading Q e := by
  have run : Contact.Reproduce Q e := by
    apply (raw_reproduce sym loop).mpr
    intro a
    refine ⟨?_,fun ⟨_,_,_,_,_,_,r⟩ => r.1⟩
    intro ea
    obtain ⟨u,v,⟨p,q,h⟩,eq⟩ := equal e a
    obtain ⟨pq,qp⟩ := Or.elim h (fun t => t) (fun t => t)
    exact ⟨p,q,u,v,pq,qp,(eq a).mp ⟨ea,raw_self⟩⟩
  intro x y
  obtain ⟨u,v,⟨p,q,h⟩,eq⟩ := equal x y
  obtain ⟨pq,qp⟩ := Or.elim h (fun t => t) (fun t => t)
  exact ⟨u,v,⟨p,q,h⟩,raw_axis_total sym loop run qp.1 pq.1,eq⟩


/-- In the returned comparison the reference answer is precisely the
    original contact in the opposite order. The identity test recovers
    symmetry and self-contact. No input supplies a separate reading. -/
theorem self_return_iff :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e := by
  constructor
  · intro back
    have unit (x y : X) : Q y x ↔ Contact.Match Q x y e e := by
      obtain ⟨_,_,_,_,_,_,same,eq⟩ := back x y
      exact same.trans ((eq e).symm.trans
        ⟨And.right,fun h => ⟨.inl (fun _ => Iff.rfl),h⟩⟩)
    have loop : Q e e := (unit e e).mpr raw_self
    have sym : ∀ x y, Q x y → Q y x := fun x y xy =>
      ((unit y x).mp xy Eq Eq (repeat_paired.mpr (sc_refl Q)) y e rfl rfl).mpr loop
    refine ⟨sym,loop,self_total sym loop ?_⟩
    intro x y
    obtain ⟨p,q,u,v,pq,qp,_,eq⟩ := back x y
    exact ⟨u,v,⟨p,q,.inl ⟨pq,qp⟩⟩,eq⟩
  rintro ⟨sym,loop,whole⟩ x y
  obtain ⟨u,v,⟨p,q,h⟩,_,eq⟩ := whole x y
  obtain ⟨pq,qp⟩ := Or.elim h (fun t => t) (fun t => t)
  refine ⟨p,q,u,v,pq,qp,?_,eq⟩
  have run := ((raw_whole sym loop).mp whole).1
  exact ((local_unit whole).mpr ⟨sym,loop⟩ y x).trans (Iff.trans
    ⟨fun r => ⟨r.1,r.2.1⟩,fun r => raw_of_match sym loop run r.1 r.2⟩ (eq e))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLocalDirections
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Equation (4) is symmetric, even when the input relation is directed. -/
theorem local_incidence (h : Contact.A Q k x) : Contact.A Q x k := by
  rcases h with row|miss
  · exact .inl (fun t => (row t).symm)
  exact .inr (fun ⟨t,xt,kt⟩ => miss ⟨t,kt,xt⟩)


/-- If reading (4) by (5) and reconstructing the directions returns
    exactly (4), the whole-row readings are precisely the universal points. -/
theorem local_full_direction
    (back : ∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) :
    CalFull (Contact.Agree Q) x ↔ ∀ k, Contact.A Q k x := by
  constructor
  · exact fun full k => (back k x).mpr (.inl full)
  intro all u v same
  exact (Contact.whole Q u v).mp (fun t => same t (local_incidence (all t)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSelfDirection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A point tested in its own direction must still be identifiable.
    With a blank present, the only obstruction is a row with contacts
    all of which disappear from its own direction. -/
theorem self_point_iff (zero : Origin Q o) :
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
    ∀ k, (∀ t, Contact.A Q k t → ¬ Q k t) → Origin Q k := by
  constructor
  · intro point k miss
    have ko : Contact.A Q k o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
    have row := (point k o).mpr ⟨ko,fun t kt =>
      ⟨fun h => (zero t h).elim,fun h => (miss t kt h).elim⟩⟩
    exact fun t kt => zero t ((row t).mpr kt)
  intro reflect k x
  refine ⟨fun r => ⟨.inl r,fun t _ => r t⟩,?_⟩
  rintro ⟨r|apart,same⟩
  · exact r
  have z := reflect k (fun t kt hit => apart ⟨t,hit,(same t kt).mpr hit⟩)
  exact fun t => same t (.inr fun ⟨u,ku,_⟩ => z u ku)


/-- On a noncollapsed table the full readings are exactly the blank rows.
    This needs no frame, transversal or shift. -/
theorem self_full (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (off : ¬ ∀ t, Contact.A Q e t)
    (back : ∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) :
    CalFull (Contact.Agree Q) x ↔ Origin Q x := by
  constructor
  · intro full
    have all := (local_full_direction back).mp full
    rcases contact_reach sym loop run (frame_direction.mp (all e)) with z|⟨_,_,p,h⟩
    · exact z
    exact (off fun k => local_incidence (frame_direction.mpr
      ((p.1.2.2 h k).mpr (frame_direction.mp (all k))))).elim
  exact fun z => (local_full_direction back).mpr
    (fun k => .inr fun ⟨t,_,xt⟩ => z t xt)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSelfCrossing
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A geometry with an actual solution answers (4) positively on
    either side. The negative branch alone would not produce a test. -/
theorem self_dichotomy (w : rw_marked Q e o f M D P) (x y : X) :
    Contact.A Q x y ∨ ∃ t, Q x t ∧ Q y t := by
  obtain ⟨k,nk,same⟩ := rsl_join w x y
  rcases rsl_test w nk x with ⟨t,kt,xt⟩|miss
  · exact .inr ⟨t,xt,(same t kt).mp xt⟩
  have other : sx_quiet Q k y := fun t kt yt => miss t kt ((same t kt).mpr yt)
  rcases ag_classify w x with z|⟨u,h⟩
  · exact .inl (.inr fun ⟨t,xt,_⟩ => z t xt)
  exact .inl (frame_direction.mpr (af_shorten w (fun b => b u h) nk miss other))


/-- Recover the direction itself and, outside it, a test demonstrating
    the failure of membership. -/
theorem self_witness (w : rw_marked Q e o f M D P) :
    (∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) := by
  exact ⟨fun _ _ => (calibration_axis w).symm,fun k x no =>
    (self_dichotomy w k x).resolve_left (fun h => no ((calibration_axis w).mpr h))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHShearProduct
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Test a reversed reading against the second leg of a motion.
    The first leg takes a contact to x precisely at the read scale. -/
theorem shear_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (read : RawRead Q e y x a) (pair : sc_pair Q H G) (ux : H u x)
    (eb : H e b) : Q u y ↔ Contact.Row Q a b := by
  obtain ⟨i,yi⟩ := pair.2.1.1 y
  obtain ⟨j,ej⟩ := pair.2.1.1 e
  have bj := (pair.2.2 eb ej).mp loop
  have test := read.2.1 _ _ (repeat_paired.mpr (sc_swap sym pair)) i j yi ej
  have ab := (pair.1.2.2 eb a).mp (total_aligned_flip (frame_direction.mp read.1))
  exact ⟨fun h => ge_touch ab (sym _ _ (test.mp (sym _ _ ((pair.2.2 ux yi).mp h)))) bj,
    fun row => (pair.2.2 ux yi).mpr (sym _ _ (test.mpr (sym _ _ ((row j).mpr bj))))⟩


/-- The product acts by the raw reading before two directions
    separate points and before constructing a marked plane. -/
theorem shear_product (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (read : RawRead Q e y x a) :
    ContactProduct Q x y p z ↔ am_mul Q e o a p z := by
  obtain ⟨v,pv⟩ := early_total sym loop run zero read.1 p
  have hit (t : X) : Q v t ↔ ∃ H G u i, Contact.Paired Q H G ∧ H u x ∧ H p i ∧ Q u y ∧ Q i t := by
    constructor
    · intro vt
      rcases (early_action sym loop run zero off).mp pv with ⟨_,zv⟩|⟨_,_,pair,ea,act⟩
      · exact (zv t vt).elim
      obtain ⟨u,ux⟩ := pair.1.2.1 x
      exact ⟨_,_,u,v,repeat_paired.mpr pair,ux,act,(shear_match sym loop read pair ux ea).mpr am_refl,vt⟩
    rintro ⟨_,_,u,i,q,ux,pi,uy,it⟩
    have pair := repeat_paired.mp q
    obtain ⟨b,eb⟩ := pair.1.1 e
    have ab := (shear_match sym loop read pair ux eb).mp uy
    have ai := early_mul_move sym loop run zero off (am_of pair eb pi) (am_rev ab) am_refl am_refl
    exact (early_single sym loop run zero off ai pv t).mp it
  exact ⟨fun h => early_mul_move sym loop run zero off pv am_refl am_refl
      (fun t => (hit t).trans (h t).symm),
    fun m t => (early_single sym loop run zero off m pv t).trans (hit t)⟩


theorem shear_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (xy : Q x y) (p : X) : ContactProduct Q x y p p :=
  (shear_product sym loop ((raw_whole sym loop).mp whole).1 zero off
    ((raw_contact sym loop whole y x).mp (sym _ _ xy))).mpr am_one_left


theorem shear_blank (zero : Origin Q o) (x y : X) : ContactProduct Q x y o o := by
  intro t
  refine ⟨fun h => (zero t h).elim,?_⟩
  rintro ⟨_,_,_,_,pair,_,ov,_,vt⟩
  exact ((sc_origin (repeat_paired.mp pair) ov).mp zero t vt).elim


theorem shear_miss (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (quiet : Same Q y x o) (p : X) :
    ContactProduct Q x y p o := by
  intro t
  refine ⟨fun h => (zero t h).elim,?_⟩
  rintro ⟨_,_,_,_,q,ux,_,uy,_⟩
  have pair := repeat_paired.mp q
  obtain ⟨i,yi⟩ := pair.2.1.1 y
  have xi := (pair.2.2 ux yi).mp uy
  exact (zero i (((frame_directional sym).mpr quiet i (frame_direction.mpr
    ((pair.2.1.2.2 yi y).mp am_unit))).mp xi)).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHShearTest
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

theorem shear_embed (probe : ProbeSum Q U) (sum : U x y z) : IntrinsicSum Q x y z :=
  ⟨U,probe,sum⟩


theorem shear_still (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ef : Same Q f e o) (probe : ProbeSum Q U) (xf : Same Q f x o) :
    ContactColumn Q e f x x :=
  ⟨o,x,o,shear_miss sym zero xf _,shear_embed probe (probe.zero zero x).2,
    shear_miss sym zero ef _,shear_embed probe (probe.zero zero x).2⟩


theorem shear_off (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (fo : Same Q e f o) (ff : Q f f) : ¬ ∀ t, Contact.A Q e t := by
  intro all
  exact zero f (((frame_directional sym).mpr fo f (all f)).mp ff)


theorem shear_column (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (probe : ProbeSum Q U) (fr : U f e r) :
    ContactColumn Q e f f r ∧ Q r e ∧ Q r f := by
  have ne : ¬ Origin Q e := fun h => h e loop
  have nf : ¬ Origin Q f := fun h => h f ff
  have re := probe.compatible ne fo (fun _ _ => Iff.rfl) fr (probe.zero zero e).1
  have rf := probe.compatible nf (fun _ _ => Iff.rfl) ef fr (probe.zero zero f).2
  have off := shear_off sym zero fo ff
  exact ⟨⟨e,r,o,shear_hit sym loop whole zero off ff e,shear_embed probe fr,
    shear_miss sym zero ef r,shear_embed probe (probe.zero zero r).2⟩,
    (re e (.inl rfl)).mpr loop,(rf f (.inl rfl)).mpr ff⟩


theorem shear_same (a : ContactProduct Q x y p z) (b : ContactProduct Q x y p t) :
    Contact.Row Q z t := fun k => (a k).trans (b k).symm


theorem shear_unit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (xy : Q x y) (a : ContactProduct Q x y p z) : Contact.Row Q z p :=
  shear_same a (shear_hit sym loop whole zero off xy _)


theorem shear_zero (sym : ∀ x y, Q x y → Q y x)
    (neutral : Origin Q a) (s : IntrinsicSum Q a z b) : Contact.Row Q z b := by
  obtain ⟨_,probe,h⟩ := s
  have read (k : X) (nk : ¬ Origin Q k) : Q z k ↔ Q b k :=
    probe.compatible nk (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (probe.zero neutral z).1 h k (.inl rfl)
  exact fun k => ⟨fun p => (read k (fun q => q z (sym _ _ p))).mp p,
    fun p => (read k (fun q => q b (sym _ _ p))).mpr p⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHShearIdentity
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Read a minor having two contact entries and one missed entry.
    The fourth entry can be arbitrary. -/
theorem shear_positive (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (uk : Q u k) (vl : Q v l) (ul : Same Q l u o)
    (h : ContactMinor Q u v k l p z) : Contact.Row Q z p := by
  obtain ⟨r,s,t,b,pr,rs,_,tb,sum⟩ := h
  have bo := shear_same tb (shear_miss sym zero ul _)
  exact am_trans (shear_zero sym (fun i bi => zero i ((bo i).mp bi)) sum)
    (am_trans (shear_unit sym loop whole zero off uk rs) (shear_unit sym loop whole zero off vl pr))


theorem shear_identity (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (probe : ProbeSum Q U) (fr : U f e r) (p : X) : ContactArea Q e f p p := by
  have off := shear_off sym zero fo ff
  obtain ⟨col,re,rf⟩ := shear_column sym loop whole zero ef fo ff probe fr
  have start (a : X) : ContactMinor Q e f e f a a :=
    ⟨a,a,o,o,shear_hit sym loop whole zero off ff a,shear_hit sym loop whole zero off loop a,
      shear_miss sym zero fo a,shear_blank zero e f,shear_embed probe (probe.zero zero a).1⟩
  have stop : ContactMinor Q e r e f p p :=
    ⟨p,p,p,o,shear_hit sym loop whole zero off rf p,shear_hit sym loop whole zero off loop p,
      shear_hit sym loop whole zero off re p,shear_miss sym zero ef p,
      shear_embed probe (probe.zero zero p).1⟩
  exact ⟨e,f,e,f,e,r,e,e,shear_still sym zero ef probe ef,col,start e,⟨e,loop⟩,p,start p,stop⟩


/-- The universal implication can use the probe in its own
    arbitrary column. The reverse implication then gives a witnessed
    comparison, including an actual probe even without an initial sum. -/
theorem shear_available (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) :
    ContactArea Q e f e e ∧ ∃ U, ProbeSum Q U := by
  have id : ContactArea Q e f e e := by
    apply (law e).mpr
    intro u v k l i j ui vj
    have src := ui
    obtain ⟨_,_,_,_,⟨U,probe,_⟩,_⟩ := src
    obtain ⟨r,fr⟩ := probe.total f e
    exact (law e).mp (shear_identity sym loop whole zero ef fo ff probe fr e)
      u v k l i j ui vj
  refine ⟨id,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,⟨U,probe,_⟩,_⟩,_⟩ := id
  exact ⟨U,probe⟩


theorem shear_only (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t)
    (hit : ContactArea Q e f e z) : Contact.Row Q z e := by
  obtain ⟨_,U,probe⟩ := shear_available sym loop whole zero ef fo ff law
  obtain ⟨r,fr⟩ := probe.total f e
  obtain ⟨col,_,rf⟩ := shear_column sym loop whole zero ef fo ff probe fr
  obtain ⟨_,zt,et⟩ := (law z).mp hit e f e f e r (shear_still sym zero ef probe ef) col
  have off := shear_off sym zero fo ff
  exact am_trans (am_rev (shear_positive sym loop whole zero off loop ff ef zt))
    (shear_positive sym loop whole zero off loop rf ef et)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHShearOpposite
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Interchanging the two probes in the same comparison gives
    the opposite of e. The initial minor alone yields the sum. -/
theorem shear_opposite (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) :
    ∃ n, IntrinsicSum Q e n o ∧ ∃ k, Q n k := by
  obtain ⟨hit,U,probe⟩ := shear_available sym loop whole zero ef fo ff law
  obtain ⟨r,fr⟩ := probe.total f e
  obtain ⟨col,_,_⟩ := shear_column sym loop whole zero ef fo ff probe fr
  obtain ⟨n,⟨a,b,c,d,_,ab,ec,cd,sum⟩,_⟩ := (law e).mp hit e f f e e r
    (shear_still sym zero ef probe ef) col
  have off := shear_off sym zero fo ff
  have de := am_trans (shear_unit sym loop whole zero off loop cd)
    (shear_unit sym loop whole zero off ff ec)
  have bo := shear_same ab (shear_miss sym zero ef a)
  have en := (ir_carry_sum (dc_rows sym) de am_refl bo).mp sum
  refine ⟨n,en,?_⟩
  rcases reading_available sym loop ((raw_whole sym loop).mp whole).1
    (raw_projection sym loop whole n) with ⟨t,_,nt⟩|miss
  · exact ⟨t,nt⟩
  have no : Same Q e n o := fun t et =>
    ⟨fun nt => (miss ⟨t,frame_direction.mpr (rw_align et),nt⟩).elim,fun ot => (zero t ot).elim⟩
  obtain ⟨_,g,h⟩ := en
  have oe := g.compatible (fun z => z e loop) (fun _ _ => Iff.rfl) no h (g.zero zero e).2
  exact (zero e ((oe e (.inl rfl)).mpr loop)).elim


/-- A silent row with a contact would give a zero initial minor
    and an identity final minor at the same input e. -/
theorem shear_kernel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t)
    (ue : Same Q e u o) (uf : Same Q f u o) : Origin Q u := by
  intro k uk
  obtain ⟨hit,U,probe⟩ := shear_available sym loop whole zero ef fo ff law
  obtain ⟨r,fr⟩ := probe.total f e
  obtain ⟨col,re,_⟩ := shear_column sym loop whole zero ef fo ff probe fr
  obtain ⟨t,start,stop⟩ := (law e).mp hit f u e k r u col (shear_still sym zero ef probe uf)
  have off := shear_off sym zero fo ff
  have read {x : X} (h : ContactMinor Q x u e k e t) :
      ∃ a b, ContactProduct Q x e a b ∧ Contact.Row Q a e ∧ Contact.Row Q t b := by
    obtain ⟨a,b,c,d,ea,ab,ec,cd,sum⟩ := h
    have co := shear_same ec (shear_miss sym zero ue e)
    have blank : Origin Q c := fun i ci => zero i ((co i).mp ci)
    have dc := shear_same cd (shear_blank blank x k)
    exact ⟨a,b,ab,shear_unit sym loop whole zero off uk ea,
      shear_zero sym (fun i di => blank i ((dc i).mp di)) sum⟩
  obtain ⟨a,b,ab,_,tb⟩ := read start
  obtain ⟨_,_,ij,ie,tj⟩ := read stop
  have toBlank := am_trans tb (shear_same ab (shear_miss sym zero fo a))
  have toUnit := am_trans tj (am_trans (shear_unit sym loop whole zero off re ij) ie)
  exact zero e ((toBlank e).mp ((toUnit e).mpr loop))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHShearRank
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- At the transverse blank, a contact with e already determines
    the whole row. The test with interchanged probes is live because
    its value at e is the opposite just obtained. -/
theorem shear_pin (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) (xe : Q x e) (fx : Same Q f x o) :
    Contact.Row Q x e := by
  obtain ⟨n,⟨U,g,en⟩,k,nk⟩ := shear_opposite sym loop whole zero ef fo ff law
  obtain ⟨b,xn⟩ := g.total x n
  have be := g.compatible (fun h => h e loop) (rb_shift_meet sym xe loop)
    (fun _ _ => Iff.rfl) xn en
  have bf := g.compatible (fun h => h f ff)
    (fun t ft => (fx t ft).trans (ef t ft).symm) (fun _ _ => Iff.rfl) xn en
  have blank := shear_kernel sym loop whole zero ef fo ff law be bf
  have bo : Contact.Row Q b o := fun t =>
    ⟨fun a => (blank t a).elim,fun a => (zero t a).elim⟩
  have neg := (ir_carry_sum (dc_rows sym) am_refl am_refl bo).mp (shear_embed g xn)
  have off := shear_off sym zero fo ff
  obtain ⟨r,fr⟩ := g.total f e
  obtain ⟨col,re,rf⟩ := shear_column sym loop whole zero ef fo ff g fr
  have left {p : X} (s : IntrinsicSum Q p n o) : ContactMinor Q e f f e p n :=
    ⟨o,o,p,p,shear_miss sym zero fo p,shear_blank zero e f,
      shear_hit sym loop whole zero off ff p,shear_hit sym loop whole zero off loop p,s⟩
  have right : ContactMinor Q e r f e e n :=
    ⟨e,o,e,e,shear_hit sym loop whole zero off re e,shear_miss sym zero ef e,
      shear_hit sym loop whole zero off rf e,shear_hit sym loop whole zero off loop e,
      shear_embed g en⟩
  exact shear_only sym loop whole zero ef fo ff law
    ⟨e,f,f,e,e,r,e,n,shear_still sym zero ef g ef,col,left (shear_embed g en),
      ⟨k,nk⟩,n,left neg,right⟩


theorem shear_fibre (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) (x : X) (fx : Contact.Agree Q f x e) :
    Contact.A Q e x := by
  have quiet {k a : X} (h : sx_quiet Q k a) : Same Q k a o :=
    fun t kt => ⟨fun p => (h t kt p).elim,fun p => (zero t p).elim⟩
  have miss : Same Q f x o :=
    fun t ft => ((frame_directional sym).mp fx t ft).trans (ef t ft)
  rcases pin_split sym loop whole
    (fun _ p s => shear_pin sym loop whole zero ef fo ff law p (quiet s))
    (fun t ft h => zero t ((miss t ft).mp h)) with along|ex
  · exact frame_direction.mpr along
  have blank := shear_kernel sym loop whole zero ef fo ff law (quiet ex) miss
  exact .inr (fun ⟨t,_,xt⟩ => blank t xt)


/-- A translation and two-direction separation follow together.
    No field, reversible probe, four-cycle or frame is supplied. -/
theorem shear_rank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) :
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
    ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  have ff := (rot.1.edge fe fe).mpr loop
  have nf : ¬ Origin Q f := fun h => h f ff
  have fo : Same Q e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have ef : Same Q f e o := fun t ft =>
    ⟨fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim,
     fun h => (zero t h).elim⟩
  obtain ⟨_,U,probe⟩ := shear_available sym loop whole zero ef fo ff law
  have step : ContactForward Q f (U e) :=
    ⟨probe.total e,fun nk h g sm => probe.compatible nk (fun _ _ => Iff.rfl) sm h g,
      fun {_ _} h => probe.compatible nf (fun t ft => (ef t ft).symm)
        (fun _ _ => Iff.rfl) (probe.zero zero _).1 h⟩
  have fibre := shear_fibre sym loop whole zero ef fo ff law
  obtain ⟨y,fy⟩ := probe.total e f
  exact ⟨local_separate sym loop whole rot fe fibre zero step (probe.zero zero e).2,
    U e,y,step,fy,((contact_corner sym loop zero rot fe probe fy).1 e (.inl rfl)).mpr loop⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHShearDiagonal
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Move the direction of a transverse live point back to
    the unit. Silence there can be read in either order. -/
theorem shear_transverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (live : ¬ Origin Q n) (silent : Same Q e n o) : Same Q n e o := by
  obtain ⟨u,un⟩ := rot.1.right n
  have fu := rr_quiet rot.1.flip fe un (fun t et nt => zero t ((silent t et).mp nt))
  have eu := (cover u).resolve_left (fun ⟨t,ft,ut⟩ => fu t ft ut)
  obtain ⟨H,_,p,h⟩ := (contact_reach sym loop run eu).resolve_left
    (fun z => live ((rot.1.origin un).mp z))
  obtain ⟨d,ed⟩ := rot.1.left e
  have dn : ir_push R H d n := ⟨e,u,ed,un,h⟩
  intro t nt
  have dt := total_aligned_flip
    (((ir_pair rot.1 p).1.2.2 dn t).mpr (total_aligned_flip (rw_align nt)))
  exact ⟨fun et => (hs_perp_line rot ed dt et).elim,fun ot => (zero t ot).elim⟩


/-- If a contact x has a blank diagonal reading, solve x+n=e
    and n+u=o. The reading of n at x equals the reading of e.
    Then n contacts its own opposite u. -/
theorem shear_isotropic (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (rev : Seed.Reversible Q (IntrinsicSum Q))
    (xe : Q x e) (read : RawRead Q e x x o) :
    ∃ n u, IntrinsicSum Q n u o ∧ Q n u := by
  have nx : ¬ Origin Q x := fun z => z e xe
  have ne : ¬ Origin Q e := fun z => z e loop
  have xx := early_diag_silent sym loop zero rot fe run cover xe read
  obtain ⟨n,xn⟩ := rev.onto x e
  have en := rev.toProbeSum.compatible nx xx (fun _ _ => Iff.rfl) xn
    (rev.toProbeSum.zero zero n).1
  have xn' : Q n x := (en x (.inl rfl)).mp (sym x e xe)
  have nn : ¬ Origin Q n := fun z => z x xn'
  have no := rev.back ne xn (rev.toProbeSum.zero zero x).2 (rb_shift_meet sym loop xe)
  have eo := shear_transverse sym loop zero rot fe run cover nn no
  obtain ⟨u,nu⟩ := rev.onto n o
  have xu := rev.back nn (frame_swap xn) nu eo
  exact ⟨n,u,nu,sym u n ((xu n (.inl rfl)).mp (sym n x xn'))⟩


/-- Absence of a diagonal contact in the opposite reading
    forces the same four-cycle as point recognition. -/
theorem shear_cycle (common : (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e)
    (off : ∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u) :
    ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n := by
  obtain ⟨sym,loop,whole,_,_,_,_,tr,fe,ej,jj,quiet,both,_,_,m,fy,ye⟩ := common
  obtain ⟨rot,o,_,zero,slide,oe,cover⟩ := early_prepare sym loop whole tr fe ej jj quiet both m fy ye
  apply (early_cycle sym loop zero rot fe whole cover both slide oe).mp
  have run := ((raw_whole sym loop).mp whole).1
  have rev := early_intrinsic_reversible sym loop zero rot fe run cover both slide oe
  intro x a xe read blank
  have ao : SameRow Q a o := fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩
  have value : RawRead Q e x x o := by
    apply raw_of_match sym loop run (.inr (fun ⟨i,_,oi⟩ => zero i oi))
    exact fun _ _ p _ j h g => (read.2.1 _ _ p _ j h g).trans (rw_column sym ao)
  obtain ⟨n,u,nu,hit⟩ := shear_isotropic sym loop zero rot fe run cover rev xe value
  exact off _ n u zero nu hit

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHShearCycle
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Entrywise return supplies symmetry and the unit. The shear
    comparison supplies the motion and the two readings together. -/
theorem shear_common (joint : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e := by
  obtain ⟨equal,R,f,rot,fe,law⟩ := joint
  obtain ⟨sym,loop,whole⟩ := self_return_iff.mp equal
  obtain ⟨both,move⟩ := shear_rank sym loop whole rot fe law
  obtain ⟨j,ej⟩ := rot.1.left e
  exact ⟨sym,loop,whole,R,R,f,j,contact_transport rot.1,fe,ej,(rot.1.edge ej ej).mp loop,
    fun x u xu y yx => rot.2 x u xu y (frame_direction.mp yx),both,move⟩


theorem shear_point_cycle (common : (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :
    ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n := by
  obtain ⟨sym,loop,whole,_,_,_,_,tr,fe,ej,jj,quiet,both,_,_,m,fy,ye⟩ := common
  obtain ⟨rot,_,_,zero,slide,oe,cover⟩ := early_prepare sym loop whole tr fe ej jj quiet both m fy ye
  apply (early_cycle sym loop zero rot fe whole cover both slide oe).mp
  have run := ((raw_whole sym loop).mp whole).1
  intro x a xe read blank
  have same := (frame_directional sym).mpr (early_diag_silent sym loop blank rot fe run cover xe read)
  have row := (point x a).mpr ⟨.inr (fun ⟨t,_,at'⟩ => blank t at'),fun t xt => (same t xt).symm⟩
  exact blank e ((row e).mpr xe)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBareProduct
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- When the contact level is the unit, the first comparison
    fixes the scale of the second. -/
theorem bare_factor (w : rw_marked Q e o f M D P) (loop : Q e e)
    (xy : ap_value Q e o x y r) (pair : Contact.Paired Q H G)
    (ux : H u x) (pv : H p v) (uy : Q u y) :
    am_mul Q e o r p v := by
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨c,uc,_⟩ := ap_total w u y
  have ec := ge_touch uc.1 loop ((ap_contact uc).mp uy)
  have h := repeat_paired.mp pair
  have ax := am_of (o:=o) h ea ux
  have ac := am_move w (am_one_right w (ad_axis w ax)) am_refl ec am_refl
  have ar := ap_unique w (ap_linear w uc ax ac) xy
  exact am_move w (am_of h ea pv) ar am_refl am_refl


/-- A contact of the output gives a nonzero multiplier and hence
    a predecessor of x under that very same motion. -/
theorem bare_witness (w : rw_marked Q e o f M D P) (loop : Q e e)
    (xy : ap_value Q e o x y r) (pz : am_mul Q e o r p z) (zt : Q z t) :
    ∃ H G u v, Contact.Paired Q H G ∧ H u x ∧ H p v ∧ Q u y ∧ Q v t := by
  have nr : ¬ SameRow Q r o :=
    fun h => (am_is_zero w).mpr ((am_zero w pz).mpr (.inl h)) t zt
  rcases pz with ⟨ro,_⟩|⟨H,G,h,er,pz⟩
  · exact (nr ro).elim
  have pair := am_exact w h
  obtain ⟨u,ux⟩ := pair.1.2.1 x
  obtain ⟨a,ua,_⟩ := ap_total w u y
  obtain ⟨b,rb,_⟩ := am_total w xy.1 a
  have br := ap_unique w (ap_linear w ua (am_of pair er ux) rb) xy
  have ae := (am_cancel w nr rb (am_one_right w xy.1)).mpr br
  exact ⟨H,G,u,z,repeat_paired.mpr pair,ux,pz,(ap_contact ua).mpr ((ae e).mpr loop),zt⟩


/-- Reading the whole response needs no chosen scalar label. -/
theorem bare_product (w : rw_marked Q e o f M D P) (loop : Q e e)
    (xy : ap_value Q e o x y r) :
    ContactProduct Q x y p z ↔ am_mul Q e o r p z := by
  constructor
  · intro all
    obtain ⟨a,pa,_⟩ := am_total w xy.1 p
    have za : SameRow Q z a := by
      intro t
      apply (all t).trans
      refine ⟨?_,bare_witness w loop xy pa⟩
      rintro ⟨_,_,_,_,pair,ux,pv,uy,vt⟩
      have va := am_congr w (bare_factor w loop xy pair ux pv uy) pa am_refl am_refl
      exact (va t).mp vt
    exact am_move w pa am_refl am_refl (am_rev za)
  intro pz t
  refine ⟨bare_witness w loop xy pz,?_⟩
  rintro ⟨_,_,_,_,pair,ux,pv,uy,vt⟩
  have vz := am_congr w (bare_factor w loop xy pair ux pv uy) pz am_refl am_refl
  exact (vz t).mp vt

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBareColumn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

theorem bare_tilt (w : rw_marked Q e o f M D P) (loop : Q e e) :
    (∃ a, ContactProduct Q u y x a ∧ IntrinsicSum Q u a b) ↔
      Tilt Q e o true x y u b := by
  constructor
  · rintro ⟨a,h,sum⟩
    obtain ⟨r,ur,_⟩ := ap_total w u y
    exact ⟨r,a,⟨r,ur,am_refl⟩,(bare_product w loop ur).mp h,sum⟩
  rintro ⟨r,a,⟨i,ui,ir⟩,rx,sum⟩
  exact ⟨a,(bare_product w loop ui).mpr (am_move w rx (am_rev ir) am_refl am_refl),sum⟩


theorem bare_shift (w : rw_marked Q e o f M D P) (loop : Q e e)
    (base : hs_pair Q e o true e x e y d) :
    (∃ c, ContactProduct Q x y b c ∧ IntrinsicSum Q b c v) ↔
      am_mul Q e o d b v := by
  obtain ⟨r,a,xr,ra,ea⟩ := (hs_affine w).mp base
  have xa := ap_compat w xr am_refl am_refl ra
  constructor
  · rintro ⟨c,h,sum⟩
    obtain ⟨t,dt,_⟩ := am_total w (hs_axis w base) b
    have bt := ad_right w (an_group w) ea am_one_left ((bare_product w loop xa).mp h) dt
    exact am_move w dt am_refl am_refl ((an_group w).single bt sum)
  intro dv
  obtain ⟨c,ac,_⟩ := am_total w xa.1 b
  exact ⟨c,(bare_product w loop xa).mpr ac,ad_right w (an_group w) ea am_one_left ac dv⟩


/-- The contact operation gives the entire backward chart,
    including every name of the answer at a singular cell. -/
theorem bare_column (w : rw_marked Q e o f M D P) (loop : Q e e) :
    ContactColumn Q x y u v ↔ ChartBack Q e o true x y u v := by
  constructor
  · rintro ⟨a,b,c,ua,sum,bc,out⟩
    obtain ⟨d,base⟩ := hs_total w true am_unit am_unit x y
    exact ⟨d,b,base,(bare_tilt w loop).mp ⟨a,ua,sum⟩,(bare_shift w loop base).mp ⟨c,bc,out⟩⟩
  rintro ⟨d,b,base,tilt,dv⟩
  obtain ⟨a,ua,sum⟩ := (bare_tilt w loop).mpr tilt
  obtain ⟨c,bc,out⟩ := (bare_shift w loop base).mpr dv
  exact ⟨a,b,c,ua,sum,bc,out⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBareMinor
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- The difference of two composite actions is the action of the
    difference. There is no invertibility hypothesis on either. -/
theorem bare_minor (w : rw_marked Q e o f M D P) (loop : Q e e)
    (uk : ap_value Q e o u k a) (ul : ap_value Q e o u l b)
    (vk : ap_value Q e o v k c) (vl : ap_value Q e o v l d) (minor : hp_minor Q e o a b c d n) :
    ContactMinor Q u v k l p z ↔ am_mul Q e o n p z := by
  have rn := hp_minor_axis w vk.1 vl.1 minor
  obtain ⟨i,j,ad,bc,sum⟩ := minor
  constructor
  · rintro ⟨r,s,t,h,pr,rs,pt,th,add⟩
    have h₁ := am_compose w ad ((bare_product w loop vl).mp pr) ((bare_product w loop uk).mp rs)
    have h₂ := am_compose w bc ((bare_product w loop vk).mp pt) ((bare_product w loop ul).mp th)
    obtain ⟨m,nm,_⟩ := am_total w rn p
    have mz := (an_group w).cancel (ad_right w (an_group w) sum h₂ nm h₁) add am_refl
    exact am_move w nm am_refl am_refl mz
  intro nz
  obtain ⟨r,dr,_⟩ := am_total w vl.1 p
  obtain ⟨t,ct,_⟩ := am_total w vk.1 p
  obtain ⟨s,as',_⟩ := am_total w uk.1 r
  obtain ⟨h,bh,_⟩ := am_total w ul.1 t
  exact ⟨r,s,t,h,(bare_product w loop vl).mpr dr,(bare_product w loop uk).mpr as',
    (bare_product w loop vk).mpr ct,(bare_product w loop ul).mpr bh,
    ad_right w (an_group w) sum (am_compose w bc ct bh) nz (am_compose w ad dr as')⟩


/-- Pairing with an arbitrary point is a linear combination of
    the two coordinate readings. -/
theorem bare_combine (w : rw_marked Q e o f M D P)
    (ek : ap_value Q e o e k s) (fk : ap_value Q e o f k t)
    (xe : ap_value Q e o x e a) (xf : ap_value Q e o x f b)
    (xk : ap_value Q e o x k i) : hp_combine Q e o a b s t i := by
  obtain ⟨l,m,u,rl,_,mf,lu⟩ := av_coordinates w x
  obtain ⟨xl,xm⟩ := ap_coordinates w lu mf rl
  obtain ⟨p,ls,_⟩ := am_total w rl s
  obtain ⟨q,mt,_⟩ := am_total w (ad_axis w mf) t
  obtain ⟨r,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  have xr := ap_add w (ap_linear w ek (am_one_right w rl) ls) (ap_linear w fk mf mt) lu pq
  exact ⟨p,q,am_move w ls (ap_unique w xl xe) am_refl am_refl,
    am_move w mt (ap_unique w xm xf) am_refl am_refl,
    (ag_rows w am_refl am_refl (ap_unique w xr xk)).mp pq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBareProbes
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- The recovered coordinate area is one instance of the contact
    comparison. This also supplies a pair with nonzero response. -/
theorem bare_basic (w : rw_marked Q e o f M D P) (loop : Q e e)
    (uv : wa Q e f o u v a) :
    ContactMinor Q u v e f p z ↔ am_mul Q e o a p z := by
  obtain ⟨_,_,_,_,m,n,ue,uf,ve,vf,ad,bc,sum⟩ := uv
  exact bare_minor w loop ue uf ve vf ⟨m,n,ad,bc,an_swap w sum⟩


/-- The same multiplier n is used before and after every operation
    for the fixed probes k,l. This includes dependent probes. -/
theorem bare_probes (w : rw_marked Q e o f M D P) (loop : Q e e) (k l : X) :
    ∃ n, Aligned Q e n ∧ ∀ u v a r, wa Q e f o u v a → am_mul Q e o a n r →
      ∀ p z, ContactMinor Q u v k l p z ↔ am_mul Q e o r p z := by
  obtain ⟨g,ek,_⟩ := ap_total w e k
  obtain ⟨h,el,_⟩ := ap_total w e l
  obtain ⟨i,fk,_⟩ := ap_total w f k
  obtain ⟨j,fl,_⟩ := ap_total w f l
  obtain ⟨n,minor⟩ := hp_minor_total w ek.1 el.1 i j
  refine ⟨n,hp_minor_axis w fk.1 fl.1 minor,?_⟩
  intro u v a r uv an p z
  obtain ⟨b,c,d,t,m,q,ue,uf,ve,vf,bt,cd,sum⟩ := uv
  have det : hp_minor Q e o b c d t a := ⟨m,q,bt,cd,an_swap w sum⟩
  obtain ⟨_,uk,_⟩ := ap_total w u k
  obtain ⟨_,ul,_⟩ := ap_total w u l
  obtain ⟨_,vk,_⟩ := ap_total w v k
  obtain ⟨_,vl,_⟩ := ap_total w v l
  exact bare_minor w loop uk ul vk vl
    (hp_two w ek.1 el.1 fk.1 fl.1 (hp_transpose w ve.1 det) minor
      (bare_combine w ek fk ue uf uk) (bare_combine w el fl ue uf ul)
      (bare_combine w ek fk ve vf vk) (bare_combine w el fl ve vf vl) an)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBareBalance
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- The two minors have a common probe factor. Consequently
    the change of area is independent of all four arguments.
    The statement remains true when both minors vanish. -/
theorem bare_scale (w : rw_marked Q e o f M D P) (loop : Q e e)
    (base : hs_pair Q e o true e x e y d) (cube : hs_cube Q e o d c)
    (ui : ContactColumn Q x y u i) (vj : ContactColumn Q x y v j) (k l : X) :
    ∃ a b, Aligned Q e a ∧ am_mul Q e o c a b ∧
      (∀ p z, ContactMinor Q u v k l p z ↔ am_mul Q e o a p z) ∧
      (∀ p z, ContactMinor Q i j k l p z ↔ am_mul Q e o b p z) := by
  obtain ⟨n,rn,test⟩ := bare_probes w loop k l
  obtain ⟨m,uv⟩ := wa_total w u v
  have axis := (cube_input w cube).2
  obtain ⟨t,ct,_⟩ := am_total w axis m
  have ij := back_area w base uv ((bare_column w loop).mp ui) ((bare_column w loop).mp vj) cube ct
  obtain ⟨a,ma,_⟩ := am_total w (wa_aligned w uv) n
  obtain ⟨b,tb,_⟩ := am_total w (wa_aligned w ij) n
  obtain ⟨q,cq,_⟩ := am_total w axis a
  have bq := am_assoc w ct ma tb cq
  exact ⟨a,b,am_closed w ma rn,am_move w cq am_refl am_refl (am_rev bq),
    test u v m a uv ma,test i j t b ij tb⟩


/-- Any one successful comparison forces the same answer. -/
theorem bare_cancel (w : rw_marked Q e o f M D P) (loop : Q e e)
    (base : hs_pair Q e o true e x e y d) (cube : hs_cube Q e o d c) (hit : ContactArea Q x y p z) :
    am_mul Q e o c p z := by
  obtain ⟨u,v,k,l,i,j,r,s,ui,vj,rs,⟨a,sa⟩,t,zt,pt⟩ := hit
  obtain ⟨a,b,ra,ca,left,right⟩ := bare_scale w loop base cube ui vj k l
  have na : ¬ SameRow Q a o :=
    fun h => (am_is_zero w).mpr ((am_zero w ((left r s).mp rs)).mpr (.inl h)) _ sa
  obtain ⟨q,cq,_⟩ := am_total w (ad_axis w ca) p
  obtain ⟨h,ah,_⟩ := am_total w ra q
  have th := am_assoc w (aq_comm w ca ra) cq ((right p t).mp pt) ah
  have zq := (am_cancel w na ((left z t).mp zt) ah).mpr th
  exact am_move w cq am_refl am_refl (am_rev zq)


/-- The answer also passes every comparison, including tests
    with repeated or dependent columns and silent probes. -/
theorem bare_all (w : rw_marked Q e o f M D P) (loop : Q e e)
    (base : hs_pair Q e o true e x e y d) (cube : hs_cube Q e o d c) (cp : am_mul Q e o c p z) :
    ∀ u v k l i j, ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t := by
  intro u v k l i j ui vj
  obtain ⟨a,b,ra,ca,left,right⟩ := bare_scale w loop base cube ui vj k l
  obtain ⟨t,az,_⟩ := am_total w ra z
  have bp := am_compose w (aq_comm w ca ra) cp az
  exact ⟨t,(left z t).mpr az,(right p t).mpr bp⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBarePower
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- The universal balance needs no nondegeneracy test. The
    recovered columns e,f already witness a nonblank starting area. -/
theorem bare_sample (w : rw_marked Q e o f M D P) (loop : Q e e)
    (all : ∀ u v k l i j, ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t) :
    ContactArea Q x y p z := by
  obtain ⟨i,ei⟩ := back_total w true x y e
  obtain ⟨j,fj⟩ := back_total w true x y f
  have ui := (bare_column w loop).mpr ei
  have vj := (bare_column w loop).mpr fj
  exact ⟨e,f,e,f,i,j,e,e,ui,vj,(bare_basic w loop (wa_unit w)).mpr am_one_left,
    ⟨e,loop⟩,all e f e f i j ui vj⟩


/-- The two quantifier orders coincide, and the scalar formula
    is a consequence of the comparison calculation. -/
theorem bare_power (w : rw_marked Q e o f M D P) (loop : Q e e)
    (base : hs_pair Q e o true e x e y d) (cube : hs_cube Q e o d c) :
    (ContactArea Q x y p z ↔ am_mul Q e o c p z) ∧
    (ContactArea Q x y p z ↔ ∀ u v k l i j, ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t) := by
  have forward : ContactArea Q x y p z → am_mul Q e o c p z := bare_cancel w loop base cube
  have all : am_mul Q e o c p z → ∀ u v k l i j, ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t := bare_all w loop base cube
  exact ⟨⟨forward,fun m => bare_sample w loop (all m)⟩,
    ⟨fun hit => all (forward hit),bare_sample w loop⟩⟩


/-- The shifted cubic at every pair, with all readings and
    powers constructed on this frame. -/
theorem bare_cubic (w : rw_marked Q e o f M D P) (loop : Q e e) (x y : X) :
    (∃ r c, ap_value Q e o x y r ∧ ac_shift Q e o r c) ∧
    ∀ r c, ap_value Q e o x y r → ac_shift Q e o r c →
      ∀ p z, ContactArea Q x y p z ↔ am_mul Q e o c p z := by
  constructor
  · obtain ⟨a,xa,_⟩ := ap_total w x y
    obtain ⟨b,ab,_⟩ := ac_shift_total w xa.1
    exact ⟨a,b,xa,ab⟩
  rintro r c xr ⟨d,t,er,dd,dt⟩ p z
  have base : hs_pair Q e o true e x e y d := (hs_affine w).mpr ⟨r,r,xr,am_refl,er⟩
  exact (bare_power w loop base ⟨t,dd,dt⟩).1

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHShearInvariance
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- The perpendicular column change has unit scale. Compute it
    directly from silence, before any determinant or power law. -/
theorem shear_factor (w : rw_marked Q e o a M D P) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (base : hs_pair Q e o true e e e f d) : Contact.Row Q d e := by
  have zero := ra_origin w
  have ef : Same Q f e o := fun t ft =>
    ⟨fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (w.1 _ _ h)).elim,
      fun h => (zero t h).elim⟩
  have move : am_mul Q e o d e e := (bare_shift w loop base).mp
    ⟨o,shear_miss w.1 zero ef e,((an_group w).reversible.toProbeSum.zero zero e).2⟩
  exact am_congr w (am_one_right w (hs_axis w base)) move am_refl am_refl


/-- Under this change every oriented area stays fixed. This uses
    only the linear tilt and multiplication by the identity. -/
theorem shear_invariant (w : rw_marked Q e o a M D P) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (ui : ContactColumn Q e f u i) (vj : ContactColumn Q e f v j) (k l : X) :
    ∃ r, Aligned Q e r ∧
      (∀ p z, ContactMinor Q u v k l p z ↔ am_mul Q e o r p z) ∧
      (∀ p z, ContactMinor Q i j k l p z ↔ am_mul Q e o r p z) := by
  obtain ⟨d,g,base,ug,gi⟩ := (bare_column w loop).mp ui
  obtain ⟨c,h,other,vh,hj⟩ := (bare_column w loop).mp vj
  have de := shear_factor w loop rot fe base
  have ce := shear_factor w loop rot fe other
  obtain ⟨m,uv⟩ := wa_total w u v
  have fixed : am_mul Q e o d m m := am_move w am_one_left (am_rev de) am_refl am_refl
  have gh := tilt_area w base uv ug vh fixed
  have ih := wa_scale w gh gi fixed
  have ij := area_scale_right w ih hj (am_move w am_one_left (am_rev ce) am_refl am_refl)
  obtain ⟨n,rn,test⟩ := bare_probes w loop k l
  obtain ⟨r,mn,_⟩ := am_total w (wa_aligned w uv) n
  exact ⟨r,am_closed w mn rn,test u v m r uv mn,test i j m r ij mn⟩


/-- One nonzero test gives equality of the two inputs. Equality
    then passes all tests, including those with vanishing minors. -/
theorem shear_comparison (w : rw_marked Q e o a M D P) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) :
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t := by
  intro z
  refine ⟨?_,bare_sample w loop⟩
  rintro ⟨u,v,k,l,i,j,r,s,ui,vj,rs,⟨b,sb⟩,t,zt,et⟩
  obtain ⟨c,_,left,right⟩ := shear_invariant w loop rot fe ui vj k l
  have nc : ¬ SameRow Q c o :=
    fun co => (am_is_zero w).mpr ((am_zero w ((left r s).mp rs)).mpr (.inl co)) b sb
  have ze := (am_cancel w nc ((left z t).mp zt) ((right e t).mp et)).mpr am_refl
  intro x y p q g h xg yh
  obtain ⟨d,rd,before,after⟩ := shear_invariant w loop rot fe xg yh p q
  obtain ⟨a,da,_⟩ := am_total w rd z
  exact ⟨a,(before z a).mpr da,(after e a).mpr (am_move w da am_refl ze am_refl)⟩


/-- This direction bypasses the existence and selection of the
    kernel. Entrywise return and the comparison come from the frame. -/
theorem shear_supply (w : rw_marked Q e o a M D P) (loop : Q e e) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t := by
  obtain ⟨f,R,N,⟨_,zero,_,rot,fe,slide,oe,_⟩,closed⟩ := hs_frame_supply w
  have run := (repeat_iff w.1 loop rot fe zero slide oe).mpr closed
  refine ⟨self_return_iff.mpr ⟨w.1,loop,(raw_whole w.1 loop).mpr ⟨run,?_⟩⟩,
    R,f,rot,fe,shear_comparison w loop rot fe⟩
  intro x y
  obtain ⟨b,v,_⟩ := ap_total w y x
  exact ⟨b,raw_path loop run w v⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSelfCriterion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Every solved table gives each point back from its own direction,
    including points outside the unit column. -/
theorem self_point (h : DirectionTests Q e) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  have whole := raw_complete h
  apply (self_point_iff (ra_origin w)).mpr
  intro k silent
  obtain ⟨a,r⟩ := ((raw_whole h.1 h.2.1).mp whole).2 k k
  rcases r.2.2 with blank|⟨_,_,i,p,ki,ik⟩
  · exact (raw_diagonal h r).mp blank
  exact (silent i ((p.1.2.2 ki k).mp (.inl (fun _ => Iff.rfl))) (h.1 _ _ ik)).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHShearCriterion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Sufficiency uses only the rank and rotation proofs. -/
theorem shear_direction (joint : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t)
    (side : (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∨
      (∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u)) : DirectionTests Q e := by
  have common := shear_common joint
  have turn := side.elim (shear_point_cycle common) (shear_cycle common)
  obtain ⟨sep,move⟩ := early_orbit common.2.1 turn
  obtain ⟨sym,loop,whole,_,_,_,_,tr,fe,ej,jj,quiet,both,_,_,m,fy,ye⟩ := common
  exact early_recover sym loop whole tr fe ej jj quiet both m fy ye sep move

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHShearCubic
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Three applications of the very same shift, on point names.
    Neither the shift nor its iteration refers to a frame or a unit. -/
theorem shear_iteration (w : rw_marked Q e o f M D P) (loop : Q e e) :
    let step (x y p z : X) := ∃ a, ContactProduct Q x y p a ∧ IntrinsicSum Q p a z
    let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
    ∀ x y p z, ContactArea Q x y p z ↔ C x y p z := by
  intro step C x y p z
  obtain ⟨d,base⟩ := hs_total w true am_unit am_unit x y
  have rd := hs_axis w base
  obtain ⟨c,cube,_⟩ := denominator_cube w rd
  apply (bare_power w loop base cube).1.trans
  obtain ⟨s,ds,dc⟩ := cube
  have change (u v : X) : step x y u v ↔ am_mul Q e o d u v := bare_shift w loop base
  constructor
  · intro cz
    obtain ⟨a,da,_⟩ := am_total w rd p
    obtain ⟨b,db,_⟩ := am_total w rd a
    obtain ⟨t,dt,_⟩ := am_total w rd b
    have tz := am_congr w (am_compose w dc (am_compose w ds da db) dt) cz am_refl am_refl
    exact ⟨a,b,(change p a).mpr da,(change a b).mpr db,
      (change b z).mpr (am_move w dt am_refl am_refl tz)⟩
  rintro ⟨a,b,pa,ab,bz⟩
  exact am_compose w dc (am_compose w ds ((change p a).mp pa) ((change a b).mp ab))
    ((change b z).mp bz)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiftSquare
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Cyclic interchange at one contact. Only an action that fixes the
    unit is being interchanged. No commutativity of motions is used. -/
theorem lift_interchange (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (p : sc_pair Q H G) (q : sc_pair Q A B)
    (eu : H e u) (ui : A u i) (ej : A e j) (jb : H j b) (hit : Q i e) : Q b e := by
  have r := sc_join p q
  have ei : Aligned Q e i := r.1.aligned ⟨u,eu,ui⟩
  have fixed := ge_touch ei loop hit
  obtain ⟨c,bc⟩ := q.1.1 b
  obtain ⟨_,s',sat⟩ := ge_saturate r
  have jc := repeat_fixed sym off (pmv_of s')
    (sat e i e ⟨u,eu,ui⟩ (am_rev fixed)) (sat j c c ⟨b,jb,bc⟩ am_refl) q.1 ej
  exact (rw_pair_congr (rb_shift_back q) ej bc jc e).mp loop


/-- One step on the unit and its inverse partner already represent
    the two orders of a cell. -/
theorem lift_reverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (p : sc_pair Q H G)
    (eu : H e u) (ve : G v e) : Contact.Match Q u e e v := by
  intro A B h i j ui ej
  have q := repeat_paired.mp h
  obtain ⟨b,jb⟩ := p.1.1 j
  exact Iff.trans ⟨lift_interchange sym loop off p q eu ui ej jb,
    lift_interchange sym loop off q p ej jb eu ui⟩ (p.2.2 jb ve).symm


/-- Reproducing the reference comparisons is exactly equality of (4)
    with the blank rows and the endpoints of repeated paired changes.
    The reverse proof uses neither a chart nor a pre-existing slide. -/
theorem lift_square (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) :
    Contact.Reproduce Q e ↔ ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a := by
  constructor
  · intro run a
    constructor
    · intro ea
      rcases repeat_roots sym loop run a (frame_direction.mp ea) with z|⟨H,G,u,p,eu,ua⟩
      · exact .inl z
      exact .inr ⟨H,G,u,repeat_paired.mpr p,eu,ua⟩
    rintro (z|⟨H,G,u,p,eu,ua⟩)
    · exact .inr (fun ⟨t,_,h⟩ => z t h)
    exact (p.1.2.2 ua e).mp ((p.1.2.2 eu e).mp (.inl (fun _ => Iff.rfl)))
  intro back a ea
  rcases (back a).mp ea with z|⟨H,G,u,h,eu,ua⟩
  · exact .inl z
  have p := repeat_paired.mp h
  obtain ⟨v,ve⟩ := p.2.1.2.1 e
  have ue := lift_reverse sym loop off p eu ve
  have read := raw_second (raw_transpose sym ue) (rb_shift_back (sc_swap sym p)) ua eu
  exact .inr ⟨e,u,u,v,frame_direction.mpr ((p.1.2.2 eu e).mp am_unit),
    frame_direction.mpr ((p.2.1.2.2 ve e).mpr am_unit),raw_self,ue,read,
    _,_,e,repeat_paired.mpr (rb_shift_back p),eu,loop⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiftContact
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Unit detection at an arbitrary contact. A motion fixing the first
    input fixes the unit, and conversely. No reading at that cell was given. -/
theorem lift_contact (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e) :
    Q x y ↔ Contact.Match Q x y e e := by
  refine ⟨?_,fun m => (m Eq Eq (repeat_paired.mpr (sc_refl Q)) x e rfl rfl).mpr loop⟩
  intro xy H G h i j xi ej
  have p := repeat_paired.mp h
  constructor
  · intro iy
    have fix := ge_touch (p.1.aligned xi) xy iy
    rcases pmv_spread sym (pmv_of p) ej with row|sep
    · exact (row e).mp loop
    have xe := rw_align (sep x i xi fix)
    obtain ⟨_,_,q,ax⟩ := (contact_reach sym loop run (total_aligned_flip xe)).resolve_left
      (fun z => z y xy)
    have offx : ¬ ∀ t, Contact.A Q x t := fun all => off fun t =>
      frame_direction.mpr (total_aligned_flip ((q.1.2.2 ax t).mpr
        (total_aligned_flip (frame_direction.mp (all t)))))
    obtain ⟨_,r',sat⟩ := ge_saturate p
    have row := repeat_fixed sym offx (pmv_of r') (sat _ _ _ xi (am_rev fix))
      (sat _ _ _ ej am_refl) (rb_shift_back q).1 ax
    exact (row e).mp loop
  intro je
  have fix := ge_touch (total_aligned_flip (p.1.aligned ej)) je loop
  exact (contact_fixed sym loop off run p ej fix xi y).mp xy


/-- Given a single successful test, pull the second argument back
    through its partner. This constructs an actual answer. -/
theorem lift_detect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e)
    (p : sc_pair Q H G) (xi : H x i) (iy : Q i y) :
    ∃ a, RawRead Q e x y a := by
  obtain ⟨b,by'⟩ := p.2.1.2.1 y
  obtain ⟨c,ec⟩ := p.2.1.1 e
  have m := (lift_contact sym loop off run).mp ((p.2.2 xi by').mpr iy)
  exact ⟨c,frame_direction.mpr ((p.2.1.2.2 ec e).mp am_unit),
    raw_second m (rb_shift_back p) by' ec,.inr ⟨_,_,i,repeat_paired.mpr p,xi,iy⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSelfProjection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Re-evaluate a contact after projecting the first argument onto
    the direction of the second. Checking a successful contact suffices.
    No unit, blank, symmetry or movement is used here. -/
theorem self_contact_iff :
    (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) ↔
    ∀ x k, Q x k → ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a :=
  ⟨fun h x k hit => ((h x k).mp hit).imp (fun _ a => ⟨a.1,a.2.1⟩),
   fun h x k => ⟨fun hit => (h x k hit).imp (fun _ a => ⟨a.1,a.2,
     (a.2 k (.inl (fun _ => Iff.rfl))).mp hit⟩),
     fun ⟨_,_,same,q⟩ => (same k (.inl (fun _ => Iff.rfl))).mpr q⟩⟩


/-- In a solved geometry every reading has a representative on the
    direction being read. This includes the entire blank direction. -/
theorem self_project (h : DirectionTests Q e) :
    ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a := by
  obtain ⟨o,_,_,_,_,w⟩ := contact_chart h
  have zero := ra_origin w
  have point := (self_point_iff zero).mp (self_point h)
  intro k x
  rcases ag_classify w k with z|⟨a,ka⟩
  · exact ⟨x,.inr (fun ⟨t,kt,_⟩ => z t kt),fun _ _ => Iff.rfl⟩
  have nk : ¬ Origin Q k := fun b => b a ka
  rcases rsl_test w nk x with ⟨t,kt,xt⟩|miss
  · have nt : ¬ Origin Q t := fun z => z x (w.1 _ _ xt)
    obtain ⟨b,tb,hit⟩ := (rsl_test w nt t).resolve_right (fun silent =>
      nt (point t (fun u tu hit => by
        obtain ⟨v,tv,row⟩ := frame_direction.mp tu
        exact silent v tv ((rw_column w.1 row).mpr hit))))
    have eq := (af_change w nk nt (rw_align kt) x b).mp
      (rb_shift_meet w.1 xt (w.1 _ _ hit))
    have dir := (calibration_axis w).mpr (frame_direction.mpr (rw_align kt))
    have line : Contact.A Q k b := (calibration_axis w).mp (by
      rcases (calibration_axis w).mpr (frame_direction.mpr (rw_align tb)) with full|incl
      · exact .inl full
      exact .inr fun u v agree => incl u v ((dir.resolve_left
        (fun full => nt ((calibration_full w).mp full))) u v agree))
    exact ⟨b,line,(frame_directional w.1).mpr eq⟩
  exact ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),(frame_directional w.1).mpr
    (fun t kt => ⟨fun h => (miss t kt h).elim,fun h => (zero t h).elim⟩)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiftAxes
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Paired changes reach the live tests in the second direction
    by transport from the first. -/
theorem lift_other (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (ft : Contact.A Q f t) : Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t := by
  obtain ⟨u,tu⟩ := rot.1.left t
  have eu := (ir_aligned rot.1 fe tu).mp (frame_direction.mp ft)
  rcases contact_reach sym loop run eu with z|⟨_,_,p,h⟩
  · exact .inl ((rot.1.origin tu).mpr z)
  exact .inr ⟨_,_,ir_pair rot.1.flip p,e,u,fe,tu,h⟩


/-- Projecting onto a direction generated from a self-contact
    distinguishes silence from a witnessed contact there. -/
theorem lift_split (loop : Q k k)
    (reach : ∀ t, Contact.A Q k t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H k t)
    (project : ∀ x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) (x : X) :
    sx_quiet Q k x ∨ ∃ t, Contact.A Q k t ∧ Q x t := by
  obtain ⟨a,ka,xa⟩ := project x
  rcases reach a ka with z|⟨_,_,p,h⟩
  · exact .inl fun t kt xt => z t ((xa t (frame_direction.mpr (rw_align kt))).mp xt)
  obtain ⟨t,kt⟩ := p.2.1.1 k
  have along := frame_direction.mpr ((p.2.1.2.2 kt k).mp am_unit)
  exact .inr ⟨t,along,(xa t along).mpr ((p.2.2 h kt).mp loop)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiftEquality
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Equality in (5) after evaluation. Testing the same input twice
    forces an output and makes all its outputs agree in that direction. -/
theorem lift_equality :
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ↔
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) := by
  constructor
  · intro eq
    have self (k x : X) := (eq k x x).mp (fun _ _ => Iff.rfl)
    refine ⟨fun x => (self e x).imp (fun _ h => h.1),?_⟩
    intro k x y u v xu yv
    obtain ⟨i,_,allX⟩ := self k x
    constructor
    · intro same
      obtain ⟨j,xj,allY⟩ := (eq k x y).mp same
      exact fun t kt => (allX u xu t kt).symm.trans
        ((allX j xj t kt).trans (allY v yv t kt))
    intro same
    obtain ⟨j,_,allY⟩ := self k y
    exact (eq k x y).mpr ⟨u,xu,fun b yb t kt => (same t kt).trans
      ((allY v yv t kt).symm.trans (allY b yb t kt))⟩
  rintro ⟨total,all⟩ k x y
  constructor
  · intro same
    obtain ⟨u,xu⟩ := total x
    exact ⟨u,xu,fun v yv => (all k x y u v xu yv).mp same⟩
  rintro ⟨u,xu,h⟩
  obtain ⟨v,yv⟩ := total y
  exact (all k x y u v xu yv).mpr (h v yv)


/-- Agreement on every live direction suffices even at a blank
    direction. Any individual test with a contact is itself live. -/
theorem lift_all (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e)
    (back : ∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x)
    (h : ∀ t, ¬ Origin Q t → Contact.Agree Q t x y → Contact.Agree Q t u v)
    (eq : Contact.Agree Q k x y) : Contact.Agree Q k u v := by
  intro t kt
  have test (live : ¬ Origin Q t) : Q u t ↔ Q v t := by
    have inc := ((back k t).mp kt).resolve_left
      (fun full => live ((self_full sym loop run off back).mp full))
    exact h t live (inc x y eq) t (.inl (fun _ => Iff.rfl))
  exact ⟨fun ut => (test (fun z => z u (sym _ _ ut))).mp ut,
    fun vt => (test (fun z => z v (sym _ _ vt))).mpr vt⟩


/-- Derive the entire equality from a previously reconstructed motion.
    This direction also applies to the bilinear comparison plane. -/
theorem lift_from_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (back : ∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) (move : ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) :
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v := by
  obtain ⟨_,_,m,fy,ye⟩ := move
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  have cover := local_cover sym loop whole rot fe (fun x => (local_polar sym loop whole rot fe both x).mp)
  have step := local_step_of_motion sym loop whole rot fe both m fy ye
  obtain ⟨_,d,de,df,_⟩ := step.1 e
  have oe : LocalStep Q e f o e := ⟨d,de,df,local_origin sym loop zero rot fe⟩
  have slide := local_slide sym loop zero rot fe whole cover step oe
  refine lift_equality.mpr ⟨step.1,?_⟩
  intro k x y u v xu yv
  have rev (t : X) (live : ¬ Origin Q t) : Contact.Agree Q t x y ↔ Contact.Agree Q t u v :=
    (frame_directional sym).trans ((slide.toParallel.compare (x:=x) (y:=y) live ⟨u,xu,am_refl⟩ ⟨v,yv,am_refl⟩).trans
      (frame_directional sym).symm)
  exact ⟨lift_all sym loop off run back (fun t l => (rev t l).mp),
    lift_all sym loop off run back (fun t l => (rev t l).mpr)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiftRecovery
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Even the projection at the reference mark follows from equality
    on return. It is the first entry of a local evaluation. -/
theorem lift_at_mark (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  intro x
  obtain ⟨_,_,_,_,_,a,_,_,_,ea,xa,_⟩ := (lift_equality.mp eq).1 x
  exact ⟨a,ea,xa⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiftSeparation
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Equal readings in the two directions allow the very same output.
    Reflecting (5) at that output gives the whole row immediately. -/
theorem lift_two_axes (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  obtain ⟨total,all⟩ := lift_equality.mp eq
  intro x y ex fx
  obtain ⟨u,d,de,df,xu,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ := total x
  have yu : LocalStep Q e f y u := ⟨d,de,df,fun t ft => (fx t ft).symm.trans (xu t ft),
    a,b,c,w,ea,fun t et => (ex t et).symm.trans (xa t et),fb,ab,ce,bc,ew,wc,uw⟩
  exact (Contact.whole Q x y).mpr fun k => (all k x y u u
    ⟨d,de,df,xu,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ yu).mpr (fun _ _ => Iff.rfl)


/-- Evaluation gives a total forward change before any readings at
    arbitrary cells or any positive crossing witnesses. -/
theorem lift_step (sym : ∀ x y, Q x y → Q y x) (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ContactForward Q f (LocalStep Q e f) := by
  obtain ⟨total,all⟩ := lift_equality.mp eq
  refine ⟨total,?_,?_⟩
  · intro k x y u v _ xu yv h
    exact (frame_directional sym).mp ((all k x y u v xu yv).mp ((frame_directional sym).mpr h))
  rintro x u ⟨_,_,_,same,_⟩
  exact (frame_directional sym).mp same


/-- The second projection is the first projection viewed through
    the given perpendicular motion. -/
theorem lift_at_other (sym : ∀ x y, Q x y → Q y x) (rot : hs_perp_motion Q R) (fe : R f e)
    (project : ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) :
    ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b := by
  intro x
  obtain ⟨y,xy⟩ := rot.1.left x
  obtain ⟨a,ea,ya⟩ := project y
  obtain ⟨b,ba⟩ := rot.1.right a
  exact ⟨b,frame_direction.mpr ((ir_aligned rot.1 fe ba).mpr (frame_direction.mp ea)),
    (frame_directional sym).mpr (hs_turn_same rot.1.flip fe xy ba ((frame_directional sym).mp ya))⟩


/-- Split by the transverse reading. If it is silent, projection
    onto the first axis already agrees on both and hence everywhere. -/
theorem lift_cover (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x := by
  have project := lift_at_mark eq
  have other := lift_at_other sym rot fe project
  intro x
  rcases lift_split ((rot.1.edge fe fe).mpr loop)
    (fun _ ft => lift_other sym loop run rot fe ft) other x with fx|⟨t,ft,xt⟩
  · obtain ⟨a,ea,xa⟩ := project x
    have fa : sx_quiet Q f a := by
      rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
      · exact fun t _ => z t
      exact oc_quiet sym p h (fun t ft et =>
        rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))
    have same : Same Q f a x := fun t ft =>
      ⟨fun q => (fa t ft q).elim,fun q => (fx t ft q).elim⟩
    have row := lift_two_axes eq a x (fun t et => (xa t et).symm) ((frame_directional sym).mpr same)
    exact .inr (am_along (frame_direction.mp ea) row)
  exact .inl (rw_hit sym (rw_line.mpr (frame_direction.mp ft)) xt)


/-- The blank and its step are both recovered. -/
theorem lift_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∃ o, Origin Q o ∧ LocalStep Q e f o e := by
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (lift_at_mark eq)
  obtain ⟨_,d,de,df,_⟩ := (lift_step sym eq).1 e
  exact ⟨o,zero,d,de,df,local_origin sym loop zero rot fe⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiftTravel
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- On blank rows saturation of the identity provides a change. -/
theorem lift_blanks (za : Origin Q a) (zb : Origin Q b) :
    ∃ T, ContactForward Q f T ∧ T a b := by
  have id : ContactForward Q f Eq := by
    refine ⟨fun x => ⟨x,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ _ _ rfl rfl h
      exact h
    rintro _ _ rfl _ _
    exact Iff.rfl
  exact ⟨_,contact_saturate id,a,rfl,fun t =>
    ⟨fun q => (za t q).elim,fun q => (zb t q).elim⟩⟩


/-- Saturating a paired change allows the blank to retain its name. -/
theorem lift_keep_blank (zero : Origin Q o) (p : sc_pair Q H G) (ab : H a b) :
    ∃ U, sc_pair Q U G ∧ U a b ∧ U o o := by
  obtain ⟨_,q,sat⟩ := ge_saturate p
  obtain ⟨z,oz⟩ := p.1.1 o
  have blank := (sc_origin p oz).mp zero
  exact ⟨_,q,sat _ _ _ ab am_refl,sat _ _ _ oz fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩⟩


/-- Start at the blank and conjugate the unit step to reach a given
    point. No inverse shift or addition law has been assumed. -/
theorem lift_leave (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : ContactForward Q f M) (oe : M o e) (eb : Aligned Q e b) :
    ∃ T, ContactForward Q f T ∧ T o b := by
  rcases contact_reach sym loop run eb with z|⟨_,_,p,h⟩
  · exact lift_blanks zero z
  obtain ⟨_,q,k,oo⟩ := lift_keep_blank zero p h
  exact ⟨_,(contact_conjugate sym m q).1,o,e,oo,oe,k⟩


/-- The preimage of the transverse mark goes to a blank. Use its
    paired changes to reach that blank from any axial point. -/
theorem lift_arrive (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oe : M o e) (ea : Aligned Q e a) :
    ∃ T, ContactForward Q f T ∧ T a o := by
  rcases contact_reach sym loop run ea with z|⟨_,_,p,h⟩
  · exact lift_blanks z zero
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,q,k⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨_,r',na,oo⟩ := lift_keep_blank zero (sc_join (rb_shift_back q) p)
    (a:=n) (b:=a) ⟨e,k,h⟩
  obtain ⟨v,nv⟩ := m.1 n
  have z := contact_predecessor sym loop zero rot fe run cover nf m oe nv
  have vo : SameRow Q v o := fun t =>
    ⟨fun vt => (z t vt).elim,fun ot => (zero t ot).elim⟩
  exact ⟨_,(contact_conjugate sym (contact_saturate m) r').1,n,o,na,⟨v,nv,vo⟩,oo⟩


/-- Two forward changes suffice to travel between arbitrary points
    on the unit direction while preserving agreement on every live one. -/
theorem lift_travel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oe : M o e) :
    ∀ a b, Aligned Q e a → Aligned Q e b →
      ∃ T, ContactForward Q f T ∧ T a b := by
  intro a b ea eb
  obtain ⟨U,left,ao⟩ := lift_arrive sym loop run rot fe zero cover m oe ea
  obtain ⟨V,right,ob⟩ := lift_leave sym loop run zero m oe eb
  refine ⟨Chain U V,⟨?_,?_,?_⟩,o,ao,ob⟩
  · intro x
    obtain ⟨u,xu⟩ := left.1 x
    obtain ⟨v,uv⟩ := right.1 u
    exact ⟨v,u,xu,uv⟩
  · rintro _ _ _ _ _ nk ⟨_,l,r⟩ ⟨_,s,t⟩ h
    exact right.2.1 nk r t (left.2.1 nk l s h)
  rintro _ _ ⟨_,l,r⟩ t ft
  exact (left.2.2 l t ft).trans (right.2.2 r t ft)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
