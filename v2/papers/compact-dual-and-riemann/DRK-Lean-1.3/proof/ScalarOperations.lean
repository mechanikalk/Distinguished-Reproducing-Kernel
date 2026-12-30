import TableActions

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Generation

/-! ## UnitLiteral -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j l m x z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T V : X → X → Prop}
variable {p q r s n : X}

theorem un_literal : Concise.ContactInput.unscaled Q ↔ ∃ e, un_at Q e := by
  constructor
  · rintro ⟨e,o,f,M,D,P,sym,⟨ml,mr,shift⟩,oe,q,⟨dl,dr,turn⟩,fe,split,
      ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
    refine ⟨e,o,f,M,D,P,sym,⟨ml,mr,?_⟩,oe,fun x r => q x (rw_line.mpr (rw_align r)),
      ⟨dl,dr,turn⟩,fe,?_,⟨T,i,j,⟨rw_pair_literal.mp p,rw_pair_literal.mp t,pair⟩,ei,je,ne⟩,?_⟩
    · exact fun nk xu yv s => (rw_same sym).mp (shift nk xu yv ((rw_same sym).mpr s))
    · intro x u xu
      rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,⟨l,n,b⟩,xa,ra⟩⟩
      · exact .inl (rw_hit sym r ut)
      · exact .inr ⟨xe,.inl (rw_line.mp r)⟩
      obtain ⟨w,rw,uw⟩ := rw_hit sym r ut
      exact .inr ⟨xe,.inr ⟨_,_,V,rw,uw,⟨l,n,b⟩,xa,rw_line.mp ra⟩⟩
    intro a r
    rcases grid _ (rw_line.mpr r) with row|⟨H,J,z,u,v,⟨h,j,b⟩,rest⟩
    · exact .inl row
    exact .inr ⟨H,J,z,u,v,⟨rw_pair_literal.mp h,rw_pair_literal.mp j,b⟩,rest⟩
  rintro ⟨e,o,f,M,D,P,sym,⟨ml,mr,shift⟩,oe,q,d,fe,split,
    ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
  refine ⟨e,o,f,M,D,P,sym,⟨ml,mr,?_⟩,oe,?_,⟨d.left,d.right,fun a b => d.edge a b⟩,
    fe,?_,⟨T,i,j,⟨rw_pair_literal.mpr p,rw_pair_literal.mpr t,pair⟩,ei,je,ne⟩,?_⟩
  · exact fun nk xu yv s => (rw_same sym).mpr (shift nk xu yv ((rw_same sym).mp s))
  · intro w r fw
    obtain ⟨_,s,h⟩ := rw_hit sym r fw
    exact q _ s h
  · intro x u xu
    rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,b,xa,ra⟩⟩
    · exact .inl ⟨t,rw_line.mpr (rw_align r),ut⟩
    · exact .inr ⟨xe,.inl (rw_line.mpr r)⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,rw_line.mpr (rw_align r),ut,
      ⟨b.left,b.right,fun u v => b.edge u v⟩,xa,rw_line.mpr ra⟩⟩
  intro a r
  rcases grid _ (rw_line.mp r) with row|⟨H,J,z,u,v,⟨h,j,b⟩,rest⟩
  · exact .inl row
  exact .inr ⟨H,J,z,u,v,⟨rw_pair_literal.mpr h,rw_pair_literal.mpr j,b⟩,rest⟩

theorem un_forget (w : rw_marked Q e o f M D P) : un_marked Q e o f M D P := by
  obtain ⟨sym,m,oe,q,d,fe,split,phase,grid⟩ := w
  refine ⟨sym,m,oe,q,d,fe,split,phase,?_⟩
  intro a ra
  rcases grid a ra with ao|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,_,path⟩
  · exact .inl ao
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,path⟩

theorem un_weaken (h : Concise.ContactInput.rows Q) : Concise.ContactInput.unscaled Q := by
  obtain ⟨_,_,_,_,_,_,w⟩ := rw_literal.mp h
  exact un_literal.mpr ⟨_,_,_,_,_,_,un_forget w⟩

end

/-! ## UnitOrigin -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o h m x y w v : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {s : X}

/-- The origin argument is valid before the period test. -/
theorem un_step (w : un_marked Q e o f M D P) : pmx_step Q e o M := by
  obtain ⟨_,m,oe,_,_,_,s,_⟩ := w
  exact ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩

end

/-! ## InterLiteral -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j l m x z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T V : X → X → Prop}
variable {p q r s n : X}

theorem ixc_literal : Concise.ContactInput.transverse Q ↔ ∃ e, il_at Q e := by
  constructor
  · rintro ⟨e,o,f,M,P,sym,⟨ml,mr,shift⟩,oe,q,nf,split,
      ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
    refine ⟨e,o,f,M,P,sym,⟨ml,mr,?_⟩,oe,fun x r => q x (rw_line.mpr (rw_align r)),
      nf,?_,⟨T,i,j,⟨rw_pair_literal.mp p,rw_pair_literal.mp t,pair⟩,ei,je,ne⟩,?_⟩
    · exact fun nk xu yv s => (rw_same sym).mp (shift nk xu yv ((rw_same sym).mpr s))
    · intro x u xu
      rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,⟨l,n,b⟩,xa,ra⟩⟩
      · exact .inl (rw_hit sym r ut)
      · exact .inr ⟨xe,.inl (rw_line.mp r)⟩
      obtain ⟨w,rw,uw⟩ := rw_hit sym r ut
      exact .inr ⟨xe,.inr ⟨_,_,V,rw,uw,⟨l,n,b⟩,xa,rw_line.mp ra⟩⟩
    intro a r
    rcases grid _ (rw_line.mpr r) with row|⟨H,J,z,⟨h,j,b⟩,rest⟩
    · exact .inl row
    exact .inr ⟨H,J,z,⟨rw_pair_literal.mp h,rw_pair_literal.mp j,b⟩,rest⟩
  rintro ⟨e,o,f,M,P,sym,⟨ml,mr,shift⟩,oe,q,nf,split,
    ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
  refine ⟨e,o,f,M,P,sym,⟨ml,mr,?_⟩,oe,?_,nf,?_,⟨T,i,j,⟨rw_pair_literal.mpr p,rw_pair_literal.mpr t,pair⟩,ei,je,ne⟩,?_⟩
  · exact fun nk xu yv s => (rw_same sym).mpr (shift nk xu yv ((rw_same sym).mp s))
  · intro w r fw
    obtain ⟨_,s,h⟩ := rw_hit sym r fw
    exact q _ s h
  · intro x u xu
    rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,b,xa,ra⟩⟩
    · exact .inl ⟨t,rw_line.mpr (rw_align r),ut⟩
    · exact .inr ⟨xe,.inl (rw_line.mpr r)⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,rw_line.mpr (rw_align r),ut,
      ⟨b.left,b.right,fun u v => b.edge u v⟩,xa,rw_line.mpr ra⟩⟩
  intro a r
  rcases grid _ (rw_line.mp r) with row|⟨H,J,z,⟨h,j,b⟩,rest⟩
  · exact .inl row
  exact .inr ⟨H,J,z,⟨rw_pair_literal.mpr h,rw_pair_literal.mpr j,b⟩,rest⟩

/-- Every older witness already provides a nonblank transverse direction. -/
theorem ixc_drop (w : un_marked Q e o f M D P) : il_raw Q e o f M P := by
  have step := un_step w
  obtain ⟨sym,m,oe,q,d,fe,split,phase,grid⟩ := w
  refine ⟨sym,m,oe,q,fun h => pmx_live sym step ((d.origin fe).mp h),split,phase,?_⟩
  intro a ra
  rcases grid a ra with ao|⟨H,J,i,_,_,p,ei,ia,_,_,_,path⟩
  · exact .inl ao
  exact .inr ⟨H,J,i,p,ei,ia,path⟩

theorem ixc_weaken (h : Concise.ContactInput.unscaled Q) : Concise.ContactInput.transverse Q := by
  obtain ⟨_,_,_,_,_,_,w⟩ := un_literal.mp h
  exact ixc_literal.mpr ⟨_,_,_,_,_,ixc_drop w⟩

end

/-! ## UnitShift -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e a b c d i k m x y u v t : X}
variable {M : X → X → Prop}
variable {H J : X → X → Prop}
variable {p r s : X}

/-- Displace at the new mark by entering through the inverse partner
    and leaving through the forward motion. -/
def un_shift (H J M : X → X → Prop) (x y : X) :=
  ∃ a b, J a x ∧ M a b ∧ H b y

theorem un_parallel (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J) :
    pmx_map Q H := by
  refine ⟨p.1.1,p.1.2.1,?_⟩
  intro k x y u v _ xu yv s t rt
  obtain ⟨a,ta⟩ := p.2.1.2.1 t
  have ra := (p.2.1.2.2 ta k).mpr (rw_align rt)
  exact (p.2.2 xu ta).symm.trans
    (((rw_same sym).mpr s a (rw_line.mpr ra)).trans (p.2.2 yv ta))

theorem un_shift_map (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (m : pmx_map Q M) : pmx_map Q (un_shift H J M) := by
  have enter := un_parallel sym (rb_shift_back (sc_swap sym p))
  have leave := un_parallel sym p
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨a,ax⟩ := p.2.1.2.1 x
    obtain ⟨b,ab⟩ := m.1 a
    obtain ⟨y,by'⟩ := p.1.1 b
    exact ⟨y,a,b,ax,ab,by'⟩
  · intro y
    obtain ⟨b,by'⟩ := p.1.2.1 y
    obtain ⟨a,ab⟩ := m.2.1 b
    obtain ⟨x,ax⟩ := p.2.1.1 a
    exact ⟨x,a,b,ax,ab,by'⟩
  rintro k x y u v nk ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ s
  exact leave.2.2 nk bu dv (m.2.2 nk ab cd (enter.2.2 nk ax cy s))

theorem un_along (m : LineMotion Q H) (ei : H e i) (r : Aligned Q e a) :
    Aligned Q i a :=
  total_aligned_flip ((m.2.2 ei a).mp (total_aligned_flip r))

theorem un_hit (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (ei : H e i) (bu : H b u) (r : Radial Q e t) (bt : Q b t) :
    ∃ v, Radial Q i v ∧ Q u v := by
  obtain ⟨v,tv⟩ := p.2.1.1 t
  have ev := (p.2.1.2.2 tv e).mp (rw_align r)
  exact rw_hit sym (rw_line.mpr (un_along p.1 ei ev)) ((p.2.2 bu tv).mp bt)

end

/-! ## InterNormalize -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {A B G H J P T U V : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}
variable {p q r s g : X}

/-- The root of the motion from the new mark to a target row
    gives both steps there. Closing under row agreement makes the
    destination and the return endpoint literal names. -/
theorem dc_grid_at (w : dc_raw Q e o f M D P) (p : sc_pair Q H J)
    (ei : H e i) (ik : H i k) (ke : Q k e) :
    ∃ U, dc_closed Q i o U := by
  obtain ⟨U,phase,path⟩ := dc_paths w p ei
  refine ⟨U,phase,?_⟩
  intro a ai
  have ae := total_aligned_flip ((p.1.2.2 ei a).mpr (total_aligned_flip ai))
  rcases dc_raw_axis w ae with ao|⟨A,B,m,ea⟩
  · exact .inl ao
  obtain ⟨G,T,g,square⟩ := dc_raw_root w (sc_join (rb_shift_back p) m)
  obtain ⟨t,it⟩ := g.1.1 i
  obtain ⟨b,tb⟩ := g.1.1 t
  have ba := am_rev (square i a b ⟨e,ei,ea⟩ ⟨t,it,tb⟩)
  obtain ⟨R,r,inc⟩ := am_full g
  have ri := inc _ _ _ _ it am_refl am_refl
  have ra := inc _ _ _ _ tb am_refl ba
  refine .inr ⟨R,T,t,pmv_of r,ri,ra,?_,path _ _ _ (sc_join r r) ⟨t,ri,ra⟩⟩
  intro contact
  obtain ⟨y,by'⟩ := g.1.1 b
  obtain ⟨z,yz⟩ := g.1.1 y
  have zi := dc_period w p ei ik ke (sc_join g g) ⟨t,it,tb⟩ ((ba i).mpr contact) ⟨y,by',yz⟩
  exact ⟨y,inc _ _ _ _ by' ba am_refl,inc _ _ _ _ yz am_refl zi⟩

/-- An independent motion on the transverse line suffices to transport
    the second contact in the shift test. -/
theorem dc_shift_step (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (ei : H e i) (m : LineMotion Q A) (fj : A f j) (s : rw_step Q e f M) :
    rw_step Q i j (un_shift H J M) := by
  rintro x u ⟨a,b,ax,ab,bu⟩
  rcases s _ _ ab with ⟨t,r,bt⟩|⟨ae,w⟩
  · exact .inl (un_hit sym p ei bu r bt)
  refine .inr ⟨((sc_swap sym p).2.2 ax ei).mp ae,?_⟩
  rcases w with ea|⟨t,d,V,r,bt,g,ad,ed⟩
  · exact .inl (un_along p.1 ei ((p.2.1.2.2 ax e).mp ea))
  obtain ⟨v,tv⟩ := p.2.1.1 t
  have jv := un_along m fj ((p.2.1.2.2 tv f).mp (rw_align r))
  obtain ⟨l,rl,ul⟩ := rw_hit sym (rw_line.mpr jv) ((p.2.2 bu tv).mp bt)
  obtain ⟨c,xc⟩ := g.left x
  have dc : ir_push V J d c := ⟨a,x,ad,xc,ax⟩
  have ec := ((ir_pair g (sc_swap sym p)).1.2.2 dc e).mp ed
  exact .inr ⟨l,c,V,rl,ul,g,xc,un_along p.1 ei ec⟩

/-- The partner can use every name of the blank row. -/
theorem dc_move_shift (w : dc_raw Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (l : LineMotion Q A) (fj : A f j) :
    ∃ N, pmx_map Q N ∧ N o i ∧ rw_step Q i j N := by
  have q := sc_swap w.1 p
  obtain ⟨T,r,s⟩ := ge_saturate q
  obtain ⟨a,oa⟩ := q.1.1 o
  have z := dc_origin w
  have za := (sc_origin q oa).mp z
  have ao : SameRow Q a o :=
    fun t => ⟨fun h => (za t h).elim,fun h => (z t h).elim⟩
  have m := sc_swap w.1 r
  exact ⟨un_shift H T M,un_shift_map w.1 m w.2.1,
    ⟨o,e,s _ _ _ oa ao,w.2.2.1,ei⟩,dc_shift_step w.1 m ei l fj w.2.2.2.2.2.2.1⟩

/-- Keep the turn. Pull the new unit back through it to obtain the
    transverse mark. The conjugate motion reaches that mark directly. -/
theorem dc_normalize (w : dc_raw Q e o f M D P) :
    ∃ i j N U, dc_marked Q i o j N D U := by
  obtain ⟨H,J,i,k,p,ei,ik,ke⟩ := dc_incoming w
  have d := w.2.2.2.2.1
  obtain ⟨j,ji⟩ := d.right i
  have a := ir_pair d.flip p
  have fj : ir_push (fun x y => D y x) H f j := ⟨e,i,w.2.2.2.2.2.1,ji,ei⟩
  obtain ⟨N,m,oi,step⟩ := dc_move_shift w p ei a.1 fj
  obtain ⟨U,g⟩ := dc_grid_at w p ei ik ke
  refine ⟨i,j,N,U,w.1,m,oi,?_,d,ji,step,g⟩
  have quiet := oc_quiet w.1 a fj w.2.2.2.1
  intro t rt jt
  have te := (p.1.2.2 ei t).mpr (total_aligned_flip (rw_align rt))
  obtain ⟨b,rb,row⟩ := total_aligned_flip te
  exact quiet b rb ((rw_column w.1 row).mpr jt)

end

/-! ## InterTurn -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h j k m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P U V : X → X → Prop}
variable {p q r s g : X}

theorem il_active (w : il_raw Q e o f M P) (ea : Aligned Q e a)
    (na : ¬ Origin Q a) : ∃ H J, sc_pair Q H J ∧ H e a := by
  apply (il_raw_axis w ea).resolve_left
  intro ao
  exact na fun k ak => il_origin w k ((ao k).mp ak)

theorem il_contact (w : il_raw Q e o f M P) :
    ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
  intro x xe
  obtain ⟨a,V,v,xa,ea⟩ := il_raw_local w x xe
  exact ⟨a,V,v,xa,il_active w ea (fun za => (v.origin xa).mpr za e xe)⟩

/-- A contact at the reference turns its entire live direction onto the
    axis. Pull a paired motion back along that turn to reverse silence. -/
theorem il_reverse (w : il_raw Q e o f M P) (ny : ¬ Origin Q y)
    (ey : sx_quiet Q e y) : sx_quiet Q y e := by
  intro t rt et
  obtain ⟨a,V,v,ta,_,_,p,ea⟩ := il_contact w t (w.1 _ _ et)
  obtain ⟨b,yb⟩ := v.left y
  have ba := (ir_aligned v yb ta).mp (rw_align rt)
  have eb := total_aligned_flip ((p.1.2.2 ea b).mpr ba)
  obtain ⟨_,_,r,eb'⟩ := il_active w eb (fun zb => ny ((v.origin yb).mpr zb))
  have h := ir_pair v.flip (sc_join (rb_shift_back r) p)
  exact oc_quiet w.1 h (x:=y) (y:=t) ⟨b,a,yb,ta,e,eb',ea⟩ ey e (.inl rfl) (w.1 _ _ et)

/-- The shift predecessor of f cannot miss the transverse direction.
    Otherwise the shift sends that silence to the two axes together,
    which characterizes the blank row. -/
theorem il_predecessor (w : il_raw Q e o f M P) (xf : M x f) : ¬ sx_quiet Q f x := by
  have z := il_origin w
  have q := w.2.2.2.1
  have nf := w.2.2.2.2.1
  intro fx
  have same : Same Q f x o := fun t r =>
    ⟨fun h => (fx t r h).elim,fun h => (z t h).elim⟩
  have fe := w.2.1.2.2 nf xf w.2.2.1 same
  have ff : sx_quiet Q f f := fun t r h => il_reverse w nf q t r ((fe t r).mp h)
  have fo := il_joint w f o q ff (fun t _ => z t) (fun t _ => z t)
  exact nf fun t h => z t ((fo t).mp h)

/-- First move the predecessor of f onto the axis. The image of f must
    meet an axial probe, so a second local turn brings f onto the axis. -/
theorem il_rotate (w : il_raw Q e o f M P) :
    ∃ b D, Bridge Q Q D ∧ D f b ∧ Aligned Q e b := by
  obtain ⟨x,xf⟩ := w.2.1.2.1 f
  have xe := ((pmx_contact w.1 (il_step w) w.2.2.2.1).2 _ _ xf).mpr w.2.2.2.1
  obtain ⟨a,V,v,xa,_,_,p,ea⟩ := il_contact w x xe
  obtain ⟨y,fy⟩ := v.left f
  have ny : ¬ Origin Q y := fun zy => w.2.2.2.2.1 ((v.origin fy).mpr zy)
  have hit : ¬ sx_quiet Q e y := by
    intro ey
    have ya := oc_quiet w.1 p ea (il_reverse w ny ey)
    exact il_predecessor w xf (rr_quiet v.flip fy xa ya)
  obtain ⟨t,rt,yt⟩ := (pmx_decide w.1 (il_step w) w.2.2.2.1 y).resolve_right hit
  obtain ⟨_,_,r,et⟩ := il_active w (rw_align rt) (fun zt => zt y (w.1 _ _ yt))
  obtain ⟨b,U,u,yb,eb⟩ := lc_touch w.1 (il_contact w) r et yt
  exact ⟨b,_,rr_compose v u,⟨y,fy,yb⟩,eb⟩

/-- Pull the reference back along the constructed turn. This can change
    the name and scale of the transverse point, preserving its line. -/
theorem il_turn (w : il_raw Q e o f M P) : ∃ j D, dc_raw Q e o j M D P := by
  obtain ⟨b,D,d,fb,eb⟩ := il_rotate w
  obtain ⟨j,je⟩ := d.right e
  obtain ⟨H,J,p,eb'⟩ := il_active w eb (fun zb => w.2.2.2.2.1 ((d.origin fb).mpr zb))
  have r := ir_pair d.flip (rb_shift_back p)
  have fj : ir_push (fun x y => D y x) (fun x y => H y x) f j := ⟨b,e,fb,je,eb'⟩
  obtain ⟨sym,m,oe,q,_,s,g⟩ := w
  refine ⟨j,D,sym,m,oe,oc_quiet sym r fj q,d,je,?_,g⟩
  intro x u xu
  rcases s x u xu with hit|⟨xe,ax|⟨t,a,V,rt,ut,v,xa,ea⟩⟩
  · exact .inl hit
  · exact .inr ⟨xe,.inl ax⟩
  obtain ⟨k,rk,uk⟩ := rw_hit sym (rw_line.mpr (un_along r.1 fj (rw_align rt))) ut
  exact .inr ⟨xe,.inr ⟨k,a,V,rk,uk,v,xa,ea⟩⟩

end

/-! ## CoordEdge -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y z w u v t : X}
variable {M : X → X → Prop}
variable {A B H J P T U V : X → X → Prop}
variable {p q r s g : X}

/-- Write A = H² and B = J². A local paired motion carries the edge
    b → A b to p → A p, where b = B e. Its partner takes A p off
    the reference row. Only the label p is shared across destinations. -/
def ce_grid (Q : X → X → Prop) (e o p : X) :=
  ∀ a, Aligned Q e a → SameRow Q a o ∨
    ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      ∃ b c d j V W, pmv_pair Q V W ∧ Chain J J e b ∧ Chain H H b c ∧
        Chain H H p d ∧ V b p ∧ V c d ∧ W d j ∧ ¬ SameRow Q j e

def ce_raw (Q : X → X → Prop) (e o f : X) (M : X → X → Prop) (p : X) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧ sx_quiet Q e f ∧
    (¬ Origin Q f) ∧ rw_step Q e f M ∧ ce_grid Q e o p

theorem ce_axes (g : ce_grid Q e o p) {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  rcases g a al with row|⟨H,J,i,h,ei,ia,_⟩
  · exact .inl (am_rev row)
  exact .inr ⟨_,_,pmv_join h h,i,ei,ia⟩

theorem ce_exact (w : ce_raw Q e o f M p) (m : pmv_pair Q H J) : sc_pair Q H J :=
  rw_motion_reflect w.1 (ce_axes w.2.2.2.2.2.2)
    (ge_off w.1 w.2.2.2.2.1 w.2.2.2.1) m

/-- This version of faithfulness only compares paired motions with
    the same literal value at the reference. -/
theorem ce_agree (w : ce_raw Q e o f M p) (h : sc_pair Q H J) (r : sc_pair Q A B)
    (ha : H e a) (ea : A e a) : ∀ x y z, H x y → A x z → SameRow Q y z := by
  intro x y z hx ax
  obtain ⟨t,ty⟩ := r.1.2.1 y
  have xt := rw_motion_fixed w.1 (ce_axes w.2.2.2.2.2.2)
    (ge_off w.1 w.2.2.2.2.1 w.2.2.2.1)
    (pmv_of (sc_join h (rb_shift_back r))) ⟨a,ha,ea⟩
    (show Chain H (fun s u => A u s) x t from ⟨y,hx,ty⟩)
  exact rw_pair_congr r ty ax (am_rev xt)

/-- The split at the shift edge from o to e forces at least one
    nonexceptional destination, so the local tests cannot be vacuous. -/
theorem ce_active (w : ce_raw Q e o f M p) :
    ∃ a, Aligned Q e a ∧ ¬ SameRow Q a o := by
  obtain ⟨sym,m,oe,q,_,s,_⟩ := w
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩
  have read := (pmx_contact sym step q).2 _ _ oe
  rcases step.2.2 _ _ oe with hit|⟨t,rt,et⟩
  · exact ⟨e,rw_align (.inl rfl),fun row =>
      read.mp hit e (.inl rfl) ((row e).mpr hit)⟩
  exact ⟨t,rw_align rt,fun row => read.mp ((row e).mp (sym _ _ et)) t rt et⟩

/-- One edge supplies a paired action taking e to p. Its partner
    takes p off the reference row, separating the adjoint reading. -/
theorem ce_phase (w : ce_raw Q e o f M p) :
    ∃ P T q, sc_pair Q P T ∧ P e p ∧ T q e ∧ ¬ SameRow Q p q := by
  obtain ⟨a,al,live⟩ := ce_active w
  obtain ⟨H,J,_,h,_,_,b,_,d,j,V,W,v,eb,_,pd,bp,_,dj,ne⟩ :=
    (w.2.2.2.2.2.2 a al).resolve_left live
  have r := sc_join (sc_swap w.1 (ce_exact w (pmv_join h h))) (ce_exact w v)
  obtain ⟨q,qe⟩ := r.2.1.2.1 e
  have pj : Chain (Chain H H) W p j := ⟨d,pd,dj⟩
  exact ⟨_,_,q,r,⟨b,eb,bp⟩,qe,fun row => ne ((ge_rows (sc_swap w.1 r) pj qe).mp row)⟩

/-- V after B takes e to p, so it agrees with the same P in every
    trial. The local edge gives agreement of the two orders of V
    and A at B e. Precomposing by B propagates this agreement to
    every input. Equal output rows admit one common enlargement U. -/
theorem ce_path {W : X → X → Prop} (w : ce_raw Q e o f M p)
    (r : sc_pair Q P T) (ep : P e p)
    (sat : ∀ x y z, P x y → SameRow Q y z → U x z)
    (h : sc_pair Q A B) (ea : A e a) (v : sc_pair Q V W)
    (eb : B e b) (bc : A b c) (pd : A p d) (bp : V b p) (cd : V c d) :
    op_path U A B e a := by
  have back := sc_swap w.1 h
  have same := ce_agree w r (sc_join back v) ep ⟨b,eb,bp⟩
  have cross := ce_agree w (sc_join back (sc_join h v)) (sc_join back (sc_join v h))
    ⟨b,eb,c,bc,cd⟩ ⟨b,eb,p,bp,pd⟩
  obtain ⟨x,xe⟩ := back.1.2.1 e
  obtain ⟨z,za⟩ := back.1.2.1 a
  obtain ⟨y,ey⟩ := v.1.1 e
  obtain ⟨u,au⟩ := v.1.1 a
  obtain ⟨t,yt⟩ := h.1.1 y
  obtain ⟨i,xi⟩ := r.1.1 x
  obtain ⟨k,zk⟩ := r.1.1 z
  have ut := cross x u t ⟨e,xe,a,ea,au⟩ ⟨e,xe,y,ey,yt⟩
  exact ⟨x,y,z,t,xe,sat _ _ _ xi (same x i y xi ⟨e,xe,ey⟩),yt,za,
    sat _ _ _ zk (am_trans (same z k u zk ⟨a,za,au⟩) ut)⟩

theorem ce_restore (w : ce_raw Q e o f M p) : ∃ P, il_raw Q e o f M P := by
  obtain ⟨P,T,q,r,ep,qe,ne⟩ := ce_phase w
  obtain ⟨U,u,sat⟩ := ge_saturate r
  refine ⟨U,w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1,
    ⟨T,p,q,pmv_of u,sat _ _ _ ep am_refl,qe,ne⟩,?_⟩
  intro a al
  rcases w.2.2.2.2.2.2 a al with row|⟨H,J,i,h,ei,ia,b,c,d,_,V,W,v,eb,bc,pd,bp,cd,_⟩
  · exact .inl row
  exact .inr ⟨H,J,i,h,ei,ia,ce_path w r ep sat (ce_exact w (pmv_join h h))
    ⟨i,ei,ia⟩ (ce_exact w v) eb bc pd bp cd⟩

/-- Starting from the old action, each trial takes V to be P
    after the reversed B, enlarged by equal output rows. -/
theorem ce_reduce (w : il_raw Q e o f M P) : ∃ p, ce_raw Q e o f M p := by
  obtain ⟨_,_,raw⟩ := il_turn w
  obtain ⟨⟨T,p,q,m,ep,qe,ne⟩,grid⟩ := w.2.2.2.2.2.2
  have r := il_raw_exact w m
  obtain ⟨j,pj⟩ := r.2.1.1 p
  have je : ¬ SameRow Q j e := fun row => ne ((ge_rows (sc_swap w.1 r) pj qe).mpr row)
  refine ⟨p,w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1,?_⟩
  intro a al
  rcases grid a al with row|⟨H,J,i,h,ei,ia,_⟩
  · exact .inl row
  have s := il_raw_exact w (pmv_join h h)
  obtain ⟨V,v,sat⟩ := ge_saturate (sc_join (rb_shift_back (sc_swap w.1 s)) r)
  obtain ⟨b,eb⟩ := s.2.1.1 e
  obtain ⟨c,bc⟩ := s.1.1 b
  obtain ⟨d,pd⟩ := s.1.1 p
  obtain ⟨x,xc⟩ := s.2.1.2.1 c
  obtain ⟨y,xy⟩ := r.1.1 x
  exact .inr ⟨H,J,i,h,ei,ia,b,c,d,j,V,_,pmv_of v,eb,bc,pd,
    sat b p p ⟨e,eb,ep⟩ am_refl,
    sat c y d ⟨x,xc,xy⟩ (dc_cross raw s bc xc xy eb ep pd),⟨p,pd,pj⟩,je⟩

theorem ce_iff : (∃ p, ce_raw Q e o f M p) ↔ ∃ P, il_raw Q e o f M P :=
  ⟨fun ⟨_,w⟩ => ce_restore w,fun ⟨_,w⟩ => ce_reduce w⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Generation
open NativeIncidencePlane (Origin)
open NativeIncidencePlane (Same)

/-! ## NativeTranslationAssoc -/
section
variable {X : Type} {Q : X → X → Prop}
variable {i j k x y z w o a b c r s t u v l : X}
variable {n h : X}
variable {T : X → X → X → Prop} {d : X}

def OrderedAt (Q : X → X → Prop) (T : X → X → X → Prop) (k x y z : X) :=
  ∀ {a b u v}, T x y a → T y z b → T a z u → T x b v → Same Q k u v

theorem ordered_left (h : ProbeSum Q T) (ho : Origin Q o) (nk : ¬ Origin Q k)
    (s : Same Q k x o) (y z : X) : OrderedAt Q T k x y z := by
  intro a b u v l r m n
  have ay := h.compatible nk s ident l (h.zero ho y).1
  exact link (h.compatible nk ay ident m r) (flip (h.compatible nk s ident n (h.zero ho b).1))

theorem ordered_right (h : ProbeSum Q T) (ho : Origin Q o) (nk : ¬ Origin Q k)
    (s : Same Q k z o) (x y : X) : OrderedAt Q T k x y z := by
  intro a b u v l r m n
  have by' := h.compatible nk ident s r (h.zero ho y).2
  exact link (h.compatible nk ident s m (h.zero ho a).2) (flip (h.compatible nk ident by' n l))

theorem ordered_cross (h : ProbeSum Q T) (nk : ¬ Origin Q k)
    (r : Same Q k x i) (s : Same Q k z j)
    (sep : Generation.Separates Q c d)
    (left : OrderedAt Q T c i y j) (right : OrderedAt Q T d i y j) :
    OrderedAt Q T k x y z := by
  intro a b u v l t m n
  obtain ⟨a',l'⟩ := h.total i y
  obtain ⟨b',t'⟩ := h.total y j
  obtain ⟨_,m'⟩ := h.total a' j
  obtain ⟨_,n'⟩ := h.total i b'
  have rows := sep (left l' t' m' n') (right l' t' m' n')
  exact link (h.compatible nk (h.compatible nk r ident l l') s m m')
    (link (fun w _ => rows w) (flip (h.compatible nk r (h.compatible nk ident s t t') n n')))

theorem four_assoc (four : Four Q) (ho : Origin Q o) (h : ProbeSum Q T)
    (l : T x y a) (r : T y z b) (m : T a z u) (n : T x b v) : SameRow Q u v := by
  obtain ⟨i,j,k,t,ni,nj,nk,nt,ij,kt,ik,it,jk,jt⟩ := four
  obtain ⟨c,xc,co⟩ := ij x o
  obtain ⟨d,zd,do'⟩ := kt z o
  have jc := ordered_left h ho nj co y
  have td (w : X) : OrderedAt Q T t w y d := ordered_right h ho nt do' w y
  have ixd : OrderedAt Q T i x y d := ordered_cross h ni xc ident jt (jc d) (td c)
  have kcz : OrderedAt Q T k c y z := ordered_cross h nk ident zd jt (jc d) (td c)
  have ixz : OrderedAt Q T i x y z := ordered_cross h ni xc ident jk (jc z) kcz
  have kxz : OrderedAt Q T k x y z := ordered_cross h nk ident zd it ixd (td x)
  exact ik (ixz l r m n) (kxz l r m n)

theorem four_comm (four : Four Q) (ho : Origin Q o) (h : ProbeSum Q T)
    (l : T x y a) (r : T y x b) : SameRow Q a b := by
  have rev : ProbeSum Q (fun x y z => T y x z) :=
    ⟨fun x y => h.total y x,fun hx y => ⟨(h.zero hx y).2,(h.zero hx y).1⟩,
     fun nk s t => h.compatible nk t s⟩
  exact Generation.sum_rows ⟨o,ho⟩ four h rev l r

end

/-! ## NativeTranslationSlide -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f i j k x y z w o a r s t u v l : X}
variable {h : X}
variable {M : X → X → Prop}
variable {T : X → X → X → Prop}

theorem four_cancel (four : Four Q) (ho : Origin Q o) (h : ProbeSum Q T)
    (inv : T e a o) (nk : ¬ Origin Q k) (l : T e x u) (r : T e y v)
    (eq : Same Q k u v) : Same Q k x y := by
  obtain ⟨w,t⟩ := h.total a e
  have ow := four_comm four ho h inv t
  obtain ⟨i,wx⟩ := h.total w x
  obtain ⟨j,wy⟩ := h.total w y
  obtain ⟨_,au⟩ := h.total a u
  obtain ⟨_,av⟩ := h.total a v
  have ix : Same Q k x i := h.compatible nk (fun z _ => ow z) ident (h.zero ho x).1 wx
  have jy : Same Q k y j := h.compatible nk (fun z _ => ow z) ident (h.zero ho y).1 wy
  have left := four_assoc four ho h t l wx au
  have right := four_assoc four ho h t r wy av
  exact link ix (link (fun z _ => left z)
    (link (h.compatible nk ident eq au av) (link (fun z _ => (right z).symm) (flip jy))))

theorem four_slide (four : Four Q) (ho : Origin Q o) (v : IntrinsicSum Q e a o)
    (nf : ¬ Origin Q f) (r : Same Q f o e) : ∃ M, Slide Q f M ∧ M o e := by
  obtain ⟨T,h,inv⟩ := v
  let M := fun x y => ∃ z, T e x z ∧ SameRow Q z y
  refine ⟨M,⟨⟨?_,?_,?_⟩,?_⟩,e,(h.zero ho e).2,fun _ => Iff.rfl⟩
  · intro x
    obtain ⟨z,t⟩ := h.total e x
    exact ⟨z,z,t,fun _ => Iff.rfl⟩
  · intro y
    obtain ⟨x,s⟩ := h.total a y
    obtain ⟨z,t⟩ := h.total e x
    have yz := four_assoc four ho h inv s (h.zero ho y).1 t
    exact ⟨x,z,t,fun w => (yz w).symm⟩
  · rintro k x y u v nk ⟨z,l,i⟩ ⟨w,t,j⟩
    have zi : Same Q k z u := fun a _ => i a
    have wj : Same Q k w v := fun a _ => j a
    exact ⟨fun s => link (flip zi) (link (h.compatible nk ident s l t) wj),
      fun s => four_cancel four ho h inv nk l t (link zi (link s (flip wj)))⟩
  · rintro x y ⟨_,s,i⟩
    exact link (h.compatible nf r ident (h.zero ho x).1 s) (fun w _ => i w)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Generation

/-! ## ReturnArithmeticGroup -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T U : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- Additive laws with an exact inverse in IntrinsicSum. Arbitrary probes
    may use different names for the output row of that inverse. -/
structure ag_laws (Q : X → X → Prop) (o : X) : Prop where
  origin : Origin Q o
  slides : Generation.Slides Q
  four : Four Q
  reversible : Seed.Reversible Q (IntrinsicSum Q)
  single : ∀ {x y z w}, IntrinsicSum Q x y z → IntrinsicSum Q x y w → SameRow Q z w
  assoc : ∀ {x y z a b u v}, IntrinsicSum Q x y a → IntrinsicSum Q y z b →
    IntrinsicSum Q a z u → IntrinsicSum Q x b v → SameRow Q u v
  comm : ∀ {x y u v}, IntrinsicSum Q x y u → IntrinsicSum Q y x v → SameRow Q u v
  cancel : ∀ {x y z u v}, IntrinsicSum Q x y u → IntrinsicSum Q x z v →
    SameRow Q u v → SameRow Q y z
  inverse : ∀ x, ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o
  slide : ∀ {x k}, ¬ Origin Q k → Same Q k o x → ∃ M, Slide Q k M ∧ M o x
  agreement : ∀ {T U : X → X → X → Prop} {x y z w},
    ProbeSum Q T → ProbeSum Q U → T x y z → U x y w → SameRow Q z w
  common_inverse : ∀ x, ∃ y, ∀ {T : X → X → X → Prop}, ProbeSum Q T →
    (∃ z, T x y z ∧ SameRow Q z o) ∧ (∃ z, T y x z ∧ SameRow Q z o)

theorem ag_rows (w : rw_marked Q e o f M D P)
    (xa : SameRow Q x a) (yb : SameRow Q y b) (zc : SameRow Q z c) :
    IntrinsicSum Q x y z ↔ IntrinsicSum Q a b c :=
  ir_carry_sum (dc_rows w.1) xa yb zc

theorem ag_group (w : rw_marked Q e o f M D P) (sl : Generation.Slides Q)
    (ff : Generation.Four Q) : ag_laws Q o := by
  have zero := ra_origin w
  have ho : ∃ v, Origin Q v := ⟨o,zero⟩
  have rev := Generation.intrinsic_reversible ho sl ff
  have both (x : X) : ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o := by
    obtain ⟨y,v⟩ := rev.onto x o
    obtain ⟨z,t⟩ := rev.total y x
    have row := four_comm ff zero rev.toProbeSum v t
    exact ⟨y,v,(ag_rows w am_refl am_refl row).mpr t⟩
  have read {T : X → X → X → Prop} {x y : X} (t : ProbeSum Q T)
      (v : IntrinsicSum Q x y o) : ∃ z, T x y z ∧ SameRow Q z o := by
    obtain ⟨z,g⟩ := t.total x y
    exact ⟨z,g,Generation.intrinsic_single ho ff ⟨_,t,g⟩ v⟩
  refine ⟨zero,sl,ff,rev,fun s t => Generation.intrinsic_single ho ff s t,
    fun a b u v => four_assoc ff zero rev.toProbeSum a b u v,
    fun s t => four_comm ff zero rev.toProbeSum s t,?_,both,?_,
    fun h g s t => Generation.sum_rows ho ff h g s t,?_⟩
  · intro x y z u v l r eq k
    have back (nk : ¬ Origin Q k) : Q y k ↔ Q z k :=
      rev.back nk l r (fun t _ => eq t) k (Or.inl rfl)
    exact ⟨fun h => (back (fun o => o y (w.1 _ _ h))).mp h,
      fun h => (back (fun o => o z (w.1 _ _ h))).mpr h⟩
  · intro x k nk s
    obtain ⟨_,u,_⟩ := both x
    exact four_slide ff zero u nk s
  intro x
  obtain ⟨y,u,v⟩ := both x
  exact ⟨y,fun t => ⟨read t u,read t v⟩⟩

theorem ag_classify (w : rw_marked Q e o f M D P) (x : X) :
    Origin Q x ∨ ∃ k, Q x k := by
  have decide := pmx_decide w.1 (ra_step w) w.2.2.2.1
  have d := w.2.2.2.2.1
  obtain ⟨a,xa⟩ := d.left x
  rcases decide x with ⟨k,_,h⟩|ex
  · exact .inr ⟨k,h⟩
  rcases decide a with ⟨b,_,h⟩|ea
  · obtain ⟨k,kb⟩ := d.right b
    exact .inr ⟨k,(d.edge xa kb).mpr h⟩
  have fx := sn_move_quiet d.flip w.2.2.2.2.2.1 xa ea
  have z := ra_origin w
  have same := ra_joint w x o ex fx (fun t _ => z t) (fun t _ => z t)
  exact .inl (fun t h => z t ((same t).mp h))

/-- A paired motion transports an admissible addition probe to another
    such probe. It need only preserve the zero row. -/
theorem ag_linear (w : rw_marked Q e o f M D P) (p : sc_pair Q H J)
    (xa : H x a) (yb : H y b) (zc : H z c) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q a b c := by
  have graph := sx_graph w.1 (ra_origin w) (pmx_live w.1 (ra_step w))
  have m := parallel_under graph.reverse (sc_link w.1 graph p).parallel
  obtain ⟨U,h,t⟩ := s
  let R := fun a b c => ∃ x y z, H x a ∧ H y b ∧ H z c ∧ U x y z
  refine ⟨R,⟨?_,?_,?_⟩,x,y,z,xa,yb,zc,t⟩
  · intro i j
    obtain ⟨u,ui⟩ := m.onto i
    obtain ⟨v,vj⟩ := m.onto j
    obtain ⟨l,uv⟩ := h.total u v
    obtain ⟨k,lk⟩ := m.total l
    exact ⟨k,u,v,l,ui,vj,lk,uv⟩
  · intro i hi j
    obtain ⟨u,ui⟩ := m.onto i
    obtain ⟨v,vj⟩ := m.onto j
    have pair := h.zero ((sc_origin p ui).mpr hi) v
    exact ⟨⟨u,v,v,ui,vj,vj,pair.1⟩,⟨v,u,v,vj,ui,vj,pair.2⟩⟩
  rintro k _ _ _ _ _ _ nk dx dy ⟨_,_,_,u,v,r,g⟩ ⟨_,_,_,u',v',r',g'⟩
  exact (m.compare nk r r').mp
    (h.compatible nk ((m.compare nk u u').mpr dx) ((m.compare nk v v').mpr dy) g g')

/-- Left multiplication distributes over the intrinsic sum on all rows,
    including when the multiplier is another name for zero. -/
theorem ag_distrib (w : rw_marked Q e o f M D P) (s : IntrinsicSum Q x y z)
    (xu : am_mul Q e o a x u) (yv : am_mul Q e o a y v) (zt : am_mul Q e o a z t) :
    IntrinsicSum Q u v t := by
  rcases xu with ⟨ao,uo⟩|⟨H,J,q,ea,xu⟩
  · have vo := am_congr w yv am_zero_left ao am_refl
    have to' := am_congr w zt am_zero_left ao am_refl
    obtain ⟨U,h,_⟩ := s
    exact (ag_rows w uo vo to').mpr ⟨U,h,(h.zero (ra_origin w) o).1⟩
  have p := am_exact w q
  obtain ⟨b,yb⟩ := p.1.1 y
  obtain ⟨c,zc⟩ := p.1.1 z
  have bv := am_congr w (am_of p ea yb) yv am_refl am_refl
  have ct := am_congr w (am_of p ea zc) zt am_refl am_refl
  exact (ag_rows w am_refl bv ct).mp (ag_linear w p xu yb zc s)

end

/-! ## ReturnArithmeticDist -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {A B P V : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- The forward reading law already implies alignment for any map fixing
    zero, even when surjectivity is unavailable. -/
theorem ad_aligned (w : rw_marked Q e o f M D P) (z : Origin Q o) (m :
    ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v)
    (oo : N o o) (xy : N x y) : Aligned Q x y := by
  have nf := af_live w
  obtain ⟨a,V,d,xa,ea⟩ := rs_turns w z x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nk : ¬ Origin Q k := fun zh => nf ((d.origin kf).mp zh)
  have kx := rr_quiet d.flip kf xa ((rs_line w z _).mpr ea)
  have ky : sx_quiet Q k y := by
    have se := m nk xy oo (fun t rt =>
      ⟨fun u => (kx t rt u).elim,fun u => (z t u).elim⟩)
    exact fun t rt yt => z t ((se t rt).mp yt)
  have eb := (rs_line w z _).mp (rr_quiet d kf yb ky)
  apply (ir_aligned d xa yb).mpr
  rcases rw_axes w.2.2.2.2.2.2.2 ea with r|⟨_,_,p,pa⟩
  · exact total_aligned_flip ⟨o,zero_axis z,r⟩
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

/-- A changed row cannot share a positive comparison with any
fixed row. No reflection is used here. -/
theorem ad_spread (w : rw_marked Q e o f M D P) (z : Origin Q o) (m :
    ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v) (oo : N o o)
    (xy : N x y) :
    SameRow Q x y ∨ ∀ a b, N a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,row⟩ := ad_aligned w z m oo xy
  rcases r with eq|miss
  · subst u
    exact .inl row
  right
  intro a b ab fixed
  right
  rintro ⟨t,ha,xt⟩
  have nt : ¬ Origin Q t := fun h => h x (w.1 _ _ xt)
  have sm := m nt ab xy (rb_shift_meet w.1 ha xt)
  exact miss ⟨t,xt,(row t).mpr ((sm t (.inl rfl)).mp ((fixed t).mp ha))⟩

/-- Fixing two marks suffices for a forward displacement to fix
every row. -/
theorem ad_rigid (w : rw_marked Q e o f M D P) (z : Origin Q o)
    (total : ∀ a, ∃ b, N a b) (m :
    ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v) (oo : N o o)
    (ee : N e e) (xy : N x y) : SameRow Q x y := by
  rcases ad_spread w z m oo xy with row|off
  · exact row
  have ex : Aligned Q e x := ⟨x,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  rcases rw_axes w.2.2.2.2.2.2.2 ex with r|⟨_,_,p,px⟩
  · intro k
    have test (nk : ¬ Origin Q k) := m nk oo xy (fun t _ => r t) k (.inl rfl)
    exact (r k).symm.trans ⟨fun h => (test (fun u => u o (w.1 _ _ h))).mp h,
      fun h => (test (fun u => u y (w.1 _ _ h))).mpr h⟩
  apply False.elim
  apply rw_outside w
  intro a
  obtain ⟨b,ab⟩ := total a
  rcases ad_spread w z m oo ab with fixed|sep
  · exact total_aligned_flip ((p.1.2.2 px a).mpr
      ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩)
  exact ⟨a,sep _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩

/-- Recover agreement of the missing summands from agreement of the
    other two columns, using only reversal with a fixed first summand. -/
theorem ad_back (g : ag_laws Q o) (nk : ¬ Origin Q k)
    (xu : IntrinsicSum Q x u a) (yv : IntrinsicSum Q y v b)
    (xy : Same Q k x y) (ab : Same Q k a b) : Same Q k u v := by
  obtain ⟨c,yu⟩ := g.reversible.total y u
  have ac := g.reversible.compatible nk xy (fun _ _ => Iff.rfl) xu yu
  exact g.reversible.back nk yu yv (fun i ri => (ac i ri).symm.trans (ab i ri))

/-- Any two total forward maps fixing zero agree on every row
    once they agree at the reference mark. Apply rigidity to the identity
    plus their difference. Neither map has to be onto. -/
theorem ad_agree (w : rw_marked Q e o f M D P) (g : ag_laws Q o)
    (ta : ∀ x, ∃ y, A x y) (tb : ∀ x, ∃ y, B x y)
    (fa : ∀ {k x y u v}, ¬ Origin Q k → A x u → A y v → Same Q k x y → Same Q k u v)
    (fb : ∀ {k x y u v}, ¬ Origin Q k → B x u → B y v → Same Q k x y → Same Q k u v)
    (ao : A o o) (bo : B o o) (ea : A e a) (eb : B e a)
    (xu : A x u) (xv : B x v) : SameRow Q u v := by
  let R := fun p q => ∃ i j r, A p i ∧ B p j ∧ IntrinsicSum Q i r j ∧ IntrinsicSum Q p r q
  have total (p : X) : ∃ q, R p q := by
    obtain ⟨i,pi⟩ := ta p
    obtain ⟨j,pj⟩ := tb p
    obtain ⟨r,ir⟩ := g.reversible.onto i j
    obtain ⟨q,pr⟩ := g.reversible.total p r
    exact ⟨q,i,j,r,pi,pj,ir,pr⟩
  have pass : ∀ {k x y u v}, ¬ Origin Q k → R x u → R y v → Same Q k x y → Same Q k u v := by
    rintro k p q s t nk ⟨i,j,r,pi,pj,ir,pr⟩ ⟨l,m,h,ql,qm,lh,qh⟩ pq
    exact g.reversible.compatible nk pq (ad_back g nk ir lh (fa nk pi ql pq) (fb nk pj qm pq)) pr qh
  have zz (p : X) := (g.reversible.zero g.origin p).2
  obtain ⟨r,ur⟩ := g.reversible.onto u v
  obtain ⟨t,xr⟩ := g.reversible.total x r
  have xt := ad_rigid w g.origin total pass ⟨o,o,o,ao,bo,zz o,zz o⟩
    ⟨a,a,o,ea,eb,zz a,zz e⟩ (show R x t from ⟨u,v,r,xu,xv,ur,xr⟩)
  have eq := g.cancel (zz x) xr xt
  exact g.single ((ag_rows w am_refl eq am_refl).mp (zz u)) ur

theorem ad_axis (w : rw_marked Q e o f M D P) (m : am_mul Q e o a x u) :
    Aligned Q e a := by
  rcases m with ⟨ao,_⟩|⟨_,_,p,ea,_⟩
  · exact am_along (am_null w) (am_rev ao)
  exact p.1.aligned ea

theorem ad_compare (w : rw_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (m : am_mul Q e o a x u) (n : am_mul Q e o a y v) (xy : Same Q k x y) :
    Same Q k u v := by
  rcases m with ⟨ao,uo⟩|⟨_,_,p,ea,xu⟩
  · have vo := (am_zero w n).mpr (.inl ao)
    exact fun t _ => (uo t).trans (vo t).symm
  have h := am_exact w p
  obtain ⟨z,yz⟩ := h.1.1 y
  have zv := am_congr w (am_of h ea yz) n am_refl am_refl
  have uz := (rs_pair w (ra_origin w) h).2.2 nk xu yz xy
  exact fun t rt => (uz t rt).trans (zv t)

/-- The pointwise sum of the two actions and the action of their sum
    preserve all parallel readings and agree at zero and the unit. The
    right argument ranges over the entire space. -/
theorem ad_right (w : rw_marked Q e o f M D P) (g : ag_laws Q o)
    (s : IntrinsicSum Q a b c) (ha : am_mul Q e o a x u) (hb : am_mul Q e o b x v)
    (hc : am_mul Q e o c x t) : IntrinsicSum Q u v t := by
  have aa := ad_axis w ha
  have ab := ad_axis w hb
  have ac := ad_axis w hc
  let A := fun p q => ∃ i j, am_mul Q e o a p i ∧ am_mul Q e o b p j ∧ IntrinsicSum Q i j q
  have ta (p : X) : ∃ q, A p q := by
    obtain ⟨i,ai,_⟩ := am_total w aa p
    obtain ⟨j,bj,_⟩ := am_total w ab p
    obtain ⟨q,ij⟩ := g.reversible.total i j
    exact ⟨q,i,j,ai,bj,ij⟩
  have tb (p : X) : ∃ q, am_mul Q e o c p q := by
    obtain ⟨q,m,_⟩ := am_total w ac p
    exact ⟨q,m⟩
  have fa : ∀ {k x y u v}, ¬ Origin Q k → A x u → A y v → Same Q k x y → Same Q k u v := by
    rintro k p q i j nk ⟨d,h,ad,bh,dh⟩ ⟨l,m,al,bm,lm⟩ pq
    exact g.reversible.compatible nk (ad_compare w nk ad al pq) (ad_compare w nk bh bm pq) dh lm
  obtain ⟨z,uv⟩ := g.reversible.total u v
  have zt := ad_agree w g ta tb fa (fun nk => ad_compare w nk)
    ⟨o,o,am_zero_right w aa,am_zero_right w ab,(g.reversible.zero g.origin o).1⟩
    (am_zero_right w ac) ⟨a,b,am_one_right w aa,am_one_right w ab,s⟩
    (am_one_right w ac) (show A x z from ⟨u,v,ha,hb,uv⟩) hc
  exact (ag_rows w am_refl am_refl zt).mp uv

/-- Scalar evaluation is equivalently evaluation of a total motion
    preserving parallel readings forward and fixing the origin. This
    includes zero and requires neither surjectivity nor a mate. -/
theorem ad_iff (w : rw_marked Q e o f M D P) (g : ag_laws Q o) :
    am_mul Q e o a x u ↔ ∃ N : X → X → Prop, (∀ y, ∃ v, N y v) ∧
      (∀ {k y z v t}, ¬ Origin Q k → N y v → N z t → Same Q k y z → Same Q k v t) ∧
      N o o ∧ N e a ∧ N x u := by
  have all (al : Aligned Q e a) (p : X) : ∃ q, am_mul Q e o a p q := by
    obtain ⟨q,m,_⟩ := am_total w al p
    exact ⟨q,m⟩
  constructor
  · intro m
    have al := ad_axis w m
    exact ⟨_,all al,fun nk => ad_compare w nk,am_zero_right w al,am_one_right w al,m⟩
  rintro ⟨N,total,pass,oo,ea,xu⟩
  have al := ad_aligned w g.origin pass oo ea
  obtain ⟨v,xv⟩ := all al x
  have vu := ad_agree w g (all al) total (fun nk => ad_compare w nk) pass
    (am_zero_right w al) oo (am_one_right w al) ea xv xu
  exact am_move w xv am_refl am_refl vu

end

/-! ## ReturnArithmeticNegation -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G H J P T V : X → X → Prop}
variable {n : X}

theorem an_group (w : rw_marked Q e o f M D P) : ag_laws Q o :=
  ag_group w (ra_slides w) (ra_four w)

theorem an_swap (w : rw_marked Q e o f M D P) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q y x z := by
  have g := an_group w
  obtain ⟨u,h⟩ := g.reversible.total y x
  exact (ag_rows w am_refl am_refl (g.comm s h)).mpr h

theorem an_unique (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q x y o) (t : IntrinsicSum Q x z o) : SameRow Q y z :=
  (an_group w).cancel s t am_refl

theorem an_axis (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    Aligned Q e n ∧ ¬ SameRow Q n o := by
  have g := an_group w
  have nf := af_live w
  have same : Same Q f e o := fun t rt =>
    ⟨fun h => (rs_back w g.origin t rt h).elim,fun h => (g.origin t h).elim⟩
  have on := g.reversible.back nf (g.reversible.zero g.origin e).2 en same
  exact ⟨(rs_line w g.origin _).mp (fun t rt h => g.origin t ((on t rt).mpr h)),
    fun r => am_one_live w (g.single (g.reversible.zero ((am_is_zero w).mpr r) e).2 en)⟩

/-- Multiplying by the additive inverse of the unit is intrinsic negation
    on the entire plane, including the empty row. -/
theorem an_left (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    am_mul Q e o n x y ↔ IntrinsicSum Q x y o := by
  have fwd {b : X} (m : am_mul Q e o n x b) :=
    ad_right w (an_group w) en am_one_left m am_zero_left
  refine ⟨fwd,?_⟩
  intro xy
  obtain ⟨u,p,_⟩ := am_total w (an_axis w en).1 x
  exact am_move w p am_refl am_refl (an_unique w (fwd p) xy)

theorem an_right (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ax : Aligned Q e x) : am_mul Q e o x n y ↔ IntrinsicSum Q x y o := by
  have fwd {b : X} (m : am_mul Q e o x n b) :=
    ag_distrib w en (am_one_right w ax) m (am_zero_right w ax)
  refine ⟨fwd,?_⟩
  intro xy
  obtain ⟨u,p,_⟩ := am_total w ax n
  exact am_move w p am_refl am_refl (an_unique w (fwd p) xy)

/-- A motion interchanging the mark with a different row fixes the sum
    of those two rows. Freeness forces that sum to be zero. -/
theorem an_order_two (w : rw_marked Q e o f M D P) (m : am_mul Q e o a a e) :
    SameRow Q e a ∨ IntrinsicSum Q e a o := by
  have g := an_group w
  obtain ⟨_,_,p,ea,ae⟩ := m.resolve_left (fun h => am_one_live w h.2)
  have h := am_exact w p
  obtain ⟨s,sum⟩ := g.reversible.total e a
  rcases ag_classify w s with zero|⟨k,sk⟩
  · exact .inr ((ag_rows w am_refl am_refl ((am_is_zero w).mp zero)).mp sum)
  obtain ⟨v,sv⟩ := h.1.1 s
  exact .inl (rt_free w h ea sv (fun r => g.origin k ((r k).mp sk))
    (g.comm sum (ag_linear w h ea ae sv sum)))

theorem an_contact (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    Q e e ∨ Q n e := by
  obtain ⟨k,ko⟩ := w.2.1.2.1 o
  obtain ⟨_,ke,_⟩ := rt_incoming w (ra_origin w) ko
  obtain ⟨H,J,i,j,h,ei,ik,kj,je,both,_⟩ := rt_cycle w ko
  rcases an_order_two w (am_of both ⟨i,ei,ik⟩ ⟨j,kj,je⟩) with r|t
  · exact .inl ((r e).mpr ke)
  exact .inr ((an_unique w en t e).mpr ke)

theorem an_nonisotropic (w : rw_marked Q e o f M D P) (xt : Q x t)
    (quiet : sx_quiet Q x x) : False := by
  have zero := ra_origin w
  obtain ⟨a,V,d,xa,ea⟩ := rs_turns w zero x
  have aa := rr_quiet d xa xa quiet
  have na : ¬ Origin Q a := fun h => (d.origin xa).mpr h t xt
  obtain ⟨H,J,p,m⟩ := rs_active w zero ea na
  have ae := oc_quiet w.1 (rb_shift_back p) m aa
  have ee := af_back w (pmx_live w.1 (ra_step w)) (oc_quiet w.1 (rb_shift_back p) m (af_back w (pmx_live w.1 (ra_step w)) ae))
  exact zero e (((pmx_contact w.1 (ra_step w) w.2.2.2.1).2 _ _ w.2.2.1).mpr ee)

theorem an_forbidden (w : rw_marked Q e o f M D P)
    (sum : IntrinsicSum Q a b x) (neg : IntrinsicSum Q a c o)
    (xc : Q x c) (xb : Q x b) : False := by
  have g := an_group w
  have same := rb_shift_meet w.1 (w.1 _ _ xb) (w.1 _ _ xc)
  have xo := g.reversible.compatible (fun h => h c xc) ident same sum neg
  exact an_nonisotropic w xc (fun t rt xt => g.origin t ((xo t rt).mp xt))

theorem an_pythagoras (w : rw_marked Q e o f M D P) (ax : Aligned Q e a)
    (s : IntrinsicSum Q a f x) : Same Q e x a ∧ Same Q f x f := by
  have g := an_group w
  have r := g.reversible
  have z := g.origin
  have l : Same Q e f o := fun t rt =>
    ⟨fun h => (w.2.2.2.1 t rt h).elim,fun h => (z t h).elim⟩
  have u : Same Q f a o := fun t rt =>
    ⟨fun h => ((rs_line w z _).mpr ax t rt h).elim,fun h => (z t h).elim⟩
  exact ⟨r.compatible (pmx_live w.1 (ra_step w)) ident l s (r.zero z a).2,
    r.compatible (af_live w) u ident s (r.zero z f).1⟩

theorem an_not_two (w : rw_marked Q e o f M D P) : ¬ IntrinsicSum Q e e o := by
  intro ee
  have loop := (an_contact w ee).elim id id
  have ff := (w.2.2.2.2.1.edge w.2.2.2.2.2.1 w.2.2.2.2.2.1).mpr loop
  obtain ⟨x,s⟩ := (an_group w).reversible.total e f
  have h := an_pythagoras w am_unit s
  exact an_forbidden w s ee ((h.1 e (.inl rfl)).mpr loop) ((h.2 f (.inl rfl)).mpr ff)

theorem an_distinct (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    ¬ SameRow Q e n :=
  fun r => an_not_two w ((ag_rows w am_refl r am_refl).mpr en)

theorem an_self (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    am_star Q e o n n := by
  have nn := (an_left w en).mpr (an_swap w en)
  obtain ⟨a,ra,s,_⟩ := am_star_total w (an_axis w en).1
  obtain ⟨t,aa,_⟩ := am_total w ra a
  have te := am_star_congr w (am_anti w s s nn aa) am_star_one am_refl
  have ea := an_order_two w (am_move w aa am_refl am_refl te)
  have no : ¬ SameRow Q e a := fun r =>
    an_distinct w en (am_star_congr w am_star_one (am_star_rev w s) r)
  exact am_star_move w s am_refl (an_unique w (ea.resolve_left no) en)

theorem an_map (w : rw_marked Q e o f M D P) : po_map Q o := by
  have g := an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  have line : LineMotion Q (po_neg Q o) := by
    refine ⟨fun x => (g.inverse x).imp fun _ h => h.1,
      fun x => (g.inverse x).imp fun _ h => h.2,?_⟩
    intro x y xy
    obtain ⟨_,_,p,_,h⟩ := ((an_left w en).mpr xy).resolve_left
      (fun c => (an_axis w en).2 c.1)
    exact p.1.2.2 h
  refine ⟨⟨line,line,?_⟩,fun xy => an_swap w xy⟩
  intro x y a b xa yb
  exact (am_adjoint w (an_self w en) ((an_left w en).mpr xa)
    ((an_left w en).mpr (an_swap w yb))).symm

theorem an_fixed (w : rw_marked Q e o f M D P) (xy : IntrinsicSum Q x y o) :
    SameRow Q x y ↔ SameRow Q x o := by
  have p := (an_map w).1
  obtain ⟨n,en⟩ := p.1.1 e
  constructor
  · intro row
    rcases ag_classify w x with h|⟨k,h⟩
    · exact (am_is_zero w).mp h
    exact (an_distinct w en (rt_free w p en xy
      (fun s => ra_origin w k ((s k).mp h)) row)).elim
  exact fun r => am_trans r (am_rev ((am_fixed_zero w p xy).mp r))

/-- The negative is intrinsic under all bridges, even if the chosen
    representative of zero moves to another name. -/
theorem an_center (w : rw_marked Q e o f M D P) : mg_center Q (po_neg Q o) := by
  have p := (an_map w).1
  refine ⟨p.1.1,fun xu yv => (p.2.2 xu yv).mp,?_⟩
  intro T d x u v a b xu xv ua vb
  obtain ⟨c,oc⟩ := d.left o
  have co := (am_is_zero w).mp ((d.origin oc).mp (ra_origin w))
  exact an_unique w ((ag_rows w am_refl am_refl co).mp
    ((ir_carry_sum d xv ua oc).mp xu)) vb

theorem an_opposite (w : rw_marked Q e o f M D P)
    (xy : IntrinsicSum Q x y o) : mg_opposite Q x y := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  exact ⟨_,an_center w,⟨e,n,en,an_distinct w en⟩,xy⟩

theorem an_bridge (w : rw_marked Q e o f M D P) (d : Bridge Q Q G)
    (xy : IntrinsicSum Q x y o) (xa : G x a) (yb : G y b) : IntrinsicSum Q a b o := by
  obtain ⟨c,oc⟩ := d.left o
  have co := (am_is_zero w).mp ((d.origin oc).mp (ra_origin w))
  exact (ag_rows w am_refl am_refl co).mp ((ir_carry_sum d xa yb oc).mp xy)

theorem an_square_inverse (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (ij : IntrinsicSum Q i j o) : am_mul Q e o i j e := by
  have ax := ad_axis w ii
  have m := (an_right w en ax).mpr ij
  obtain ⟨t,it,_⟩ := am_total w ax j
  have row := am_congr w (am_compose w ii m it)
    ((an_left w en).mpr (an_swap w en)) am_refl am_refl
  exact am_move w it am_refl am_refl row

/-- A self-adjoint square root of negative one would give a nonzero
    vector with empty self-projection. Each sign of incidence gives
    this contradiction using the same perpendicular frame. -/
theorem an_no_real_root (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ii : am_mul Q e o i i n) : ¬ am_star Q e o i i := by
  intro self
  have g := an_group w
  have ax := ad_axis w ii
  have ie := am_one_right w ax
  obtain ⟨x,s⟩ := g.reversible.total i f
  have read := an_pythagoras w ax s
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  rcases an_contact w en with loop|hit
  · obtain ⟨j,ij,_⟩ := g.inverse i
    have je := an_square_inverse w en ii ij
    have qij := (am_adjoint w self ie je).mpr loop
    have ej := am_closed w ((an_left w en).mpr ij) ax
    have xj := ((af_change w (pmx_live w.1 (ra_step w)) (fun h => h i (w.1 _ _ qij))
      ej x i).mpr read.1 j (.inl rfl)).mpr qij
    exact an_forbidden w s ij xj ((read.2 f (.inl rfl)).mpr ((d.edge fe fe).mpr loop))
  have qii := (am_adjoint w self ii ie).mp hit
  obtain ⟨b,bn⟩ := d.right n
  have fb := an_bridge w d.flip en fe bn
  have qfb := (d.edge fe bn).mpr (w.1 _ _ hit)
  have al := (an_map w).1.1.aligned fb
  have xb := ((af_change w (af_live w) (fun h => h f (w.1 _ _ qfb)) al x f).mpr read.2 b
    (.inl rfl)).mpr qfb
  have xi := ((af_change w (pmx_live w.1 (ra_step w)) (fun h => h i qii) ax x i).mpr
    read.1 i (.inl rfl)).mpr qii
  exact an_forbidden w (an_swap w s) fb xb xi

theorem an_sum_axis (w : rw_marked Q e o f M D P) (ai : Aligned Q e i) (aj : Aligned Q e j)
    (s : IntrinsicSum Q i j a) : Aligned Q e a := by
  have g := an_group w
  have low {b} (ab : Aligned Q e b) : Same Q f b o := fun t rt =>
    ⟨fun h => ((rs_line w g.origin _).mpr ab t rt h).elim,fun h => (g.origin t h).elim⟩
  have ao := g.reversible.compatible (af_live w) (low ai) (low aj) s (g.reversible.zero g.origin o).1
  exact (rs_line w g.origin _).mp (fun t rt h => g.origin t ((ao t rt).mp h))

theorem an_skew (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ii : am_mul Q e o i i n) (s : am_star Q e o i j) : IntrinsicSum Q i j o := by
  have ai := ad_axis w ii
  have aj := am_star_axis w (am_star_rev w s)
  obtain ⟨t,jt,_⟩ := am_total w aj j
  have row := am_star_congr w (am_anti w s s ii jt) (an_self w en) am_refl
  have jj := am_move w jt am_refl am_refl row
  obtain ⟨u,ij,_⟩ := am_total w ai j
  obtain ⟨v,ji,_⟩ := am_total w aj i
  have ni := fun (f : SameRow Q i o) => (an_axis w en).2 ((am_zero w ii).mpr (.inl f))
  obtain ⟨H,J,p,ei,je⟩ := s.resolve_left (fun h => ni h.1)
  have uv := az_normal_mul w (am_exact w p) ei je ij ji
  have g := an_group w
  obtain ⟨a,add⟩ := g.reversible.total i j
  have ax := an_sum_axis w ai aj add
  rcases ag_classify w a with za|⟨k,ak⟩
  · exact (ag_rows w am_refl am_refl ((am_is_zero w).mp za)).mp add
  obtain ⟨b,ab,_⟩ := am_total w ax i
  obtain ⟨c,ac,_⟩ := am_total w ax j
  have bsum := ad_right w g add ii ji ab
  have csum := ad_right w g add ij jj ac
  have bc := g.comm bsum ((ag_rows w uv am_refl am_refl).mp csum)
  have same := (am_cancel w (fun r => g.origin k ((r k).mp ak)) ab ac).mpr bc
  exact (an_no_real_root w en ii (am_star_move w s am_refl (am_rev same))).elim

/-- The adjoint and inverse of every square root of negative one agree.
    Its action on all rows therefore preserves contacts simultaneously. -/
theorem an_simultaneous (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (s : am_star Q e o i j) :
    sc_pair Q (am_mul Q e o i) (am_mul Q e o i) := by
  have ai := ad_axis w ii
  have aj := am_star_axis w (am_star_rev w s)
  have nz : ¬ SameRow Q i o :=
    fun r => (an_axis w en).2 ((am_zero w ii).mpr (.inl r))
  have ji := am_reverse w (an_square_inverse w en ii (an_skew w en ii s))
  have line : LineMotion Q (am_mul Q e o i) := by
    refine ⟨?_,?_,?_⟩
    · intro x
      obtain ⟨y,xy,_⟩ := am_total w ai x
      exact ⟨y,xy⟩
    · intro y
      obtain ⟨_,_,p,ei⟩ := (ra_axis w ai).resolve_left nz
      obtain ⟨x,xy⟩ := p.1.2.1 y
      exact ⟨x,am_of p ei xy⟩
    intro x y xy
    obtain ⟨_,_,p,_,u⟩ := xy.resolve_left (fun z => nz z.1)
    exact p.1.2.2 u
  refine ⟨line,line,?_⟩
  intro x y u v xu yv
  obtain ⟨t,vt,_⟩ := am_total w aj v
  have ty := am_congr w (am_compose w ji yv vt) am_one_left am_refl am_refl
  exact (am_adjoint w s xu (am_move w vt am_refl am_refl ty)).symm

theorem an_twice (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (xy : am_mul Q e o i x y) (yz : am_mul Q e o i y z) : IntrinsicSum Q x z o :=
  (an_left w en).mp (am_compose w ii xy yz)

theorem an_exact (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (xy : am_mul Q e o i x y) (yu : am_mul Q e o i y u)
    (uv : am_mul Q e o i u v) (vz : am_mul Q e o i v z) :
    SameRow Q x z ∧ (¬ SameRow Q x o →
      ¬ SameRow Q x y ∧ ¬ SameRow Q x u ∧ ¬ SameRow Q x v) := by
  have xu := an_twice w en ii xy yu
  have uz := an_twice w en ii uv vz
  have xz := an_unique w (an_swap w xu) uz
  refine ⟨xz,?_⟩
  intro nx
  have no : ¬ SameRow Q x u := fun r => nx ((an_fixed w xu).mp r)
  have first : ¬ SameRow Q x y :=
    fun r => no (am_trans r (am_congr w xy yu am_refl r))
  exact ⟨first,no,fun r => first (am_trans xz (am_rev (am_congr w xy vz am_refl r)))⟩

/-- The quarter turn obtained from the repeated path acts simultaneously
    on the whole table and has exact order four on every live row. -/
theorem an_quarter (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    ∃ i j,
      let H := am_mul Q e o i
      sc_pair Q H H ∧ H e i ∧ H i n ∧ H n j ∧ H j e ∧
      ¬ SameRow Q e n ∧ ¬ SameRow Q i j ∧
      am_star Q e o i j ∧ IntrinsicSum Q i j o ∧ mg_opposite Q i j ∧
      ls_inverse Q e i j ∧ am_mul Q e o j i e ∧
      (∀ x y u, H x y → H y u → IntrinsicSum Q x u o) ∧
      ∀ x y u v z, H x y → H y u → H u v → H v z →
        SameRow Q x z ∧ (¬ SameRow Q x o →
          ¬ SameRow Q x y ∧ ¬ SameRow Q x u ∧ ¬ SameRow Q x v) := by
  obtain ⟨ax,nz⟩ := an_axis w en
  obtain ⟨H,J,i,_,_,m,ei,hin,_⟩ := (w.2.2.2.2.2.2.2.2 n ax).resolve_left nz
  have p := am_exact w m
  have ii := am_of (o := o) p ei hin
  obtain ⟨j,je⟩ := p.2.1.2.1 e
  have s : am_star Q e o i j := .inr ⟨H,J,m,ei,je⟩
  have ij := an_skew w en ii s
  have mje := an_square_inverse w en ii ij
  exact ⟨i,j,an_simultaneous w en ii s,am_of p ei ei,ii,
    (an_right w en (p.1.aligned ei)).mpr ij,mje,an_distinct w en,
    fun r => rw_excluded w p ei ((an_fixed w ij).mp r),s,ij,an_opposite w ij,
    (am_inverse_iff w).mpr mje,am_reverse w mje,
    fun _ _ _ => an_twice w en ii,fun _ _ _ _ _ => an_exact w en ii⟩

/-- The column reversal and the original incidence have opposite
    readings at the mark, the same sum and exactly the same symmetries. -/
theorem an_flip (w : rw_marked Q e o f M D P) :
    (po_flip Q o e e ↔ ¬ Q e e) ∧
    Equivalent (po_flip (po_flip Q o) o) Q ∧
    (∀ x y z, IntrinsicSum (po_flip Q o) x y z ↔ IntrinsicSum Q x y z) ∧
    ∀ G, Bridge (po_flip Q o) (po_flip Q o) G ↔ Bridge Q Q G := by
  have p := an_map w
  have read {x y z : X} (yz : po_neg Q o y z) : po_flip Q o x y ↔ Q x z :=
    rb_hit w.1 p.1 yz x
  have sum (x y z : X) : IntrinsicSum (po_flip Q o) x y z ↔ IntrinsicSum Q x y z :=
    mi_sum w.1 p.1
  refine ⟨?_,?_,sum,?_⟩
  · obtain ⟨n,en⟩ := p.1.1.1 e
    apply (read en).trans
    exact ⟨fun hit loop => an_distinct w en (rw_touch w.2.2.2.2.2.2.2 am_unit
      (an_axis w en).1 loop (w.1 _ _ hit)),fun off => w.1 _ _ ((an_contact w en).resolve_left off)⟩
  · intro x y
    constructor
    · rintro ⟨z,yz,xz⟩
      exact (read (p.2 ((sum y z o).mp yz))).mp xz
    intro xy
    obtain ⟨z,yz⟩ := p.1.1.1 y
    exact ⟨z,(sum y z o).mpr yz,(read (p.2 yz)).mpr xy⟩
  intro G
  constructor
  · intro d
    obtain ⟨a,oa⟩ := d.left o
    have za : Origin Q a := (mi_origin p.1).mp ((d.origin oa).mp ((mi_origin p.1).mpr (ra_origin w)))
    refine ⟨d.left,d.right,?_⟩
    intro x y u v xu yv
    obtain ⟨z,yz⟩ := p.1.1.1 y
    obtain ⟨t,zt⟩ := d.left z
    have vt := (sum v t a).mp ((ir_carry_sum d yv zt oa).mp ((sum _ _ _).mpr yz))
    have neg := (ag_rows w am_refl am_refl ((am_is_zero w).mp za)).mp vt
    exact (read (p.2 yz)).symm.trans ((d.edge xu zt).trans (read (p.2 neg)))
  intro d
  refine ⟨d.left,d.right,?_⟩
  intro x y u v xu yv
  obtain ⟨z,yz⟩ := p.1.1.1 y
  obtain ⟨t,zt⟩ := d.left z
  exact (read yz).trans ((d.edge xu zt).trans (read (an_bridge w d yz yv zt)).symm)

end

/-! ## RowStep -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P : X → X → Prop}

/-- If the initial point and its translate give the same reading along
    a live direction, the displacement is silent there. -/
theorem rsp_offset (w : rw_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (s : Same Q k x u) (d : IntrinsicSum Q x b u) : sx_quiet Q k b := by
  have plus := (an_group w).reversible
  have z := ra_origin w
  have quiet := plus.back nk (plus.zero z x).2 d s
  exact fun t rt h => z t ((quiet t rt).mpr h)

/-- A scalar action takes a silent input to a silent output. For a
    nonzero action, use the reverse partner on each test point. -/
theorem rsp_quiet (w : rw_marked Q e o f M D P) (q : sx_quiet Q k y)
    (m : am_mul Q e o a y b) : sx_quiet Q k b := by
  intro t rt bt
  rcases m with ⟨_,bo⟩|⟨H,J,p,_,yb⟩
  · exact ra_origin w t ((bo t).mp bt)
  have pair := am_exact w p
  obtain ⟨i,it⟩ := pair.2.1.2.1 t
  obtain ⟨v,rv,vi⟩ := (pair.2.1.2.2 it k).mpr (rw_align rt)
  exact q v rv ((rw_column w.1 vi).mpr ((pair.2.2 yb it).mpr bt))

/-- A given displacement in an elementary step is a scalar multiple of
    its stationary argument. A live perpendicular direction suffices
    when the stationary argument and displacement are both live. -/
theorem rsp_displacement (w : rw_marked Q e o f M D P)
    (s : ev_step Q x y u) (d : IntrinsicSum Q x b u) : ∃ a, am_mul Q e o a y b := by
  have z := ra_origin w
  have zero (bo : SameRow Q b o) : ∃ a, am_mul Q e o a y b :=
    ⟨o,.inl ⟨am_refl,bo⟩⟩
  rcases ag_classify w y with hy|⟨i,yi⟩
  · have xu : SameRow Q x u :=
      fun k => s k (fun t _ => hy t) k (.inl rfl)
    exact zero ((an_group w).cancel d (((an_group w).reversible.zero z x).2) (am_rev xu))
  rcases ag_classify w b with hb|⟨j,bj⟩
  · exact zero (fun t => ⟨fun h => (hb t h).elim,fun h => (z t h).elim⟩)
  have ny : ¬ Origin Q y := fun h => h i yi
  obtain ⟨k,nk,ky⟩ := rsl_perp w y
  have kb := rsp_offset w nk (s k ky) d
  obtain ⟨H,J,p,yb⟩ := af_orbit w ny (fun h => h j bj) (af_shorten w ny nk ky kb)
  obtain ⟨a,ea⟩ := p.1.1 e
  exact ⟨a,am_of p ea yb⟩

theorem rsp_observe (w : rw_marked Q e o f M D P)
    (m : am_mul Q e o a y b) (d : IntrinsicSum Q x b u) : ev_step Q x y u := by
  intro k q
  have kb := rsp_quiet w q m
  have plus := (an_group w).reversible
  rcases ag_classify w k with hk|⟨i,ki⟩
  · have hb : Origin Q b := fun t => kb t (.inr (fun ⟨v,kv,_⟩ => hk v kv))
    have xu := (an_group w).single (plus.zero hb x).2 d
    exact fun t _ => xu t
  have z := ra_origin w
  have low : Same Q k o b := fun t rt =>
    ⟨fun h => (z t h).elim,fun h => (kb t rt h).elim⟩
  exact plus.compatible (fun h => h i ki) (fun _ _ => Iff.rfl) low (plus.zero z x).2 d

/-- The original contact test for an elementary change of a pair is
    exactly a shear of the first point along the second, on rows. -/
theorem rsp_iff (w : rw_marked Q e o f M D P) :
    ev_step Q x y u ↔ ∃ a b, am_mul Q e o a y b ∧ IntrinsicSum Q x b u := by
  constructor
  · intro s
    obtain ⟨b,d⟩ := (an_group w).reversible.onto x u
    obtain ⟨a,m⟩ := rsp_displacement w s d
    exact ⟨a,b,m,d⟩
  rintro ⟨a,b,m,d⟩
  exact rsp_observe w m d

end

/-! ## ReturnArithmeticCommutative -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T : X → X → Prop}
variable {p q r s n : X}

theorem az_rotate (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b x) (bc : IntrinsicSum Q b c y)
    (xc : IntrinsicSum Q x c z) : IntrinsicSum Q a y z := by
  have g := an_group w
  obtain ⟨u,au⟩ := g.reversible.total a y
  exact (ag_rows w am_refl am_refl (g.assoc ab bc xc au)).mpr au

/-- For the four terms of a product of sums, group the two off-diagonal
    entries together while keeping the same representative of the total. -/
theorem az_expand (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b c) (xy : IntrinsicSum Q x y z) (cz : am_mul Q e o c z t)
    (ax : am_mul Q e o a x i) (ay : am_mul Q e o a y p)
    (bx : am_mul Q e o b x s) (by' : am_mul Q e o b y j)
    (ps : IntrinsicSum Q p s r) (ir : IntrinsicSum Q i r u) : IntrinsicSum Q u j t := by
  have g := an_group w
  obtain ⟨v,az,_⟩ := am_total w (ad_axis w ax) z
  obtain ⟨l,bz,_⟩ := am_total w (ad_axis w bx) z
  have ip := ag_distrib w xy ax ay az
  have sj := ag_distrib w xy bx by' bz
  have vl := ad_right w g ab az bz cz
  obtain ⟨m,vs⟩ := g.reversible.total v s
  obtain ⟨n,mj⟩ := g.reversible.total m j
  exact (ag_rows w (g.assoc ip ps vs ir) am_refl (g.assoc vs sj mj vl)).mp mj

theorem az_norm (w : rw_marked Q e o f M D P)
    (star : am_star Q e o a b) (ab : am_mul Q e o a b c) : am_mul Q e o b a c := by
  obtain ⟨d,ba,_⟩ := am_total w (am_star_axis w (am_star_rev w star)) a
  apply am_move w ba am_refl am_refl
  rcases star with ⟨ao,bo⟩|⟨H,J,h,ea,be⟩
  · exact am_trans ((am_zero w ba).mpr (.inl bo)) (am_rev ((am_zero w ab).mpr (.inl ao)))
  exact am_rev (az_normal_mul w (am_exact w h) ea be ab ba)

theorem az_exchange (w : rw_marked Q e o f M D P)
    (ia : am_mul Q e o i a x) (ai : am_mul Q e o a i x)
    (ab : am_mul Q e o a b c) (ib : am_mul Q e o i b y) (ic : am_mul Q e o i c z) :
    am_mul Q e o a y z := by
  obtain ⟨u,ay,_⟩ := am_total w (ad_axis w ab) y
  exact am_move w ay am_refl am_refl
    (am_congr w (am_compose w ai ib ay) (am_compose w ia ab ic) am_refl am_refl)

/-- Expand normality of a sum and cancel the common diagonal terms. -/
theorem az_mixed (w : rw_marked Q e o f M D P)
    (add : ∀ {a b c x y z}, am_star Q e o a x → am_star Q e o b y →
      IntrinsicSum Q a b c → IntrinsicSum Q x y z → am_star Q e o c z)
    (sa : am_star Q e o a x) (sb : am_star Q e o b y)
    (ay : am_mul Q e o a y p) (ya : am_mul Q e o y a q)
    (xb : am_mul Q e o x b r) (bx : am_mul Q e o b x s)
    (ps : IntrinsicSum Q p s t) : IntrinsicSum Q q r t := by
  have g := an_group w
  obtain ⟨c,ab⟩ := g.reversible.total a b
  obtain ⟨z,xy⟩ := g.reversible.total x y
  have sc := add sa sb ab xy
  obtain ⟨l,cz,_⟩ := am_total w (am_star_axis w sc) z
  obtain ⟨i,ax,_⟩ := am_total w (am_star_axis w sa) x
  obtain ⟨j,by',_⟩ := am_total w (am_star_axis w sb) y
  obtain ⟨n,qr⟩ := g.reversible.total q r
  obtain ⟨u,it⟩ := g.reversible.total i t
  obtain ⟨v,iv⟩ := g.reversible.total i n
  have uj := az_expand w ab xy cz ax ay bx by' ps it
  have vj := az_expand w xy ab (az_norm w sc cz) (az_norm w sa ax) xb ya
    (az_norm w sb by') (an_swap w qr) iv
  have uv := g.cancel (an_swap w uj) (an_swap w vj) am_refl
  exact (ag_rows w am_refl am_refl (g.cancel it iv uv)).mpr qr

/-- A difference d with q+d=p also satisfies s+d=r when p+s=q+r. -/
theorem az_difference (w : rw_marked Q e o f M D P)
    (ps : IntrinsicSum Q p s t) (qr : IntrinsicSum Q q r t)
    (qd : IntrinsicSum Q q d p) : IntrinsicSum Q s d r := by
  have g := an_group w
  obtain ⟨x,ds⟩ := g.reversible.total d s
  have qx := az_rotate w qd ds ps
  exact (ag_rows w am_refl am_refl (g.cancel qx qr am_refl)).mp (an_swap w ds)

theorem az_diff_axis (w : rw_marked Q e o f M D P)
    (aq : Aligned Q e q) (ap : Aligned Q e p) (qd : IntrinsicSum Q q d p) :
    Aligned Q e d := by
  have g := an_group w
  have qp : Same Q f q p := fun t rt =>
    ⟨fun h => ((rs_line w g.origin _).mpr aq t rt h).elim,
      fun h => ((rs_line w g.origin _).mpr ap t rt h).elim⟩
  have od := g.reversible.back (af_live w) (g.reversible.zero g.origin q).2 qd qp
  exact (rs_line w g.origin _).mp (fun t rt h => g.origin t ((od t rt).mpr h))

/-- Replace a by i·a and its adjoint by j·a*, where i and j are
    the two central phase readings. The two cross terms now carry
    different scalar coefficients. -/
theorem az_scaled (w : rw_marked Q e o f M D P)
    (add : ∀ {a b c x y z}, am_star Q e o a x → am_star Q e o b y →
      IntrinsicSum Q a b c → IntrinsicSum Q x y z → am_star Q e o c z)
    (h : sc_pair Q P T) (ei : P e i) (je : T j e)
    (sa : am_star Q e o a x) (sb : am_star Q e o b y)
    (ay : am_mul Q e o a y p) (ya : am_mul Q e o y a q)
    (xb : am_mul Q e o x b r) (bx : am_mul Q e o b x s)
    (ip : am_mul Q e o i p u) (iq : am_mul Q e o i q v)
    (jr : am_mul Q e o j r k) (js : am_mul Q e o j s l)
    (ul : IntrinsicSum Q u l t) : IntrinsicSum Q v k t := by
  have star : am_star Q e o i j := .inr ⟨_,_,pmv_of h,ei,je⟩
  have ri := ad_axis w ip
  have rj := ad_axis w jr
  obtain ⟨c,ia,_⟩ := am_total w ri a
  obtain ⟨z,jx,_⟩ := am_total w rj x
  obtain ⟨z',xj',_⟩ := am_total w (ad_axis w xb) j
  have xj := am_move w xj' am_refl am_refl (am_rev (az_other_centre w h je jx xj'))
  have sc := am_anti w star sa ia xj
  obtain ⟨m,iy,_⟩ := am_total w ri y
  obtain ⟨m',yi',_⟩ := am_total w (ad_axis w ya) i
  have yi := am_move w yi' am_refl am_refl (am_rev (az_centre w ei iy yi'))
  obtain ⟨n,jb,_⟩ := am_total w rj b
  obtain ⟨n',bj',_⟩ := am_total w (ad_axis w bx) j
  have bj := am_move w bj' am_refl am_refl (am_rev (az_other_centre w h je jb bj'))
  exact az_mixed w add sc sb (am_compose w ia ay ip) (az_exchange w iy yi ya ia iq)
    (am_compose w jx xb jr) (az_exchange w jb bj bx jx js) ul

/-- Both cyclic tests force commutativity on the scalar axis. The
    commutator has the same product with both phase readings, so the
    separation theorem forces it to be the zero row. -/
theorem az_commute (w : rw_marked Q e o f M D P)
    (add : ∀ {a b c x y z}, am_star Q e o a x → am_star Q e o b y →
      IntrinsicSum Q a b c → IntrinsicSum Q x y z → am_star Q e o c z)
    (ab : am_mul Q e o a b c) (ba : am_mul Q e o b a d) : SameRow Q c d := by
  have g := an_group w
  have aa := ad_axis w ab
  have bb := ad_axis w ba
  obtain ⟨x,ax,sa,_⟩ := am_star_total w aa
  obtain ⟨y,ay,_,sy,_⟩ := am_star_total w bb
  obtain ⟨r,xy,_⟩ := am_total w ax y
  obtain ⟨s,yx,_⟩ := am_total w ay x
  obtain ⟨m,cs⟩ := g.reversible.total c s
  have dr := az_mixed w add sa sy ab ba xy yx cs
  obtain ⟨n,dn⟩ := g.reversible.onto d c
  have sn := az_difference w cs dr dn
  have an := az_diff_axis w (am_closed w ba aa) (am_closed w ab bb) dn
  obtain ⟨T,i,j,p,ei,je,ne⟩ := w.2.2.2.2.2.2.2.1
  have h := am_exact w p
  have ai := h.1.aligned ei
  have aj := (rb_shift_back (sc_swap w.1 h)).1.aligned je
  obtain ⟨u,ic,_⟩ := am_total w ai c
  obtain ⟨v,id',_⟩ := am_total w ai d
  obtain ⟨k,jr,_⟩ := am_total w aj r
  obtain ⟨l,js,_⟩ := am_total w aj s
  obtain ⟨t,ul⟩ := g.reversible.total u l
  have vk := az_scaled w add h ei je sa sy ab ba xy yx ic id' jr js ul
  obtain ⟨b',ib,_⟩ := am_total w ai n
  obtain ⟨c',jc,_⟩ := am_total w aj n
  have lb := az_difference w ul vk (ag_distrib w dn id' ib ic)
  have lc := ag_distrib w sn js jc jr
  have zero := (az_separate w h ei je ne an ib jc).mp (g.cancel lb lc am_refl)
  exact g.single ((ag_rows w am_refl zero am_refl).mp dn) (g.reversible.zero g.origin d).2

/-- At any input, including one off the scalar axis, the two orders
    of scalar action give the same row. -/
theorem az_actions (w : rw_marked Q e o f M D P)
    (add : ∀ {a b c x y z}, am_star Q e o a x → am_star Q e o b y →
      IntrinsicSum Q a b c → IntrinsicSum Q x y z → am_star Q e o c z)
    (ax : am_mul Q e o a x y) (by' : am_mul Q e o b y u)
    (bx : am_mul Q e o b x z) (az : am_mul Q e o a z v) : SameRow Q u v := by
  obtain ⟨c,ab,_⟩ := am_total w (ad_axis w ax) b
  obtain ⟨d,ba,_⟩ := am_total w (ad_axis w bx) a
  exact am_congr w (am_compose w ba ax by') (am_compose w ab bx az)
    (az_commute w add ba ab) am_refl

end

/-! ## ReturnArithmeticRotate -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h i j k l x y z w u v : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

theorem ar_sym (w : rw_marked Q e o f M D P) : Q x y ↔ Q y x :=
  ⟨w.1 _ _,w.1 _ _⟩

theorem ar_roll (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b x) (ba : am_mul Q e o b a y) (xe : Q x e) : Q y e := by
  have ra := ad_axis w ab
  have rb := ad_axis w ba
  have rx := am_closed w ab rb
  have na : ¬ SameRow Q a o := fun z =>
    (am_is_zero w).mpr ((am_zero w ab).mpr (.inl z)) _ xe
  obtain ⟨v,aa,_⟩ := am_total w ra y
  have xa := am_compose w ab ba aa
  have ax : am_mul Q e o a x v := by
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    rcases an_contact w en with ee|ne
    · have ex := rw_touch w.2.2.2.2.2.2.2 am_unit rx ee xe
      have av := am_congr w am_one_left xa ex am_refl
      exact am_move w (am_one_right w ra) am_refl ex av
    have nx := rw_touch w.2.2.2.2.2.2.2 (an_axis w en).1 rx ne xe
    have nv := am_move w xa (am_rev nx) am_refl am_refl
    exact am_move w ((an_right w en ra).mpr ((an_left w en).mp nv)) am_refl nx am_refl
  exact ((am_cancel w na aa ax).mpr am_refl e).mpr xe

theorem ar_rotate (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b x) (ba : am_mul Q e o b a y) : Q x e ↔ Q y e :=
  ⟨ar_roll w ab ba,ar_roll w ba ab⟩

theorem ar_right (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a b) (xa : am_mul Q e o x a u) (yb : am_mul Q e o y b v) :
    Q u y ↔ Q x v := by
  have ry := ad_axis w yb
  obtain ⟨h,rh,sh,_⟩ := am_star_total w ry
  obtain ⟨i,hu,_⟩ := am_total w rh u
  obtain ⟨j,hx,_⟩ := am_total w rh x
  obtain ⟨k,aj,_⟩ := am_total w (am_star_axis w sa) j
  obtain ⟨l,ah,_⟩ := am_total w (am_star_axis w sa) h
  have vx := am_anti w sh (am_star_rev w sa) yb ah
  obtain ⟨r,lx,_⟩ := am_total w (am_star_axis w (am_star_rev w vx)) x
  have e1 := am_compose w hx xa hu
  have e2 := am_compose w ah hx aj
  have equal := am_congr w e2 lx am_refl am_refl
  exact ((am_character w rh).mp (am_star_rev w sh) u i hu).symm.trans
    ((ar_rotate w e1 aj).trans ((equal e).trans
      ((am_character w (am_star_axis w (am_star_rev w vx))).mp (am_star_rev w vx) x r lx)))

end

/-! ## ReturnArithmeticVertical -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i k m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P : X → X → Prop}

/-- The commutation square at the reference mark gives a second paired
    motion fixing the same image there. Faithfulness extends the square
    to every row. -/
theorem av_root (w : rw_marked Q e o f M D P) (p : sc_pair Q H J)
    (ei : H e i) (eu : D e u) (iv : D i v) (uv : H u v)
    (xy : H x y) (xa : D x a) (yb : D y b) : am_mul Q e o i a b := by
  have d := w.2.2.2.2.1
  obtain ⟨r,ar⟩ := p.1.1 a
  obtain ⟨s,sr⟩ := d.right r
  have q := ir_pair d.flip p
  have ei' : ir_push (fun a b => D b a) H e i := ⟨u,v,eu,iv,uv⟩
  have xs : ir_push (fun a b => D b a) H x s := ⟨a,r,xa,sr,ar⟩
  have ys := (rw_faithful w p q ei ei' am_refl).1 _ _ _ _ xy xs am_refl
  exact am_move w (am_of p ei ar) am_refl am_refl ((ir_push_row d sr yb).mp (am_rev ys))

/-- The transverse turn respects each scalar action. A nonzero action
    factors into two copies of the action in the tested square. -/
theorem av_linear (w : rw_marked Q e o f M D P) (m : am_mul Q e o a x y)
    (xb : D x b) (yc : D y c) : am_mul Q e o a b c := by
  have d := w.2.2.2.2.1
  rcases w.2.2.2.2.2.2.2.2 a (ad_axis w m) with ao|⟨H,J,i,u,v,h,ei,ia,eu,iv,uv,_⟩
  · have zy := (am_is_zero w).mpr ((am_zero w m).mpr (.inl ao))
    exact .inl ⟨ao,(am_is_zero w).mp ((d.origin yc).mp zy)⟩
  have p := am_exact w h
  obtain ⟨q,xq⟩ := p.1.1 x
  obtain ⟨r,qr⟩ := p.1.1 q
  obtain ⟨s,qs⟩ := d.left q
  obtain ⟨t,rt⟩ := d.left r
  have m' : am_mul Q e o a x r := am_of (sc_join p p) ⟨i,ei,ia⟩ ⟨q,xq,qr⟩
  have tc := (ir_push_row d rt yc).mp (am_congr w m' m am_refl am_refl)
  have bs := av_root w p ei eu iv uv xq xb qs
  have st := av_root w p ei eu iv uv qr qs rt
  exact am_move w (am_compose w (am_of p ei ia) bs st) am_refl am_refl tc

theorem av_vertical (w : rw_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    D x y → SameRow Q a y := by
  intro xy
  exact am_congr w (am_one_right w (ad_axis w af))
    (av_linear w af w.2.2.2.2.2.1 xy) am_refl am_refl

theorem av_contact (w : rw_marked Q e o f M D P)
    (af : am_mul Q e o a f x) (bf : am_mul Q e o b f y) : Q x y ↔ Q a b := by
  have d := w.2.2.2.2.1
  obtain ⟨u,xu⟩ := d.left x
  obtain ⟨v,yv⟩ := d.left y
  exact (d.edge xu yv).trans (((av_vertical w af xu v).symm).trans
    (rw_column w.1 (av_vertical w bf yv)).symm)

/-- Every vertical row has a scalar coordinate. The transverse turn
    computes it, independently of the chosen representative. -/
theorem av_axis (w : rw_marked Q e o f M D P) (xy : D x y) :
    Aligned Q f x ↔ am_mul Q e o y f x := by
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  constructor
  · intro ax
    have ay := (ir_aligned d fe xy).mp ax
    obtain ⟨u,m,_⟩ := am_total w ay f
    obtain ⟨v,uv⟩ := d.left u
    have ux := (ir_push_row d uv xy).mpr (am_rev (av_vertical w m uv))
    exact am_move w m am_refl am_refl ux
  intro m
  exact (ir_aligned d fe xy).mpr (ad_axis w m)

theorem av_aligned (w : rw_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    Aligned Q f x := by
  obtain ⟨y,xy⟩ := w.2.2.2.2.1.left x
  exact (av_axis w xy).mpr (am_move w af (av_vertical w af xy) am_refl am_refl)

theorem av_unique (w : rw_marked Q e o f M D P)
    (af : am_mul Q e o a f x) (bf : am_mul Q e o b f y) :
    SameRow Q x y ↔ SameRow Q a b := by
  have d := w.2.2.2.2.1
  obtain ⟨u,xu⟩ := d.left x
  obtain ⟨v,yv⟩ := d.left y
  refine ⟨fun xy => ?_,fun ab => am_congr w af bf ab am_refl⟩
  exact am_trans (av_vertical w af xu)
    (am_trans ((ir_push_row d xu yv).mp xy) (am_rev (av_vertical w bf yv)))

theorem av_read (w : rw_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) : Same Q e z a ∧ Same Q f z x := by
  have g := ag_group w (ra_slides w) (ra_four w)
  have ex := (rsl_reverse_line w x).mpr (av_aligned w af)
  have fa := (rs_line w g.origin a).mpr ra
  have exo : Same Q e x o := fun t rt =>
    ⟨fun h => (ex t rt h).elim,fun h => (g.origin t h).elim⟩
  have fao : Same Q f a o := fun t rt =>
    ⟨fun h => (fa t rt h).elim,fun h => (g.origin t h).elim⟩
  exact ⟨g.reversible.compatible (pmx_live w.1 (ra_step w)) (fun _ _ => Iff.rfl)
    exo s (g.reversible.zero g.origin a).2,
    g.reversible.compatible (af_live w) fao (fun _ _ => Iff.rfl) s
      (g.reversible.zero g.origin x).1⟩

theorem av_test (w : rw_marked Q e o f M D P) (s : Same Q k x y)
    (r : Aligned Q k t) : Q x t ↔ Q y t := by
  obtain ⟨a,ra,row⟩ := r
  exact (rw_column w.1 row).symm.trans ((s a ra).trans (rw_column w.1 row))

theorem av_project (w : rw_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) (rt : Aligned Q e t) :
    Q z t ↔ Q a t :=
  av_test w (av_read w s af ra).1 rt

theorem av_second (w : rw_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) (tf : am_mul Q e o t f y) :
    Q z y ↔ Q b t :=
  (av_test w (av_read w s af ra).2 (av_aligned w tf)).trans (av_contact w af tf)

/-- Every row decomposes as a horizontal scalar plus a vertical scalar
    acting on the transverse mark. -/
theorem av_coordinates (w : rw_marked Q e o f M D P) (z : X) :
    ∃ a b x, Aligned Q e a ∧ Aligned Q e b ∧ am_mul Q e o b f x ∧ IntrinsicSum Q a x z := by
  have g := ag_group w (ra_slides w) (ra_four w)
  obtain ⟨a,fa,ea⟩ := af_foot w z
  have ra := (rs_line w g.origin a).mp (fun t rt h => g.origin t ((fa t rt).mpr h))
  obtain ⟨x,s⟩ := g.reversible.onto a z
  have exo := g.reversible.back (pmx_live w.1 (ra_step w)) s (g.reversible.zero g.origin a).2 ea
  have fx := (rsl_reverse_line w x).mp (fun t rt h => g.origin t ((exo t rt).mp h))
  obtain ⟨b,xb⟩ := w.2.2.2.2.1.left x
  have bf := (av_axis w xb).mp fx
  exact ⟨a,b,x,ra,ad_axis w bf,bf,s⟩

theorem av_separate (w : rw_marked Q e o f M D P) : Generation.Separates Q e f := by
  apply af_separate w (pmx_live w.1 (ra_step w)) (af_live w)
  intro ef
  have ff := (rs_line w (ra_origin w) f).mpr ef
  have fe := w.2.2.2.2.2.1
  have ee := rr_quiet w.2.2.2.2.1 fe fe ff
  exact ra_origin w e (((pmx_contact w.1 (ra_step w) w.2.2.2.1).2 _ _ w.2.2.1).mpr ee)

/-- The two scalar readings classify rows, allowing arbitrary repeated
    names in the original state and in either coordinate. -/
theorem av_same (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x) (ra : Aligned Q e a)
    (r : IntrinsicSum Q c y u) (df : am_mul Q e o d f y) (rc : Aligned Q e c) :
    SameRow Q z u ↔ SameRow Q a c ∧ SameRow Q b d := by
  have g := ag_group w (ra_slides w) (ra_four w)
  constructor
  · intro zu
    have ea := (av_read w s bf ra).1
    have ec := (av_read w r df rc).1
    have fa := (rs_line w g.origin a).mpr ra
    have fc := (rs_line w g.origin c).mpr rc
    have ac := av_separate w
      (show Same Q e a c from fun t rt =>
        (ea t rt).symm.trans ((zu t).trans (ec t rt)))
      (fun t rt => ⟨fun h => (fa t rt h).elim,fun h => (fc t rt h).elim⟩)
    have cy := (ag_rows w ac am_refl am_refl).mpr r
    exact ⟨ac,(av_unique w bf df).mp (g.cancel s cy zu)⟩
  rintro ⟨ac,bd⟩
  exact g.single s ((ag_rows w ac ((av_unique w bf df).mpr bd) am_refl).mpr r)

end

/-! ## ReturnArithmeticReading -/
section
open NativeIncidencePlane (Origin)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h k m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P : X → X → Prop}

/-- Test a proposed pairing value by all scalar rescalings of the
    second point. The only observation is the original contact relation. -/
def ap_value (Q : X → X → Prop) (e o x y a : X) :=
  Aligned Q e a ∧ ∀ {t b}, am_mul Q e o t y b → (Q x b ↔ Q a t)

theorem ap_sep (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) (s : Same Q e a b) : SameRow Q a b := by
  have qa := (rs_line w (ra_origin w) _).mpr ra
  have qb := (rs_line w (ra_origin w) _).mpr rb
  exact av_separate w s (fun t r => ⟨fun h => (qa t r h).elim,fun h => (qb t r h).elim⟩)

theorem ap_unique (w : rw_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (k : ap_value Q e o x y b) : SameRow Q a b := by
  apply ap_sep w h.1 k.1
  intro t rt
  obtain ⟨_,p,_⟩ := am_total w (rw_align rt) y
  exact (h.2 p).symm.trans (k.2 p)

theorem ap_compat (w : rw_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (xu : SameRow Q x u) (yv : SameRow Q y v) (ab : SameRow Q a b) :
    ap_value Q e o u v b := by
  refine ⟨am_along h.1 ab,?_⟩
  intro t s ts
  exact (xu s).symm.trans ((h.2 (am_move w ts am_refl (am_rev yv) am_refl)).trans (ab t))

theorem ap_zero (w : rw_marked Q e o f M D P) (x : X) : ap_value Q e o o x o :=
  ⟨am_null w,fun {_ _} _ => ⟨fun h => (ra_origin w _ h).elim,fun h => (ra_origin w _ h).elim⟩⟩

theorem ap_null (w : rw_marked Q e o f M D P) (oy : Origin Q y) (x : X) :
    ap_value Q e o x y o := by
  refine ⟨am_null w,?_⟩
  intro t u m
  have z := (am_is_zero w).mpr ((am_zero w m).mpr (.inr ((am_is_zero w).mp oy)))
  exact ⟨fun h => (z x (w.1 _ _ h)).elim,fun h => (ra_origin w _ h).elim⟩

theorem ap_equal (w : rw_marked Q e o f M D P) (ny : ¬ Origin Q y)
    (h : ap_value Q e o x y a) (k : ap_value Q e o z y a) : Same Q y x z := by
  intro t rt
  rcases ag_classify w t with zo|⟨u,tu⟩
  · exact ⟨fun v => (zo _ (w.1 _ _ v)).elim,fun v => (zo _ (w.1 _ _ v)).elim⟩
  obtain ⟨H,J,p,yt⟩ := af_orbit w ny (fun o => o _ tu) (rw_align rt)
  obtain ⟨b,eb⟩ := p.1.1 e
  have m : am_mul Q e o b y t := am_of p eb yt
  exact (h.2 m).trans (k.2 m).symm

theorem ap_change (w : rw_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (s : Same Q y z x) : ap_value Q e o z y a := by
  refine ⟨h.1,?_⟩
  intro t u m
  have ru : Aligned Q y u := by
    rcases m with ⟨_,uo⟩|⟨_,_,p,_,yu⟩
    · exact am_along (rw_align (zero_axis (ra_origin w))) (am_rev uo)
    exact p.1.aligned yu
  exact (av_test w s ru).trans (h.2 m)

theorem ap_linear (w : rw_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (bx : am_mul Q e o b x z) (ba : am_mul Q e o b a c) : ap_value Q e o z y c := by
  refine ⟨am_closed w ba h.1,?_⟩
  intro t u ty
  obtain ⟨d,rd,bd,_⟩ := am_star_total w (ad_axis w ba)
  obtain ⟨r,du,_⟩ := am_total w rd u
  obtain ⟨s,dt,_⟩ := am_total w rd t
  exact (am_adjoint w bd bx du).trans
    ((h.2 (am_compose w dt ty du)).trans (am_adjoint w bd ba dt).symm)

end

/-! ## ReturnArithmeticLinear -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

theorem ap_divide (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) (na : ¬ SameRow Q a o) : ∃ t, am_mul Q e o t a b := by
  obtain ⟨i,_,_,_,_,ia,_⟩ := am_inverse w ra na
  obtain ⟨t,bi,_⟩ := am_total w rb i
  exact ⟨t,am_compose w bi ia (am_one_right w rb)⟩

/-- Scale a single reading to copy the other one. Their sum is then
    computed on that one line and transferred by parallel comparison. -/
theorem ap_add (w : rw_marked Q e o f M D P) (h : ap_value Q e o x t a)
    (k : ap_value Q e o y t b) (xy : IntrinsicSum Q x y z) (ab : IntrinsicSum Q a b c) :
    ap_value Q e o z t c := by
  have g := an_group w
  have zero := g.reversible.zero g.origin
  rcases ag_classify w t with ot|⟨r,tr⟩
  · have ao := ap_unique w h (ap_null w ot x)
    have bo := ap_unique w k (ap_null w ot y)
    have oc := g.single (zero o).1 ((ag_rows w ao bo am_refl).mp ab)
    exact ap_compat w (ap_null w ot z) am_refl am_refl oc
  have nt : ¬ Origin Q t := fun q => q _ tr
  have same {u v} (p : IntrinsicSum Q x u v) (tu : Same Q t y u) : Same Q t z v :=
    g.reversible.compatible nt (fun _ _ => Iff.rfl) tu xy p
  rcases ag_classify w a with oa|⟨r,ar⟩
  · have ao := (am_is_zero w).mp oa
    have xo := ap_equal w nt (ap_compat w h am_refl am_refl ao) (ap_zero w t)
    have zy := g.reversible.compatible nt xo (fun _ _ => Iff.rfl) xy (zero y).1
    have bc := g.single (zero b).1 ((ag_rows w ao am_refl am_refl).mp ab)
    exact ap_compat w (ap_change w k zy) am_refl am_refl bc
  obtain ⟨i,ia⟩ := ap_divide w h.1 k.1 (fun ao => (am_is_zero w).mpr ao _ ar)
  have ri := ad_axis w ia
  obtain ⟨u,ix,_⟩ := am_total w ri x
  have yu := ap_equal w nt k (ap_linear w h ix ia)
  obtain ⟨j,ej⟩ := g.reversible.total e i
  have rj := an_sum_axis w am_unit ri ej
  obtain ⟨v,jx,_⟩ := am_total w rj x
  obtain ⟨d,ja,_⟩ := am_total w rj a
  have xv := ad_right w g ej am_one_left ix jx
  have ad := ad_right w g ej am_one_left ia ja
  exact ap_compat w (ap_change w (ap_linear w h jx ja) (same xv yu))
    am_refl am_refl (g.single ad ab)

theorem ap_swap (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x y a) (s : am_star Q e o a b) : ap_value Q e o y x b := by
  have rb := am_star_axis w (am_star_rev w s)
  refine ⟨rb,?_⟩
  intro t u tx
  obtain ⟨i,ri,ti,_⟩ := am_star_total w (ad_axis w tx)
  obtain ⟨v,iy,_⟩ := am_total w ri y
  obtain ⟨k,at',_⟩ := am_total w h.1 t
  have eq : Q k e ↔ Q a i := ar_right w ti at' (am_one_left (e := e))
  exact (ar_sym w).trans ((am_adjoint w ti tx iy).trans
    ((h.2 iy).trans (eq.symm.trans (((am_character w h.1).mp s t k at').trans (ar_sym w)))))

end

/-! ## ReturnArithmeticForm -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

theorem ap_coordinates (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x) (ra : Aligned Q e a) :
    ap_value Q e o z e a ∧ ap_value Q e o z f b := by
  refine ⟨⟨ra,?_⟩,⟨ad_axis w bf,fun m => av_second w s bf ra m⟩⟩
  intro t u te
  have rt := ad_axis w te
  have ut := am_congr w te (am_one_right w rt) am_refl am_refl
  exact (rw_column w.1 ut).trans (av_project w s bf ra rt)

/-- The two coordinates of the second vector supply the two adjoint
    factors. This computation is valid before commutativity is known. -/
theorem ap_formula (w : rw_marked Q e o f M D P)
    (g : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x)
    (h : IntrinsicSum Q c y t) (df : am_mul Q e o d f y)
    (ci : am_star Q e o c i) (dj : am_star Q e o d j)
    (ai : am_mul Q e o a i u) (bj : am_mul Q e o b j v)
    (uv : IntrinsicSum Q u v k) : ap_value Q e o z t k := by
  have co := ap_coordinates w h df (am_star_axis w ci)
  exact ap_add w
    (ap_linear w (ap_swap w co.1 ci) (am_one_right w (ad_axis w ai)) ai)
    (ap_linear w (ap_swap w co.2 dj) bf bj) g uv

theorem ap_total (w : rw_marked Q e o f M D P) (x y : X) :
    ∃ u, ap_value Q e o x y u ∧ ∀ v, ap_value Q e o x y v → SameRow Q v u := by
  obtain ⟨a,b,m,ra,rb,bf,s⟩ := av_coordinates w x
  obtain ⟨c,d,n,rc,rd,df,t⟩ := av_coordinates w y
  obtain ⟨i,_,ci,_⟩ := am_star_total w rc
  obtain ⟨j,_,dj,_⟩ := am_star_total w rd
  obtain ⟨u,ai,_⟩ := am_total w ra i
  obtain ⟨v,bj,_⟩ := am_total w rb j
  obtain ⟨k,h⟩ := (an_group w).reversible.total u v
  have q := ap_formula w s bf t df ci dj ai bj h
  exact ⟨k,q,fun _ z => ap_unique w z q⟩

/-- Reading a diagonal contact in the two orders gives adjoint additivity. -/
theorem ap_star_add (w : rw_marked Q e o f M D P)
    {a b c x y z : X} (ax : am_star Q e o a x) (by' : am_star Q e o b y)
    (ab : IntrinsicSum Q a b c) (xy : IntrinsicSum Q x y z) : am_star Q e o c z := by
  have g := an_group w
  have ra := am_star_axis w ax
  have rb := am_star_axis w by'
  obtain ⟨t,bf,_⟩ := am_total w rb f
  obtain ⟨p,hp⟩ := g.reversible.total a t
  obtain ⟨r,hr⟩ := g.reversible.total e f
  have pr := ap_formula w hp bf hr am_one_left am_star_one am_star_one
    (am_one_right w ra) (am_one_right w rb) ab
  have rp := ap_formula w hr am_one_left hp bf ax by' am_one_left am_one_left xy
  obtain ⟨s,_,cs,_⟩ := am_star_total w pr.1
  exact am_star_move w cs am_refl (ap_unique w (ap_swap w pr cs) rp)

theorem ap_contact (h : ap_value Q e o x y a) : Q x y ↔ Q a e := h.2 am_one_left

theorem ap_scalar (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    ap_value Q e o a e a :=
  (ap_coordinates w (((an_group w).reversible.zero (ra_origin w) a).2) am_zero_left ra).1

end

/-! ## ReturnArithmeticCubic -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P V : X → X → Prop}
variable {n : X}

def ac_shift (Q : X → X → Prop) (e o a z : X) :=
  ∃ b c, IntrinsicSum Q e a b ∧ am_mul Q e o b b c ∧ am_mul Q e o b c z

/-- The reciprocal takes the zero row to the zero row. -/
def ac_recip (Q : X → X → Prop) (e o a z : X) :=
  (SameRow Q a o ∧ SameRow Q z o) ∨ am_mul Q e o a z e

/-- The compact response (1 + ⟨x,y⟩)³. -/
def ac_compact (Q : X → X → Prop) (e o x y z : X) :=
  ∃ a, ap_value Q e o x y a ∧ ac_shift Q e o a z

/-- The reciprocal response 1/(1 − ⟨x,y⟩)³, extended by zero. -/
def ac_partner (Q : X → X → Prop) (e o x y z : X) :=
  ∃ a b c, ap_value Q e o x y a ∧ IntrinsicSum Q a b o ∧
    ac_shift Q e o b c ∧ ac_recip Q e o c z

theorem ac_recip_total (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    ∃ z, ac_recip Q e o a z := by
  rcases ag_classify w a with h|⟨k,h⟩
  · exact ⟨o,.inl ⟨(am_is_zero w).mp h,am_refl⟩⟩
  obtain ⟨z,_,_,_,az,_⟩ := am_inverse w ra (fun r => ra_origin w k ((r k).mp h))
  exact ⟨z,.inr az⟩

theorem ac_recip_zero (w : rw_marked Q e o f M D P) (h : ac_recip Q e o a z) :
    SameRow Q z o ↔ SameRow Q a o := by
  rcases h with ⟨ao,zo⟩|m
  · exact ⟨fun _ => ao,fun _ => zo⟩
  have nz := fun r => am_one_live w ((am_zero w m).mpr r)
  exact ⟨fun r => (nz (.inr r)).elim,fun r => (nz (.inl r)).elim⟩

theorem ac_recip_unique (w : rw_marked Q e o f M D P)
    (h : ac_recip Q e o a z) (k : ac_recip Q e o b t) (ab : SameRow Q a b) :
    SameRow Q z t := by
  rcases h with ⟨ao,zo⟩|m
  · exact am_trans zo (am_rev ((ac_recip_zero w k).mpr (am_trans (am_rev ab) ao)))
  have na : ¬ SameRow Q a o := fun r => am_one_live w ((am_zero w m).mpr (.inl r))
  have mt := k.resolve_left (fun r => na (am_trans ab r.1))
  exact (am_cancel w na m (am_move w mt (am_rev ab) am_refl am_refl)).mpr am_refl

theorem ac_shift_total (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    ∃ z, ac_shift Q e o a z ∧ Aligned Q e z := by
  obtain ⟨b,ab⟩ := (an_group w).reversible.total e a
  have rb := an_sum_axis w am_unit ra ab
  obtain ⟨c,bc,_⟩ := am_total w rb b
  obtain ⟨z,cz,_⟩ := am_total w rb c
  exact ⟨z,⟨b,c,ab,bc,cz⟩,am_closed w cz (am_closed w bc rb)⟩

theorem ac_shift_unique (w : rw_marked Q e o f M D P)
    (h : ac_shift Q e o a z) (k : ac_shift Q e o b t) (ab : SameRow Q a b) :
    SameRow Q z t := by
  obtain ⟨_,_,g,m,p⟩ := h
  obtain ⟨_,_,i,n,q⟩ := k
  have r := (an_group w).single ((ag_rows w am_refl ab am_refl).mp g) i
  exact am_congr w p q r (am_congr w m n r r)

theorem ac_shift_zero (w : rw_marked Q e o f M D P) (h : ac_shift Q e o a z) :
    SameRow Q z o ↔ IntrinsicSum Q e a o := by
  obtain ⟨b,c,s,m,p⟩ := h
  constructor
  · intro zo
    have bo : SameRow Q b o := ((am_zero w p).mp zo).elim id
      (fun co => ((am_zero w m).mp co).elim id id)
    exact (ag_rows w am_refl am_refl bo).mp s
  exact fun h => (am_zero w p).mpr (.inl ((an_group w).single s h))

theorem ac_compact_unique (w : rw_marked Q e o f M D P)
    (h : ac_compact Q e o x y z) (k : ac_compact Q e o x y t) : SameRow Q z t := by
  obtain ⟨_,a,g⟩ := h
  obtain ⟨_,b,i⟩ := k
  exact ac_shift_unique w g i (ap_unique w a b)

theorem ac_partner_unique (w : rw_marked Q e o f M D P)
    (h : ac_partner Q e o x y z) (k : ac_partner Q e o x y t) : SameRow Q z t := by
  obtain ⟨_,_,_,a,s,g,p⟩ := h
  obtain ⟨_,_,_,b,r,i,q⟩ := k
  have neg := an_unique w ((ag_rows w (ap_unique w a b) am_refl am_refl).mp s) r
  exact ac_recip_unique w p q (ac_shift_unique w g i neg)

theorem ac_total (w : rw_marked Q e o f M D P) (x y : X) :
    (∃ z, ac_compact Q e o x y z ∧ ∀ t, ac_compact Q e o x y t → SameRow Q t z) ∧
    (∃ z, ac_partner Q e o x y z ∧ ∀ t, ac_partner Q e o x y t → SameRow Q t z) := by
  obtain ⟨a,p,_⟩ := ap_total w x y
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨z,g,_⟩ := ac_shift_total w p.1
  obtain ⟨c,i,rc⟩ := ac_shift_total w (am_closed w ((an_left w en).mpr ab) p.1)
  obtain ⟨t,q⟩ := ac_recip_total w rc
  have h : ac_compact Q e o x y z := ⟨a,p,g⟩
  have k : ac_partner Q e o x y t := ⟨a,b,c,p,ab,i,q⟩
  exact ⟨⟨z,h,fun _ r => ac_compact_unique w r h⟩,⟨t,k,fun _ r => ac_partner_unique w r k⟩⟩

theorem ac_contacts (w : rw_marked Q e o f M D P) (p : ap_value Q e o x y a)
    (en : IntrinsicSum Q e n o) : (Q x y ↔ Q a e) ∧ (po_flip Q o x y ↔ Q a n) := by
  obtain ⟨t,yt,_⟩ := (an_group w).inverse y
  exact ⟨ap_contact p,(rb_hit w.1 (an_map w).1 yt x).trans (p.2 ((an_left w en).mpr yt))⟩

theorem ac_level (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) (bt : Q b t) : SameRow Q a b ↔ Q a t :=
  ⟨fun r => (r t).mpr bt,fun h => rw_touch w.2.2.2.2.2.2.2 ra rb h bt⟩

theorem ac_compact_zero (w : rw_marked Q e o f M D P)
    (h : ac_compact Q e o x y z) :
    (Q e e → (SameRow Q z o ↔ po_flip Q o x y)) ∧
    (¬ Q e e → (SameRow Q z o ↔ Q x y)) := by
  obtain ⟨a,p,g⟩ := h
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have zero : SameRow Q z o ↔ SameRow Q a n := (ac_shift_zero w g).trans
    ⟨fun s => an_unique w s en,fun r => (ag_rows w am_refl r am_refl).mpr en⟩
  have read := ac_contacts w p en
  have rn := (an_axis w en).1
  exact ⟨fun loop => zero.trans ((ac_level w p.1 rn
    (((an_map w).1.2.2 en en).mp loop)).trans read.2.symm),
    fun off => zero.trans ((ac_level w p.1 rn
      ((an_contact w en).resolve_left off)).trans read.1.symm)⟩

theorem ac_partner_zero (w : rw_marked Q e o f M D P)
    (h : ac_partner Q e o x y z) :
    (Q e e → (SameRow Q z o ↔ Q x y)) ∧
    (¬ Q e e → (SameRow Q z o ↔ po_flip Q o x y)) := by
  obtain ⟨a,b,c,p,s,g,q⟩ := h
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have zero : SameRow Q z o ↔ SameRow Q a e := (ac_recip_zero w q).trans
    ((ac_shift_zero w g).trans ⟨fun h => an_unique w (an_swap w s) (an_swap w h),
      fun r => (ag_rows w r am_refl am_refl).mp s⟩)
  have read := ac_contacts w p en
  exact ⟨fun loop => zero.trans ((ac_level w p.1 am_unit loop).trans read.1.symm),
    fun off => zero.trans ((ac_level w p.1 am_unit
      (w.1 _ _ ((an_contact w en).resolve_left off))).trans read.2.symm)⟩

theorem ac_unit (w : rw_marked Q e o f M D P) (p : ap_value Q e o x y o) :
    ac_compact Q e o x y e ∧ ac_partner Q e o x y e := by
  have zero := (an_group w).reversible.zero (ra_origin w)
  have g : ac_shift Q e o o e := ⟨e,e,(zero e).2,am_one_left,am_one_left⟩
  exact ⟨⟨o,p,g⟩,⟨o,o,e,p,(zero o).1,g,.inr am_one_left⟩⟩

/-- The edge decoder tests whether an output has a constant row.
    The blank column fixes that constant to the unit row. -/
theorem ac_decode (w : rw_marked Q e o f M D P) {V : X → X → Prop}
    (sym : ∀ x y, V x y → V y x) (blank : ∀ x, Origin V x → Origin Q x)
    (all : ∀ x y, ∃ z, K x y z ∧ ∀ t, K x y t → SameRow Q t z)
    (unit : ∀ {x y}, ap_value Q e o x y o → K x y e)
    (level : ∀ {x y z}, K x y z → (SameRow Q z o ↔ V x y)) :
    Equivalent V (Links K) := by
  have dir : Equivalent V (KernelEdges K) := by
    intro x y
    constructor
    · intro h
      obtain ⟨z,k,_⟩ := all x y
      have zo := (level k).mpr h
      exact ⟨z,e,k,fun t => unit (ap_compat w (ap_zero w t) (am_rev zo) am_refl am_refl)⟩
    rintro ⟨z,t,k,c⟩
    apply (level k).mp
    apply (am_is_zero w).mp
    apply blank z
    intro b hit
    obtain ⟨_,_,one⟩ := all z o
    have et := am_trans (one e (unit (ap_null w (ra_origin w) z))) (am_rev (one t (c o)))
    exact am_one_live w (am_trans et ((level (c b)).mpr hit))
  exact fun x y => ⟨fun h => .inl ((dir x y).mp h),
    fun h => h.elim (dir x y).mpr (fun k => sym _ _ ((dir y x).mpr k))⟩

theorem ac_links (w : rw_marked Q e o f M D P) :
    (Q e e → Equivalent Q (Links (ac_partner Q e o)) ∧
      Equivalent (po_flip Q o) (Links (ac_compact Q e o))) ∧
    (¬ Q e e → Equivalent Q (Links (ac_compact Q e o)) ∧
      Equivalent (po_flip Q o) (Links (ac_partner Q e o))) := by
  have p := an_map w
  have sym : ∀ x y, po_flip Q o x y → po_flip Q o y x := by
    rintro x y ⟨t,yt,xt⟩
    obtain ⟨u,xu⟩ := p.1.1.1 x
    exact ⟨u,xu,w.1 _ _ ((p.1.2.2 xu (p.2 yt)).mp xt)⟩
  have blank : ∀ x, Origin (po_flip Q o) x → Origin Q x := by
    intro x ox y xy
    obtain ⟨t,yt⟩ := p.1.1.1 y
    exact ox t ⟨y,p.2 yt,xy⟩
  have ca := fun x y => (ac_total w x y).1
  have pa := fun x y => (ac_total w x y).2
  have cu {x y} (a : ap_value Q e o x y o) := (ac_unit w a).1
  have pu {x y} (a : ap_value Q e o x y o) := (ac_unit w a).2
  exact ⟨fun loop => ⟨ac_decode w w.1 (fun _ h => h) pa pu (fun k => (ac_partner_zero w k).1 loop),
    ac_decode w sym blank ca cu (fun k => (ac_compact_zero w k).1 loop)⟩,
    fun off => ⟨ac_decode w w.1 (fun _ h => h) ca cu (fun k => (ac_compact_zero w k).2 off),
    ac_decode w sym blank pa pu (fun k => (ac_partner_zero w k).2 off)⟩⟩

theorem ac_star_product (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a x) (sb : am_star Q e o b y)
    (ab : am_mul Q e o a b c) (xy : am_mul Q e o x y z) : am_star Q e o c z := by
  obtain ⟨t,yx,_⟩ := am_total w (am_star_axis w (am_star_rev w sb)) x
  exact am_star_move w (am_anti w sa sb ab yx) am_refl (az_commute w (ap_star_add w) yx xy)

/-- Negating one argument exchanges the compact response with the
    reciprocal of the other response, including at the zero row. -/
theorem ac_duality (w : rw_marked Q e o f M D P) (xu : IntrinsicSum Q x u o)
    (h : ac_compact Q e o u y z) (k : ac_partner Q e o x y t) :
    ac_recip Q e o z t := by
  obtain ⟨d,v,g⟩ := h
  obtain ⟨a,b,c,p,s,i,q⟩ := k
  obtain ⟨l,ad⟩ := (an_group w).reversible.total a d
  have lo := ap_unique w (ap_add w p v xu ad) (ap_zero w y)
  have db := an_unique w ((ag_rows w am_refl am_refl lo).mp ad) s
  have zc := ac_shift_unique w g i db
  rcases q with ⟨co,tt⟩|m
  · exact .inl ⟨am_trans zc co,tt⟩
  exact .inr (am_move w m (am_rev zc) am_refl am_refl)

theorem ac_move (w : rw_marked Q e o f M D P)
    (xu : SameRow Q x u) (yv : SameRow Q y v) (zt : SameRow Q z t) :
    (ac_compact Q e o x y z → ac_compact Q e o u v t) ∧
    (ac_partner Q e o x y z → ac_partner Q e o u v t) := by
  constructor
  · rintro ⟨a,p,b,c,s,m,r⟩
    exact ⟨a,ap_compat w p xu yv am_refl,b,c,s,m,am_move w r am_refl am_refl zt⟩
  rintro ⟨a,b,c,p,s,g,q⟩
  refine ⟨a,b,c,ap_compat w p xu yv am_refl,s,g,?_⟩
  rcases q with ⟨co,zo⟩|r
  · exact .inl ⟨co,am_trans (am_rev zt) zo⟩
  exact .inr (am_move w r am_refl zt am_refl)

theorem ac_dual_iff (w : rw_marked Q e o f M D P) (xu : IntrinsicSum Q x u o)
    (h : ac_compact Q e o u y z) : ac_partner Q e o x y t ↔ ac_recip Q e o z t := by
  refine ⟨ac_duality w xu h,?_⟩
  intro q
  obtain ⟨v,k,_⟩ := (ac_total w x y).2
  have vt := ac_recip_unique w (ac_duality w xu h k) q am_refl
  exact (ac_move w am_refl am_refl vt).2 k

theorem ac_vanish (w : rw_marked Q e o f M D P) :
    (Q e e → (∀ x y, ac_partner Q e o x y o ↔ Q x y) ∧
      (∀ x y, ac_compact Q e o x y o ↔ po_flip Q o x y)) ∧
    (¬ Q e e → (∀ x y, ac_compact Q e o x y o ↔ Q x y) ∧
      (∀ x y, ac_partner Q e o x y o ↔ po_flip Q o x y)) := by
  have first (x y z : X) (h : ac_compact Q e o x y z) :
      ac_compact Q e o x y o ↔ SameRow Q z o :=
    ⟨fun k => ac_compact_unique w h k,fun r => (ac_move w am_refl am_refl r).1 h⟩
  have second (x y z : X) (h : ac_partner Q e o x y z) :
      ac_partner Q e o x y o ↔ SameRow Q z o :=
    ⟨fun k => ac_partner_unique w h k,fun r => (ac_move w am_refl am_refl r).2 h⟩
  constructor
  · intro loop
    constructor
    · intro x y
      obtain ⟨z,h,_⟩ := (ac_total w x y).2
      exact (second x y z h).trans ((ac_partner_zero w h).1 loop)
    intro x y
    obtain ⟨z,h,_⟩ := (ac_total w x y).1
    exact (first x y z h).trans ((ac_compact_zero w h).1 loop)
  intro off
  constructor
  · intro x y
    obtain ⟨z,h,_⟩ := (ac_total w x y).1
    exact (first x y z h).trans ((ac_compact_zero w h).2 off)
  intro x y
  obtain ⟨z,h,_⟩ := (ac_total w x y).2
  exact (second x y z h).trans ((ac_partner_zero w h).2 off)

theorem ac_disjoint (w : rw_marked Q e o f M D P)
    (h : ac_compact Q e o x y o) : ¬ ac_partner Q e o x y o := by
  obtain ⟨a,p,g⟩ := h
  rintro ⟨b,c,d,q,bc,i,r⟩
  have ea := (ac_shift_zero w g).mp am_refl
  have ec := (ac_shift_zero w i).mp ((ac_recip_zero w r).mp am_refl)
  have be := an_unique w (an_swap w bc) (an_swap w ec)
  exact an_not_two w ((ag_rows w am_refl (am_trans (ap_unique w p q) be) am_refl).mp ea)

theorem ac_marks (w : rw_marked Q e o f M D P) :
    ac_partner Q e o e e o ∧ ¬ ac_compact Q e o e e o := by
  have p : ac_partner Q e o e e o := by
    rcases rt_decide w with loop|off
    · exact (((ac_vanish w).1 loop).1 e e).mpr loop
    exact (((ac_vanish w).2 off).2 e e).mpr ((an_flip w).1.mpr off)
  exact ⟨p,fun h => ac_disjoint w h p⟩

end

/-! ## ReturnArithmeticDecode -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {B H J P T V : X → X → Prop}

/-- Pointwise transfer keeps every mark and every motion, even if several
    names have the same contact row. No equality of predicates is needed. -/
theorem au_motion (d : Equivalent Q N) (p : pmv_pair Q H J) : pmv_pair N H J := by
  have line {B} (s : LineMotion Q B) : LineMotion N B :=
    ⟨s.1,s.2.1,fun h k => (aligned_change d _ _).symm.trans
      ((s.2.2 h k).trans (aligned_change d _ _))⟩
  exact ⟨line p.1,line p.2.1,fun a b h => (d _ _).mp (p.2.2 a b ((d _ _).mpr h))⟩

theorem au_marked (d : Equivalent Q N) (w : rw_marked Q e o f M D P) :
    rw_marked N e o f M D P := by
  obtain ⟨sym,m,oe,q,v,fe,r,⟨T,i,j,p,ei,je,diff⟩,g⟩ := w
  refine ⟨fun x y h => (d _ _).mp (sym x y ((d _ _).mpr h)),
    ⟨m.1,m.2.1,fun nk xu yv s => (d.same _ _ _).mp
      (m.2.2 (fun ok => nk ((d.origin _).mp ok)) xu yv ((d.same _ _ _).mpr s))⟩,
    oe,(po_move_quiet d).mp q,po_move_bridge d v,fe,?_,
    ⟨T,i,j,au_motion d p,ei,je,fun h => diff ((d.row _ _).mpr h)⟩,?_⟩
  · intro x u h
    rcases r x u h with ⟨t,rt,k⟩|⟨k,a|⟨t,a,V,rt,ut,b,xa,ra⟩⟩
    · exact .inl ⟨t,(d.radial _ _).mp rt,(d _ _).mp k⟩
    · exact .inr ⟨(d _ _).mp k,.inl ((aligned_change d _ _).mp a)⟩
    exact .inr ⟨(d _ _).mp k,.inr ⟨t,a,V,(d.radial _ _).mp rt,(d _ _).mp ut,
      po_move_bridge d b,xa,(aligned_change d _ _).mp ra⟩⟩
  intro a ra
  rcases g a ((aligned_change d _ _).mpr ra) with h|⟨H,J,k,u,z,b,ek,ka,eu,kz,uz,t,s⟩
  · exact .inl ((d.row _ _).mp h)
  exact .inr ⟨H,J,k,u,z,au_motion d b,ek,ka,eu,kz,uz,fun h => t ((d _ _).mpr h),s⟩

theorem au_mul (d : Equivalent Q N) (h : am_mul Q e o a x y) : am_mul N e o a x y := by
  rcases h with ⟨p,r⟩|⟨H,J,m,ea,xy⟩
  · exact .inl ⟨(d.row _ _).mp p,(d.row _ _).mp r⟩
  exact .inr ⟨H,J,au_motion d m,ea,xy⟩

theorem au_value (d : Equivalent Q N) (v : ap_value Q e o x y a) : ap_value N e o x y a :=
  ⟨(aligned_change d _ _).mp v.1,fun m => (d _ _).symm.trans
    ((v.2 (au_mul d.reverse m)).trans (d _ _))⟩

theorem au_shift (d : Equivalent Q N) (h : ac_shift Q e o a z) : ac_shift N e o a z := by
  obtain ⟨b,c,s,u,v⟩ := h
  exact ⟨b,c,(d.sum _ _ _).mp s,au_mul d u,au_mul d v⟩

theorem au_compact (d : Equivalent Q N) (h : ac_compact Q e o x y z) :
    ac_compact N e o x y z := by
  obtain ⟨a,v,s⟩ := h
  exact ⟨a,au_value d v,au_shift d s⟩

theorem au_partner (d : Equivalent Q N) (h : ac_partner Q e o x y z) :
    ac_partner N e o x y z := by
  obtain ⟨a,b,c,v,s,g,r⟩ := h
  refine ⟨a,b,c,au_value d v,(d.sum _ _ _).mp s,au_shift d g,?_⟩
  exact r.imp (fun h => ⟨(d.row _ _).mp h.1,(d.row _ _).mp h.2⟩) (au_mul d)

end

/-! ## ReturnArithmeticField -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

theorem ah_comm (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (ba : am_mul Q e o b a d) : SameRow Q c d :=
  az_commute w (ap_star_add w) ab ba

theorem ah_reverse (w : rw_marked Q e o f M D P) (rb : Aligned Q e b)
    (ab : am_mul Q e o a b c) : am_mul Q e o b a c := by
  obtain ⟨d,ba,_⟩ := am_total w rb a
  exact am_move w ba am_refl am_refl (ah_comm w ba ab)

/-- Vanishing of the recovered length is equivalent to the empty row. -/
theorem ah_anisotropic (w : rw_marked Q e o f M D P) (v : ap_value Q e o x x a) :
    SameRow Q a o ↔ SameRow Q x o := by
  constructor
  · intro ao
    rcases ag_classify w x with z|⟨t,xt⟩
    · exact (am_is_zero w).mp z
    have l := ap_compat w v am_refl am_refl ao
    have h := ap_equal w (fun z => z t xt) l (ap_zero w x)
    exact (an_nonisotropic w xt fun y ry xy => ra_origin w y ((h y ry).mp xy)).elim
  intro xo
  exact ap_unique w v (ap_compat w (ap_zero w x) (am_rev xo) am_refl am_refl)

theorem ah_symmetric (w : rw_marked Q e o f M D P)
    (v : ap_value Q e o x y a) (u : ap_value Q e o y x b) : am_star Q e o a b := by
  obtain ⟨c,_,s,_⟩ := am_star_total w v.1
  exact am_star_move w s am_refl (ap_unique w (ap_swap w v s) u)

theorem ah_add_right (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o t x a) (q : ap_value Q e o t y b)
    (xy : IntrinsicSum Q x y z) (ab : IntrinsicSum Q a b c) : ap_value Q e o t z c := by
  obtain ⟨i,_,ai,_⟩ := am_star_total w p.1
  obtain ⟨j,_,bj,_⟩ := am_star_total w q.1
  obtain ⟨k,ij⟩ := (an_group w).reversible.total i j
  have sum := ap_add w (ap_swap w p ai) (ap_swap w q bj) xy ij
  exact ap_swap w sum (am_star_rev w (ap_star_add w ai bj ab ij))

theorem ah_right (w : rw_marked Q e o f M D P) (p : ap_value Q e o x y a)
    (bc : am_star Q e o b c) (by' : am_mul Q e o b y z) (ac : am_mul Q e o a c t) :
    ap_value Q e o x z t := by
  obtain ⟨i,_,ai,_⟩ := am_star_total w p.1
  obtain ⟨j,bi,_⟩ := am_total w (ad_axis w by') i
  exact ap_swap w (ap_linear w (ap_swap w p ai) by' bi)
    (am_star_rev w (am_anti w ai (am_star_rev w bc) ac bi))

theorem ah_subtract (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ c, Aligned Q e c ∧ IntrinsicSum Q c b a ∧
      ∀ d, IntrinsicSum Q d b a → SameRow Q d c := by
  have g := an_group w
  obtain ⟨c,bc⟩ := g.reversible.onto b a
  exact ⟨c,az_diff_axis w rb ra bc,an_swap w bc,fun _ db => g.cancel (an_swap w db) bc am_refl⟩

theorem ah_sum (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ c, Aligned Q e c ∧ IntrinsicSum Q a b c ∧
      ∀ d, IntrinsicSum Q a b d → SameRow Q d c := by
  obtain ⟨c,ab⟩ := (an_group w).reversible.total a b
  exact ⟨c,an_sum_axis w ra rb ab,ab,fun _ ad => (an_group w).single ad ab⟩

end

/-! ## RowMove -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {C P : X → X → Prop}

/-- The displacement obtained by reading the entering point against y. -/
def rmv (Q : X → X → Prop) (e o x y v u : X) :=
  ∃ a b, ap_value Q e o v y a ∧ am_mul Q e o a x b ∧ IntrinsicSum Q v b u

theorem rmv_total (w : rw_marked Q e o f M D P) (x y v : X) :
    ∃ u, rmv Q e o x y v u := by
  obtain ⟨a,h,_⟩ := ap_total w v y
  obtain ⟨b,r,_⟩ := am_total w h.1 x
  obtain ⟨u,s⟩ := (an_group w).reversible.total v b
  exact ⟨u,a,b,h,r,s⟩

theorem rmv_unique (w : rw_marked Q e o f M D P)
    (h : rmv Q e o x y v u) (k : rmv Q e o x y v t) : SameRow Q u t := by
  obtain ⟨a,b,ha,r,s⟩ := h
  obtain ⟨c,d,hc,p,q⟩ := k
  have bd := am_congr w r p (ap_unique w ha hc) am_refl
  exact (an_group w).single ((ag_rows w am_refl bd am_refl).mp s) q

theorem rmv_change (w : rw_marked Q e o f M D P)
    (h : rmv Q e o x y v u) (xp : SameRow Q x a) (yq : SameRow Q y b)
    (vr : SameRow Q v c) (us : SameRow Q u d) : rmv Q e o a b c d := by
  obtain ⟨i,j,hv,r,s⟩ := h
  exact ⟨i,j,ap_compat w hv vr yq am_refl,am_move w r am_refl xp am_refl,
    (ag_rows w vr am_refl us).mp s⟩

/-- Exchange the two labels of a displacement to get its adjoint. -/
theorem rmv_adj (w : rw_marked Q e o f M D P)
    (l : rmv Q e o x y v u) (r : rmv Q e o y x k t)
    (pa : ap_value Q e o u k a) (pb : ap_value Q e o v t b) : SameRow Q a b := by
  obtain ⟨i,j,vy,ix,vj⟩ := l
  obtain ⟨c,d,kx,cy,kd⟩ := r
  obtain ⟨m,xk,_⟩ := ap_total w x k
  obtain ⟨z,im,_⟩ := am_total w vy.1 m
  have jk := ap_linear w xk ix im
  have vd := ah_right w vy (ah_symmetric w kx xk) cy im
  obtain ⟨h,vk,_⟩ := ap_total w v k
  obtain ⟨g,hz⟩ := (an_group w).reversible.total h z
  exact am_trans (ap_unique w pa (ap_add w vk jk vj hz))
    (ap_unique w (ah_add_right w vk vd kd hz) pb)

theorem rmv_collapse (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e a o) :
    rmv Q e o a e e o :=
  ⟨e,a,ap_scalar w am_unit,am_one_left,en⟩

/-- A possible displacement along x. The coefficient relation C can be
    multivalued. It sees the two inputs v and y, independently of x. -/
def rmv_slide (Q : X → X → Prop) (e o : X) (C : X → X → X → Prop) (x y v u : X) :=
  ∃ a b, C v y a ∧ am_mul Q e o a x b ∧ IntrinsicSum Q v b u

/-- The adjoint test only compares the values of two displacements. -/
def rmv_paired (Q : X → X → Prop) (e o : X) (C : X → X → X → Prop) :=
  ∀ {x y v k u t a b}, rmv_slide Q e o C x y v u → rmv_slide Q e o C y x k t →
    ap_value Q e o u k a → ap_value Q e o v t b → SameRow Q a b

variable {W : X → X → X → Prop}

/-- Even a single collapse pins a possible coefficient at the unit. -/
theorem rmv_anchor (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e x o)
    (q : rmv_slide Q e o W x e e o) : ∃ a, W e e a ∧ SameRow Q a e := by
  obtain ⟨a,b,p,m,s⟩ := q
  have xa := (an_right w en (ad_axis w m)).mp m
  exact ⟨a,p,an_unique w (an_swap w xa) (an_swap w s)⟩

/-- Test adjointness with x and k both equal to the unit. Compare
    h(v + a e,e) with h(v,e + r y), where r is a unit reading of W.
    Cancelling h(v,e) leaves the unknown coefficient a = h(v,y) r*. -/
theorem rmv_scale (w : rw_marked Q e o f M D P) (pair : rmv_paired Q e o W)
    (ref : W e e i) (st : am_star Q e o i j)
    (p : W v y a) (ra : Aligned Q e a) (h : ap_value Q e o v y b) :
    am_mul Q e o b j a := by
  have g := an_group w
  obtain ⟨u,va⟩ := g.reversible.total v a
  obtain ⟨m,iy,_⟩ := am_total w (am_star_axis w st) y
  obtain ⟨t,em⟩ := g.reversible.total e m
  obtain ⟨c,ve,_⟩ := ap_total w v e
  obtain ⟨d,ca⟩ := g.reversible.total c a
  obtain ⟨l,bj,_⟩ := am_total w h.1 j
  obtain ⟨z,cl⟩ := g.reversible.total c l
  have ue := ap_add w ve (ap_scalar w ra) va ca
  have vt := ah_add_right w ve (ah_right w h st iy bj) em cl
  have left : rmv_slide Q e o W e y v u := ⟨a,a,p,am_one_right w ra,va⟩
  have right : rmv_slide Q e o W y e e t := ⟨i,m,ref,iy,em⟩
  exact am_move w bj am_refl am_refl (g.cancel cl ca (am_rev (pair left right ue vt)))

/-- No totality or linearity assumption is needed to identify an existing
    coefficient after the collapse. A non-axial name cannot act as a scalar. -/
theorem rmv_coefficient (w : rw_marked Q e o f M D P) (pair : rmv_paired Q e o W)
    (en : IntrinsicSum Q e x o) (atneg : rmv_slide Q e o W x e e o)
    (p : W v y a) (ra : Aligned Q e a) : ap_value Q e o v y a := by
  obtain ⟨i,ref,ie⟩ := rmv_anchor w en atneg
  have ie' := am_star_move w am_star_one (am_rev ie) am_refl
  obtain ⟨b,h,_⟩ := ap_total w v y
  have be := rmv_scale w pair ref ie' p ra h
  exact ap_compat w h am_refl am_refl (am_congr w (am_one_right w h.1) be am_refl am_refl)

end

/-! ## RowAreaCycle -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {p q r s n g : X}
variable {R₀ : X → X → X → X → Prop}

/-- The two channels use the same displacement. Totality and soundness
    suffice even when it returns just one of several names of a row. -/
def raq_move (Q : X → X → Prop) (e o : X) (R₀ : X → X → X → X → Prop) :=
  (∀ x y v, ∃ u, R₀ x y v u) ∧ ∀ {x y v u}, R₀ x y v u → rmv Q e o x y v u

theorem raq_canonical (w : rw_marked Q e o f M D P) :
    raq_move Q e o (rmv Q e o) := ⟨rmv_total w,fun g => g⟩

/-- A common contact keeps the same nonzero coefficient through the
    cycle. Thus this calculation works with either polarity of Q. -/
theorem raq_back (w : rw_marked Q e o f M D P)
    (vk : Q v k) (uk : Q u k) (r : rmv Q e o x k v u) (s : rmv Q e o t k u z) :
    SameRow Q z v ↔ IntrinsicSum Q x t o := by
  obtain ⟨a,b,h,ax,vb⟩ := r
  obtain ⟨c,d,g,ct,ud⟩ := s
  have ae := (ap_contact h).mp vk
  have ca := (ac_level w g.1 h.1 ae).mpr ((ap_contact g).mp uk)
  have at' := am_move w ct ca am_refl am_refl
  have law := an_group w
  obtain ⟨l,xt⟩ := law.reversible.total x t
  obtain ⟨p,al,_⟩ := am_total w h.1 l
  have bd := ag_distrib w xt ax at' al
  have vp := az_rotate w vb bd ud
  have na : ¬ SameRow Q a o := fun h => ra_origin w e ((h e).mp ae)
  have zero := law.reversible.zero law.origin v
  constructor
  · intro zv
    have po := law.cancel vp zero.2 zv
    exact (ag_rows w am_refl am_refl ((am_zero w al).mp po |>.resolve_left na)).mp xt
  intro s
  have po := (am_zero w al).mpr (.inr (law.single xt s))
  exact law.single ((ag_rows w am_refl po am_refl).mp vp) zero.2

theorem raq_cycle (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀) :
    rf_cycle Q R₀ x t ↔ IntrinsicSum Q x t o := by
  constructor
  · rintro ⟨_,_,_,_,vk,uk,m,n,h⟩
    exact (raq_back w vk uk (r.2 m) (r.2 n)).mp h
  intro xt
  obtain ⟨k,nk,q⟩ := rsl_perp w x
  obtain ⟨v,kv⟩ := (ag_classify w k).resolve_left nk
  have vk := w.1 _ _ kv
  obtain ⟨u,m⟩ := r.1 x k v
  have uk : Q u k := by
    obtain ⟨a,b,h,ax,s⟩ := r.2 m
    have xo : Same Q k x o := fun z rz =>
      ⟨fun p => (q z rz p).elim,fun p => (ra_origin w z p).elim⟩
    have bo := ad_compare w nk ax (am_zero_right w h.1) xo
    have g := an_group w
    have vu : Same Q k u v := g.reversible.compatible nk
      (fun _ _ => Iff.rfl) bo s (g.reversible.zero g.origin v).2
    exact (vu k (.inl rfl)).mpr vk
  obtain ⟨z,n⟩ := r.1 t k u
  exact ⟨k,v,u,z,vk,uk,m,n,(raq_back w vk uk (r.2 m) (r.2 n)).mpr xt⟩

end

/-! ## RowProbe -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P U : X → X → Prop}
variable {p q r s n g : X}
variable {Z : X → X → X → X → Prop}

/-- An arbitrary family of maps. As the first label varies, the change
    respects directional comparisons. At the blank label it fixes the input.
    Exchange of labels is tested only by contact, without comparing scalars. -/
def rpb_test (Q : X → X → Prop) (o : X) (Z : X → X → X → X → Prop) :=
  (∀ x y v, ∃ u, Z x y v u) ∧
  (∀ {k x a y v u b}, ¬ Origin Q k → Z x y v u → Z a y v b →
    Same Q k x a → Same Q k u b) ∧
  (∀ {y v u}, Z o y v u → SameRow Q u v) ∧
  (∀ {x y v k u t}, Z x y v u → Z y x k t → (Q u k ↔ Q v t))

/-- Read the displacement at a single reference label. -/
def rpb_coeff (Q : X → X → Prop) (e : X) (Z : X → X → X → X → Prop) (v y a : X) :=
  ∃ u, Z e y v u ∧ IntrinsicSum Q v a u

theorem rpb_coeff_total (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z) (v y : X) :
    ∃ a, rpb_coeff Q e Z v y a := by
  obtain ⟨u,z⟩ := p.1 e y v
  obtain ⟨a,m⟩ := (an_group w).reversible.onto v u
  exact ⟨a,u,z,m⟩

/-- Subtract the entering point. The resulting map obeys the contact
    characterization of scalar multiplication, including the zero case. -/
theorem rpb_slide (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (c : rpb_coeff Q e Z v y a) (z : Z x y v u) :
    ∃ b, am_mul Q e o a x b ∧ IntrinsicSum Q v b u := by
  have g := an_group w
  let U := fun i j => ∃ t, Z i y v t ∧ IntrinsicSum Q v j t
  have all (i) : ∃ j, U i j := by
    obtain ⟨t,h⟩ := p.1 i y v
    obtain ⟨j,s⟩ := g.reversible.onto v t
    exact ⟨j,t,h,s⟩
  have pass : ∀ {k i j l m}, ¬ Origin Q k → U i l → U j m → Same Q k i j → Same Q k l m := by
    rintro k i j l m nk ⟨d,h,s⟩ ⟨a',h',s'⟩ ij
    exact g.reversible.back nk s s' (p.2.1 nk h h' ij)
  obtain ⟨l,h⟩ := p.1 o y v
  have fix : U o o := ⟨l,h,(ag_rows w am_refl am_refl (p.2.2.1 h)).mpr
    (g.reversible.zero g.origin v).2⟩
  obtain ⟨b,s⟩ := g.reversible.onto v u
  exact ⟨b,(ad_iff w g).mpr ⟨U,all,pass,fix,c,u,z,s⟩,s⟩

theorem rpb_axis (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (c : rpb_coeff Q e Z v y a) : Aligned Q e a := by
  obtain ⟨u,h⟩ := p.1 e y v
  obtain ⟨_,m,_⟩ := rpb_slide w p c h
  exact ad_axis w m

theorem rpb_include (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (z : Z x y v u) : rmv_slide Q e o (rpb_coeff Q e Z) x y v u := by
  obtain ⟨a,c⟩ := rpb_coeff_total w p v y
  obtain ⟨b,m,s⟩ := rpb_slide w p c z
  exact ⟨a,b,c,m,s⟩

/-- Transfer incidence to the displacements, even if the proposed map
    omits some names of its output row. -/
theorem rpb_edge (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (h : rmv_slide Q e o (rpb_coeff Q e Z) x y v u)
    (j : rmv_slide Q e o (rpb_coeff Q e Z) y x k t) : Q u k ↔ Q v t := by
  have same {x y v u b} (m : rmv_slide Q e o (rpb_coeff Q e Z) x y v u)
      (z : Z x y v b) : SameRow Q u b := by
    obtain ⟨a,c,r,n,s⟩ := m
    obtain ⟨d,i,l⟩ := rpb_slide w p r z
    exact (an_group w).single ((ag_rows w am_refl (am_congr w n i am_refl am_refl) am_refl).mp s) l
  obtain ⟨a,g⟩ := p.1 x y v
  obtain ⟨b,l⟩ := p.1 y x k
  exact (same h g k).trans ((p.2.2.2 g l).trans (rw_column w.1 (same j l)).symm)

theorem rpb_level (w : rw_marked Q e o f M D P) : ∃ s, Aligned Q e s ∧ Q s e := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  rcases an_contact w en with h|h
  · exact ⟨e,am_unit,h⟩
  · exact ⟨n,(an_axis w en).1,h⟩

/-- Two entering points admit a common probe whose readings agree
    and miss the contact level. Negating a probe handles coincidence. -/
theorem rpb_join (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (hit : Q s e) (v u : X) :
    ∃ k b d, ¬ Origin Q k ∧ ap_value Q e o v k b ∧ ap_value Q e o u k b ∧
      Aligned Q e d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q b d s := by
  have g := an_group w
  obtain ⟨k,nk,vk⟩ := rsl_join w v u
  obtain ⟨b,ub,_⟩ := ap_total w u k
  have vb := ap_change w ub vk
  obtain ⟨d,rd,db,_⟩ := ah_subtract w rs ub.1
  rcases ag_classify w d with od|⟨j,dj⟩
  · have bs := g.single (g.reversible.zero od b).1 db
    obtain ⟨n,en,_⟩ := g.inverse e
    have rn := (an_axis w en).1
    obtain ⟨t,m,_⟩ := am_total w rn k
    have nt : ¬ Origin Q t := by
      intro ot
      exact nk ((am_is_zero w).mpr (((am_zero w m).mp ((am_is_zero w).mp ot)).resolve_left (an_axis w en).2))
    obtain ⟨a,bn,_⟩ := am_total w ub.1 n
    have va := ah_right w vb (an_self w en) m bn
    have ua := ah_right w ub (an_self w en) m bn
    obtain ⟨r,rr,ra,_⟩ := ah_subtract w rs ua.1
    refine ⟨t,a,r,nt,va,ua,rr,?_,an_swap w ra⟩
    intro ro
    have as' := g.single (g.reversible.zero ((am_is_zero w).mpr ro) a).1 ra
    have ns : ¬ SameRow Q b o := fun bo => g.origin e ((am_trans (am_rev bs) bo e).mp hit)
    exact an_distinct w en ((am_cancel w ns (am_one_right w ub.1) bn).mpr (am_trans bs (am_rev as')))
  · exact ⟨k,b,d,nk,vb,ub,rd,fun h => g.origin j ((h j).mp dj),an_swap w db⟩

theorem rpb_fibre (w : rw_marked Q e o f M D P)
    (nk : ¬ Origin Q k) (ra : Aligned Q e a) : ∃ x, ap_value Q e o x k a := by
  obtain ⟨b,kk,_⟩ := ap_total w k k
  have nb : ¬ SameRow Q b o := fun h => nk ((am_is_zero w).mpr ((ah_anisotropic w kk).mp h))
  obtain ⟨t,tb⟩ := ap_divide w kk.1 ra nb
  obtain ⟨x,tk,_⟩ := am_total w (ad_axis w tb) k
  exact ⟨x,ap_linear w kk tk tb⟩

/-- The unknown coefficients at (v,y) and (u,j) agree if the two
    readings agree and the first coefficient is nonzero. Choose x so
    that the displaced v reaches contact with the common probe k.
    Swapping labels lets the same comparison be read through u. -/
theorem rpb_transfer (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (vy : ap_value Q e o v y a) (uj : ap_value Q e o u j a)
    (c : rpb_coeff Q e Z v y i) (c' : rpb_coeff Q e Z u j l)
    (ni : ¬ SameRow Q i o) : SameRow Q i l := by
  have g := an_group w
  have ri := rpb_axis w p c
  have rl := rpb_axis w p c'
  obtain ⟨s,rs,hit⟩ := rpb_level w
  obtain ⟨k,b,d,nk,vk,uk,rd,nd,bd⟩ := rpb_join w rs hit v u
  obtain ⟨t,ti⟩ := ap_divide w ri rd ni
  have rt := ad_axis w ti
  have nt : ¬ SameRow Q t o := fun h => nd ((am_zero w ti).mpr (.inl h))
  obtain ⟨x,xk⟩ := rpb_fibre w nk rt
  obtain ⟨m,ix,_⟩ := am_total w ri x
  obtain ⟨r,vm⟩ := g.reversible.total v m
  have rk := ap_add w vk (ap_linear w xk ix (ah_reverse w ri ti)) vm bd
  have left : rmv_slide Q e o (rpb_coeff Q e Z) x y v r := ⟨i,m,c,ix,vm⟩
  obtain ⟨n,cn⟩ := rpb_coeff_total w p k x
  have rn := rpb_axis w p cn
  obtain ⟨ny,ny' ,_⟩ := am_total w rn y
  obtain ⟨nj,nj' ,_⟩ := am_total w rn j
  obtain ⟨ky,addY⟩ := g.reversible.total k ny
  obtain ⟨kj,addJ⟩ := g.reversible.total k nj
  have revY : rmv_slide Q e o (rpb_coeff Q e Z) y x k ky := ⟨n,ny,cn,ny',addY⟩
  have revJ : rmv_slide Q e o (rpb_coeff Q e Z) j x k kj := ⟨n,nj,cn,nj',addJ⟩
  obtain ⟨nn,_,star,_⟩ := am_star_total w rn
  obtain ⟨an',prod,_⟩ := am_total w vy.1 nn
  obtain ⟨val,sum⟩ := g.reversible.total b an'
  have vky := ah_add_right w vk (ah_right w vy star ny' prod) addY sum
  have ukj := ah_add_right w uk (ah_right w uj star nj' prod) addJ sum
  have vk' := (rpb_edge w p left revY).mp ((ap_contact rk).mpr hit)
  have uk' := (ap_contact ukj).mpr ((ap_contact vky).mp vk')
  obtain ⟨z,lx,_⟩ := am_total w rl x
  obtain ⟨q,uz⟩ := g.reversible.total u z
  have right : rmv_slide Q e o (rpb_coeff Q e Z) x j u q := ⟨l,z,c',lx,uz⟩
  have qk := (rpb_edge w p right revJ).mpr uk'
  obtain ⟨d',tl,_⟩ := am_total w rt l
  obtain ⟨s',bd'⟩ := g.reversible.total b d'
  have qs := ap_add w uk (ap_linear w xk lx (ah_reverse w rl tl)) uz bd'
  have ss' := am_rev ((ac_level w qs.1 rs hit).mpr ((ap_contact qs).mp qk))
  exact (am_cancel w nt ti tl).mpr (g.cancel bd bd' ss')

theorem rpb_same (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (vy : ap_value Q e o v y a) (uj : ap_value Q e o u j a)
    (c : rpb_coeff Q e Z v y i) (c' : rpb_coeff Q e Z u j l) : SameRow Q i l := by
  rcases ag_classify w i with oi|⟨k,h⟩
  · rcases ag_classify w l with ol|⟨k,h⟩
    · exact am_trans ((am_is_zero w).mp oi) (am_rev ((am_is_zero w).mp ol))
    exact am_rev (rpb_transfer w p uj vy c' c (fun r => ra_origin w k ((r k).mp h)))
  exact rpb_transfer w p vy uj c c' (fun r => ra_origin w k ((r k).mp h))

/-- Before any collapse, the displacement coefficient must be the
    pairing multiplied by the adjoint of the reading at the two units.
    Take u with first coordinate s - a t and second coordinate 1.
    With j = a* f we have h(u,j) = a, and h(u,e + r j) = s.
    The contact exchange thus pins the unknown coefficient at (u,j). -/
theorem rpb_scale (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (ref : rpb_coeff Q e Z e e r) (st : am_star Q e o r t)
    (c : rpb_coeff Q e Z v y i) (vy : ap_value Q e o v y a) : am_mul Q e o a t i := by
  have g := an_group w
  have rt := am_star_axis w (am_star_rev w st)
  obtain ⟨s,rs,hit⟩ := rpb_level w
  obtain ⟨d,prod,_⟩ := am_total w vy.1 t
  obtain ⟨m,rm,md,_⟩ := ah_subtract w rs (am_closed w prod rt)
  obtain ⟨u,mf⟩ := g.reversible.total m f
  obtain ⟨ue,uf⟩ := ap_coordinates w mf am_one_left rm
  obtain ⟨a',ra',_,aa',_⟩ := am_star_total w vy.1
  obtain ⟨j,af,_⟩ := am_total w ra' f
  have uj := ah_right w uf aa' af am_one_left
  obtain ⟨k,ck⟩ := rpb_coeff_total w p u j
  have rk := rpb_axis w p ck
  have ik := rpb_same w p vy uj c ck
  obtain ⟨z,rj,_⟩ := am_total w (am_star_axis w st) j
  obtain ⟨z',ez⟩ := g.reversible.total e z
  have right : rmv_slide Q e o (rpb_coeff Q e Z) j e e z' := ⟨r,z,ref,rj,ez⟩
  have uz := ah_add_right w ue (ah_right w uj st rj prod) ez md
  obtain ⟨q,uk⟩ := g.reversible.total u k
  have left : rmv_slide Q e o (rpb_coeff Q e Z) e j u q := ⟨k,k,ck,am_one_right w rk,uk⟩
  have qe := (rpb_edge w p left right).mpr ((ap_contact uz).mpr hit)
  obtain ⟨s',mk⟩ := g.reversible.total m k
  have qs := ap_add w ue (ap_scalar w rk) uk mk
  have ss' := am_rev ((ac_level w qs.1 rs hit).mpr ((ap_contact qs).mp qe))
  exact am_move w prod am_refl am_refl (am_trans (g.cancel md mk ss') (am_rev ik))

theorem rpb_scalar (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z) :
    ∃ r, am_star Q e o r r ∧
      ∀ {v y i a}, rpb_coeff Q e Z v y i → ap_value Q e o v y a → am_mul Q e o a r i := by
  obtain ⟨r,ref⟩ := rpb_coeff_total w p e e
  obtain ⟨t,_,st,_⟩ := am_star_total w (rpb_axis w p ref)
  have et := rpb_scale w p ref st ref (ap_scalar w am_unit)
  have rr := am_star_move w st am_refl (am_congr w am_one_left et am_refl am_refl)
  exact ⟨r,rr,fun c h => rpb_scale w p ref rr c h⟩

/-- Exchanging contact tests alone supplies adjointness of the full
    pairing. This implication does not require any prescribed collapse. -/
theorem rpb_adj (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z) :
    rmv_paired Q e o (rpb_coeff Q e Z) := by
  rintro x y v k u t a b ⟨i,j,c,ix,vj⟩ ⟨l,m,g,ly,km⟩ pa pb
  obtain ⟨r,rr,scale⟩ := rpb_scalar w p
  obtain ⟨d,vy,_⟩ := ap_total w v y
  obtain ⟨n,kx,_⟩ := ap_total w k x
  obtain ⟨s,xk,_⟩ := ap_total w x k
  obtain ⟨h,rs,_⟩ := am_total w (am_star_axis w rr) s
  have lh := am_anti w (ah_symmetric w kx xk) rr (scale g kx) rs
  obtain ⟨z,dh,_⟩ := am_total w vy.1 h
  have jk := ap_linear w xk ix (am_compose w (scale c vy) rs dh)
  have vm := ah_right w vy lh ly dh
  obtain ⟨q,vk,_⟩ := ap_total w v k
  obtain ⟨f',qz⟩ := (an_group w).reversible.total q z
  exact am_trans (ap_unique w pa (ap_add w vk jk vj qz))
    (ap_unique w (ah_add_right w vk vm km qz) pb)

end

/-! ## RowAreaRule -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {p q r s n g : X}
variable {R₀ : X → X → X → X → Prop}

/-- Check totality, projection transport, the blank input, and contact
    exchange. Any displacement undoing the marked displacement on a
    shared contact must send the mark to the blank row at that mark. -/
def rax_rule (Q : X → X → Prop) (e o : X) (R₀ : X → X → X → X → Prop) :=
  rpb_test Q o R₀ ∧ ∀ n z, rf_cycle Q R₀ e n → R₀ n e e z → Origin Q z

/-- The return test in the rule is never vacuous. This implication
    precedes calibration and does not assume a nonzero response. -/
theorem rax_cycle (w : rw_marked Q e o f M D P) (p : rpb_test Q o R₀)
    (xt : IntrinsicSum Q x t o) : rf_cycle Q R₀ x t := by
  obtain ⟨k,nk,q⟩ := rsl_perp w x
  obtain ⟨v,kv⟩ := (ag_classify w k).resolve_left nk
  have vk := w.1 _ _ kv
  obtain ⟨u,m⟩ := p.1 x k v
  obtain ⟨a,b,c,ax,vb⟩ := rpb_include w p m
  have g := an_group w
  have uk : Q u k := by
    have xo : Same Q k x o := fun z rz =>
      ⟨fun hit => (q z rz hit).elim,fun hit => (g.origin z hit).elim⟩
    have bo := ad_compare w nk ax (am_zero_right w (ad_axis w ax)) xo
    have uv : Same Q k u v := g.reversible.compatible nk
      (fun _ _ => Iff.rfl) bo vb (g.reversible.zero g.origin v).2
    exact (uv k (.inl rfl)).mpr vk
  obtain ⟨z,h⟩ := p.1 t k u
  obtain ⟨i,j,d,it,uj⟩ := rpb_include w p h
  obtain ⟨l,vl,_⟩ := ap_total w v k
  obtain ⟨r,ur,_⟩ := ap_total w u k
  have rl := (ac_level w ur.1 vl.1 ((ap_contact vl).mp vk)).mpr ((ap_contact ur).mp uk)
  have ia := rpb_same w p (ap_compat w ur am_refl am_refl rl) vl d c
  have bj := ag_distrib w xt ax (am_move w it ia am_refl am_refl)
    (am_zero_right w (ad_axis w ax))
  exact ⟨k,v,u,z,vk,uk,m,h,g.single (az_rotate w vb bj uj) (g.reversible.zero g.origin v).2⟩

/-- A relational return at a single mark fixes the displacement
    simultaneously at all inputs. -/
theorem rax_force (w : rw_marked Q e o f M D P) (rule : rax_rule Q e o R₀) :
    raq_move Q e o R₀ := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨z,h⟩ := rule.1.1 n e e
  have oz := rule.2 n z (rax_cycle w rule.1 en) h
  obtain ⟨a,c,p,m,s⟩ := rpb_include w rule.1 h
  have hit : rmv_slide Q e o (rpb_coeff Q e R₀) n e e o :=
    ⟨a,c,p,m,(ag_rows w am_refl am_refl ((am_is_zero w).mp oz)).mp s⟩
  refine ⟨rule.1.1,?_⟩
  intro x y v u m
  obtain ⟨i,j,b,ix,vj⟩ := rpb_include w rule.1 m
  exact ⟨i,j,rmv_coefficient w (rpb_adj w rule.1) en hit b (ad_axis w ix),ix,vj⟩

theorem rax_rule_of_move (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀) :
    rax_rule Q e o R₀ := by
  refine ⟨⟨r.1,?_,?_,?_⟩,?_⟩
  · intro k x a y v u b nk h j sa
    obtain ⟨i,m,p,ix,vm⟩ := r.2 h
    obtain ⟨l,t,q,la,vt⟩ := r.2 j
    have ia := am_move w la (ap_unique w q p) am_refl am_refl
    exact (an_group w).reversible.compatible nk (fun _ _ => Iff.rfl)
      (ad_compare w nk ix ia sa) vm vt
  · intro y v u h
    obtain ⟨i,b,_,io,vb⟩ := r.2 h
    have ob := (am_is_zero w).mpr ((am_zero w io).mpr (.inr am_refl))
    exact (an_group w).single vb ((an_group w).reversible.zero ob v).2
  · intro x y v k u t h j
    obtain ⟨a,p,_⟩ := ap_total w u k
    obtain ⟨b,q,_⟩ := ap_total w v t
    exact (ap_contact p).trans ((rmv_adj w (r.2 h) (r.2 j) p q e).trans (ap_contact q).symm)
  intro n z cyc h
  have en := (raq_cycle w r).mp cyc
  exact (am_is_zero w).mpr (rmv_unique w (r.2 h) (rmv_collapse w en))

end

/-! ## RowWedge -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

/-- Oriented area in the recovered frame. The coordinate readings and
    both products may use any representatives of their rows. -/
def wa (Q : X → X → Prop) (e f o x y z : X) :=
  ∃ a b c d p q, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
    ap_value Q e o y e c ∧ ap_value Q e o y f d ∧
    am_mul Q e o a d p ∧ am_mul Q e o b c q ∧ IntrinsicSum Q z q p

theorem wa_total (w : rw_marked Q e o f M D P) (x y : X) :
    ∃ z, wa Q e f o x y z := by
  obtain ⟨a,xa,_⟩ := ap_total w x e
  obtain ⟨b,xb,_⟩ := ap_total w x f
  obtain ⟨c,yc,_⟩ := ap_total w y e
  obtain ⟨d,yd,_⟩ := ap_total w y f
  obtain ⟨p,ad,_⟩ := am_total w xa.1 d
  obtain ⟨q,bc,_⟩ := am_total w xb.1 c
  obtain ⟨z,_,zq,_⟩ := ah_subtract w (am_closed w ad yd.1) (am_closed w bc yc.1)
  exact ⟨z,a,b,c,d,p,q,xa,xb,yc,yd,ad,bc,zq⟩

theorem wa_unique (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (k : wa Q e f o x y b) : SameRow Q a b := by
  obtain ⟨_,_,_,_,_,_,xa,xb,yc,yd,ad,bc,s⟩ := h
  obtain ⟨_,_,_,_,_,_,xi,xj,yk,yl,il,jk,t⟩ := k
  have p := am_congr w ad il (ap_unique w xa xi) (ap_unique w yd yl)
  have q := am_congr w bc jk (ap_unique w xb xj) (ap_unique w yc yk)
  exact (an_group w).cancel (an_swap w ((ag_rows w am_refl q p).mp s)) (an_swap w t) am_refl

theorem wa_aligned (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) : Aligned Q e a := by
  obtain ⟨_,_,_,_,_,_,_,_,yc,yd,ad,bc,s⟩ := h
  exact az_diff_axis w (am_closed w bc yc.1) (am_closed w ad yd.1) (an_swap w s)

theorem wa_compat (w : rw_marked Q e o f M D P) (h : wa Q e f o x y z)
    (rx : SameRow Q x u) (ry : SameRow Q y v) (rz : SameRow Q z t) :
    wa Q e f o u v t := by
  obtain ⟨a,b,c,d,p,q,xa,xb,yc,yd,ad,bc,s⟩ := h
  exact ⟨a,b,c,d,p,q,ap_compat w xa rx am_refl am_refl,ap_compat w xb rx am_refl am_refl,
    ap_compat w yc ry am_refl am_refl,ap_compat w yd ry am_refl am_refl,
    ad,bc,(ag_rows w rz am_refl am_refl).mp s⟩

theorem wa_first (w : rw_marked Q e o f M D P) (h : ap_value Q e o x e a) :
    wa Q e f o x f a := by
  have g := an_group w
  obtain ⟨b,xb,_⟩ := ap_total w x f
  obtain ⟨fe,ff⟩ := ap_coordinates w (g.reversible.zero g.origin f).1 am_one_left (am_null w)
  exact ⟨a,b,o,e,a,o,h,xb,fe,ff,am_one_right w h.1,am_zero_right w xb.1,
    (g.reversible.zero g.origin a).2⟩

theorem wa_second (w : rw_marked Q e o f M D P) (h : ap_value Q e o x f b) :
    wa Q e f o e x b := by
  have g := an_group w
  obtain ⟨a,xa,_⟩ := ap_total w x e
  obtain ⟨ee,ef⟩ := ap_coordinates w (g.reversible.zero g.origin e).2
    (am_zero_left (x := f)) am_unit
  exact ⟨e,o,a,b,b,o,ee,ef,xa,h,am_one_left,am_zero_left,(g.reversible.zero g.origin b).2⟩

theorem wa_read (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x f a) : ap_value Q e o x e a := by
  obtain ⟨b,xb,_⟩ := ap_total w x e
  exact ap_compat w xb am_refl am_refl (wa_unique w (wa_first w xb) h)

theorem wa_other (w : rw_marked Q e o f M D P)
    (h : wa Q e f o e x b) : ap_value Q e o x f b := by
  obtain ⟨a,xa,_⟩ := ap_total w x f
  exact ap_compat w xa am_refl am_refl (wa_unique w (wa_second w xa) h)

theorem wa_unit (w : rw_marked Q e o f M D P) : wa Q e f o e f e :=
  wa_first w (ap_scalar w am_unit)

theorem wa_self (w : rw_marked Q e o f M D P) (x : X) : wa Q e f o x x o := by
  have g := an_group w
  obtain ⟨a,xa,_⟩ := ap_total w x e
  obtain ⟨b,xb,_⟩ := ap_total w x f
  obtain ⟨p,ab,_⟩ := am_total w xa.1 b
  exact ⟨a,b,a,b,p,p,xa,xb,xa,xb,ab,ah_reverse w xb.1 ab,(g.reversible.zero g.origin p).1⟩

theorem wa_flip (w : rw_marked Q e o f M D P) (h : wa Q e f o x y a)
    (n : IntrinsicSum Q a b o) : wa Q e f o y x b := by
  obtain ⟨i,j,k,l,p,q,xi,xj,yk,yl,il,jk,s⟩ := h
  have g := an_group w
  exact ⟨k,l,i,j,q,p,yk,yl,xi,xj,ah_reverse w yk.1 jk,ah_reverse w yl.1 il,
    az_rotate w (an_swap w n) s (g.reversible.zero g.origin q).1⟩

theorem wa_scale (w : rw_marked Q e o f M D P) (h : wa Q e f o x y a)
    (p : am_mul Q e o b x u) (q : am_mul Q e o b a c) : wa Q e f o u y c := by
  obtain ⟨i,j,k,l,m,n,xi,xj,yk,yl,il,jk,s⟩ := h
  have rb := ad_axis w p
  obtain ⟨i',bi,_⟩ := am_total w rb i
  obtain ⟨j',bj,_⟩ := am_total w rb j
  obtain ⟨m',bm,_⟩ := am_total w rb m
  obtain ⟨n',bn,_⟩ := am_total w rb n
  exact ⟨i',j',k,l,m',n',ap_linear w xi p bi,ap_linear w xj p bj,yk,yl,
    am_compose w bi il bm,am_compose w bj jk bn,ag_distrib w s q bn bm⟩

/-- Add the two defining determinant equations and reorder summands. -/
theorem wa_collect (w : rw_marked Q e o f M D P)
    (am : IntrinsicSum Q a m i) (bn : IntrinsicSum Q b t j)
    (ab : IntrinsicSum Q a b c) (mn : IntrinsicSum Q m t d)
    (ij : IntrinsicSum Q i j z) : IntrinsicSum Q c d z := by
  have g := an_group w
  obtain ⟨k,mj⟩ := g.reversible.total m j
  have ak := az_rotate w am mj ij
  have bk := az_rotate w bn (an_swap w mn) (an_swap w mj)
  obtain ⟨l,cd⟩ := g.reversible.total c d
  exact (ag_rows w am_refl am_refl (g.assoc ab bk cd ak)).mp cd

theorem wa_add (w : rw_marked Q e o f M D P) (h : wa Q e f o x k a)
    (g : wa Q e f o y k b) (s : IntrinsicSum Q x y u) (t : IntrinsicSum Q a b c) :
    wa Q e f o u k c := by
  obtain ⟨i,j,v,r,p,q,xi,xj,kv,kr,ir,jv,aq⟩ := h
  obtain ⟨l,m,_,_,d,n,yl,ym,kv',kr',lr',mv',bn⟩ := g
  have lr := am_move w lr' am_refl (ap_unique w kr' kr) am_refl
  have mv := am_move w mv' am_refl (ap_unique w kv' kv) am_refl
  have group := an_group w
  obtain ⟨i',il⟩ := group.reversible.total i l
  obtain ⟨j',jm⟩ := group.reversible.total j m
  have ui := ap_add w xi yl s il
  have uj := ap_add w xj ym s jm
  obtain ⟨p',p'r,_⟩ := am_total w ui.1 r
  obtain ⟨q',q'v,_⟩ := am_total w uj.1 v
  exact ⟨i',j',v,r,p',q',ui,uj,kv,kr,p'r,q'v,
    wa_collect w aq bn t (ad_right w group jm jv mv q'v) (ad_right w group il ir lr p'r)⟩

end

/-! ## ReturnArithmeticGeometry -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d l x y w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

/-- The reading at every point is exactly the row of its two coordinates.
    On the scalar axis this same construction reads the input itself. -/
theorem ah_coordinates (w : rw_marked Q e o f M D P) (x : X) :
    ∃ a b, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ∀ y, SameRow Q x y ↔ ap_value Q e o y e a ∧ ap_value Q e o y f b := by
  obtain ⟨a,b,u,ra,_,bf,s⟩ := av_coordinates w x
  obtain ⟨ea,fb⟩ := ap_coordinates w s bf ra
  refine ⟨a,b,ea,fb,?_⟩
  intro y
  constructor
  · exact fun r => ⟨ap_compat w ea r am_refl am_refl,ap_compat w fb r am_refl am_refl⟩
  rintro ⟨l,r⟩
  obtain ⟨c,d,v,rc,_,df,t⟩ := av_coordinates w y
  obtain ⟨ec,fd⟩ := ap_coordinates w t df rc
  exact (av_same w s bf ra t df rc).mpr ⟨ap_unique w l ec,ap_unique w r fd⟩

end

/-! ## RowAreaBase -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d i j k l m x y z w u v : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {r s : X}

/-- Reassociate sums without selecting a representative for a row. -/
theorem raq_medial (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b i) (cd : IntrinsicSum Q c d j)
    (ac : IntrinsicSum Q a c k) (bd : IntrinsicSum Q b d l)
    (ij : IntrinsicSum Q i j m) : IntrinsicSum Q k l m := by
  have r := (an_group w).reversible
  obtain ⟨u,bc⟩ := r.total b c
  obtain ⟨v,ic⟩ := r.total i c
  have av := az_rotate w ab bc ic
  have kv := an_swap w (az_rotate w bc (an_swap w ac) (an_swap w av))
  have vd := an_swap w (az_rotate w (an_swap w cd) (an_swap w ic) (an_swap w ij))
  exact az_rotate w kv bd vd

theorem raq_neg_add (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b o) (cd : IntrinsicSum Q c d o)
    (ac : IntrinsicSum Q a c k) (bd : IntrinsicSum Q b d l) :
    IntrinsicSum Q k l o :=
  raq_medial w ab cd ac bd ((an_group w).reversible.zero (ra_origin w) o).1

theorem raq_cross (w : rw_marked Q e o f M D P)
    (ax : am_mul Q e o a x u) (bx : am_mul Q e o b x v)
    (av : am_mul Q e o a v z) : am_mul Q e o b u z := by
  obtain ⟨i,ab,_⟩ := am_total w (ad_axis w ax) b
  exact az_exchange w ab (ah_reverse w (ad_axis w bx) ab) bx ax av

/-- Comparison with the two marked directions already separates every row. -/
theorem raq_coords (w : rw_marked Q e o f M D P)
    (xe : ap_value Q e o x e a) (xf : ap_value Q e o x f b)
    (ye : ap_value Q e o y e a) (yf : ap_value Q e o y f b) : SameRow Q x y := by
  obtain ⟨i,j,ei,fj,test⟩ := ah_coordinates w x
  exact (test y).mpr ⟨ap_compat w ye am_refl am_refl (ap_unique w xe ei),
    ap_compat w yf am_refl am_refl (ap_unique w xf fj)⟩

/-- Check a linear property of points on the two directions of the plane. -/
theorem raq_span (w : rw_marked Q e o f M D P) (test : X → Prop)
    (te : test e) (tf : test f)
    (scale : ∀ {a x y}, am_mul Q e o a x y → test x → test y)
    (add : ∀ {x y z}, IntrinsicSum Q x y z → test x → test y → test z)
    (x : X) : test x := by
  obtain ⟨a,b,m,ra,_,bf,s⟩ := av_coordinates w x
  exact add s (scale (am_one_right w ra) te) (scale bf tf)

end

/-! ## RowAreaBasis -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {p q r s g : X}

theorem raq_add_two (w : rw_marked Q e o f M D P) (h : wa Q e f o k x a)
    (g : wa Q e f o k y b) (s : IntrinsicSum Q x y u) (t : IntrinsicSum Q a b c) :
    wa Q e f o k u c := by
  have r := an_group w
  obtain ⟨i,ai,_⟩ := r.inverse a
  obtain ⟨j,bj,_⟩ := r.inverse b
  obtain ⟨l,ij⟩ := r.reversible.total i j
  exact wa_flip w (wa_add w (wa_flip w h ai) (wa_flip w g bj) s ij)
    (an_swap w (raq_neg_add w ai bj t ij))

theorem raq_scale_two (w : rw_marked Q e o f M D P) (h : wa Q e f o x y a)
    (p : am_mul Q e o b y u) (q : am_mul Q e o b a c) : wa Q e f o x u c := by
  obtain ⟨i,ai,_⟩ := (an_group w).inverse a
  obtain ⟨j,bj,_⟩ := am_total w (ad_axis w p) i
  exact wa_flip w (wa_scale w (wa_flip w h ai) p bj)
    (an_swap w (ag_distrib w ai q bj (am_zero_right w (ad_axis w p))))

/-- On a basis, the quadratic term vanishes because the two
    increments have a common direction. -/
theorem raq_basis (w : rw_marked Q e o f M D P)
    (me : rmv Q e o x y e u) (mf : rmv Q e o x y f v)
    (xy : ap_value Q e o x y a) (s : IntrinsicSum Q e a q) :
    wa Q e f o u v q := by
  obtain ⟨i,j,ey,ix,ej⟩ := me
  obtain ⟨k,l,fy,kx,fl⟩ := mf
  obtain ⟨b,c,d,rb,rc,cf,bd⟩ := av_coordinates w x
  obtain ⟨p,ib,_⟩ := am_total w ey.1 b
  obtain ⟨r,kc,_⟩ := am_total w fy.1 c
  have g := an_group w
  obtain ⟨m,pr⟩ := g.reversible.total p r
  have eq := ap_unique w (ap_add w
    (ap_linear w ey (am_one_right w rb) (ah_reverse w rb ib))
    (ap_linear w fy cf (ah_reverse w rc kc)) bd pr) xy
  have pa := (ag_rows w am_refl am_refl eq).mp pr
  obtain ⟨t,ep⟩ := g.reversible.total e p
  have tr := an_swap w (az_rotate w (an_swap w pa) (an_swap w ep) (an_swap w s))
  obtain ⟨xe,xf⟩ := ap_coordinates w bd cf rb
  have uf := wa_add w (wa_unit w) (wa_scale w (wa_first w xe) ix ib) ej ep
  have jx := wa_scale w (wa_self w x) ix (am_zero_right w ey.1)
  have ux := wa_add w (wa_second w xf) jx ej (g.reversible.zero g.origin c).2
  exact raq_add_two w uf (raq_scale_two w ux kx kc) fl tr

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
