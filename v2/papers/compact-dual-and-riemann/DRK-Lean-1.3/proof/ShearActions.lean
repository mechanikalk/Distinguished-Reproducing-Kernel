import DirectionalArithmetic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

/-! ## RHEarlyNormalize -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k r t u v x y z : X}
variable {H G A R T : X → X → Prop}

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

end

/-! ## RHEarlyPairLinear -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c i j k l m n p q r s t u x y z : X}
variable {h : X}
variable {R N : X → X → Prop}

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

end

/-! ## RHEarlyPeriod -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f n p q r t u x y z : X}
variable {h : X}
variable {H G R T : X → X → Prop}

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

end

/-! ## RHEarlyScale -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k p r t u x y z : X}
variable {g h : X}
variable {H G A R : X → X → Prop}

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

end

/-! ## RHEarlyExpansion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j p q s t u v x y z : X}
variable {g h : X}
variable {A R T : X → X → Prop}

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

end

/-! ## RHEarlyChange -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j p q t u v x y z : X}
variable {A V R T : X → X → Prop}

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

end

/-! ## RHEarlySeparation -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q D : X → X → Prop}
variable {e o f a b d i j m p q r t u x y z : X}
variable {h : X}
variable {H G A B U R N : X → X → Prop}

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

end

/-! ## RHEarlyBalance -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d j k r t u x y : X}
variable {H G A R T : X → X → Prop}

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

end

/-! ## RHEarlyPlacement -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i k p q r t u v x y z : X}
variable {h : X}
variable {H G A U V R T : X → X → Prop}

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

end

/-! ## RHLiftContact -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b c i j m p q t x y z : X}
variable {h : X}
variable {H G A : X → X → Prop}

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

end

/-! ## RHLiftSquare -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e a b c i j p q r t u v x y z : X}
variable {h : X}
variable {H G A B : X → X → Prop}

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

end

/-! ## RHLocalGlue -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c d k m p q r t u v x y z : X}
variable {h : X}
variable {A R : X → X → Prop}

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

end

/-! ## RHLocalUnit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M : X → X → Prop}
variable {e f a d k m p u v x y z : X}
variable {h : X}
variable {R : X → X → Prop}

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

end

/-! ## RHCheckpoint -/
section
variable {X : Type} {Q : X → X → Prop} {e f : X}

/-- The old step premise already says that the step is total and
    preserves and reflects every directional comparison. -/
theorem checkpoint_step :
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ↔
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    ∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v) := by
  constructor
  · intro rule
    have self (k x : X) := (rule k x x).mp (fun _ _ => Iff.rfl)
    have same (k x u v : X) (xu : LocalStep Q e f x u) (xv : LocalStep Q e f x v) :
        Contact.Agree Q k u v := by
      obtain ⟨_,_,all⟩ := self k x
      exact fun t ht => (all u xu t ht).symm.trans (all v xv t ht)
    constructor
    · intro x
      obtain ⟨u,xu,_⟩ := self e x
      exact ⟨u,xu⟩
    intro k x y u v xu yv
    constructor
    · intro h
      obtain ⟨w,xw,all⟩ := (rule k x y).mp h
      exact fun t ht => (same k x u w xu xw t ht).trans (all v yv t ht)
    intro h
    exact (rule k x y).mpr ⟨u,xu,fun w yw t ht =>
      (h t ht).trans (same k y v w yv yw t ht)⟩
  rintro ⟨total,compare⟩ k x y
  constructor
  · intro h
    obtain ⟨u,xu⟩ := total x
    exact ⟨u,xu,fun v yv => (compare k x y u v xu yv).mp h⟩
  rintro ⟨u,xu,all⟩
  obtain ⟨v,yv⟩ := total y
  exact (compare k x y u v xu yv).mpr (all v yv)

end

/-! ## RHReadingPair -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b i j l m n p q r t u v x y : X}
variable {h : X}
variable {H G : X → X → Prop}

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

end

/-! ## RHEarlyReturn -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f b i j m n p q r t u x y z : X}
variable {H G A R S T : X → X → Prop}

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

end

/-! ## RHEarlyCycle -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q D : X → X → Prop}
variable {e o f a b i j n p q r t u x y : X}
variable {h : X}
variable {H R T : X → X → Prop}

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

end

/-! ## RHLocalKernels -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c k l m p t x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {S : X → X → Prop}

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

end

/-! ## RHCancelSelection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i k l m p q r s t x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {H G B S : X → X → Prop}

/-- Changing the presentation of either graph entry by entry preserves
    the solution. The proof needs no equality of functions. -/
theorem cancel_graph {C B : X → X → X → Prop} (s : rax_solution Q e C B)
    (first : ∀ x y a, K x y a ↔ C x y a) (second : ∀ x y b, L x y b ↔ B x y b) :
    rax_solution Q e K L := by
  obtain ⟨o,f,M,D,P,w,c,b⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,
    fun x y a => (first x y a).trans (c x y a),fun x y a => (second x y a).trans (b x y a)⟩)

/-- Eliminate the frame, the second mark, and the selected blank
    from the expression for the two graphs. The same S appears in
    opposite slots. Even the name of the pole is quantified locally. -/
theorem cancel_equation (s : rax_solution Q e K L) (loop : Q e e) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, IntrinsicSum Q e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
    (∀ x y b, L x y b ↔ ∃ z t o, RawRead Q e y x z ∧ Origin Q o ∧
      IntrinsicSum Q z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))) := by
  intro mul S
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := ra_origin w
  have tests := contact_directions s loop
  obtain ⟨kc,lp⟩ := local_faces w loop tests.2.2.1 k l
  have prod (a x y : X) : am_mul Q e o a x y ↔ mul a x y :=
    contact_multiply tests zero a x y
  have action (z b a : X) :
      (∃ r, ac_shift Q e o z r ∧ am_mul Q e o r b a) ↔ S z b a := by
    constructor
    · rintro ⟨r,⟨c,d,h,p,q⟩,m⟩
      exact ⟨c,d,r,h,(prod _ _ _).mp p,(prod _ _ _).mp q,(prod _ _ _).mp m⟩
    rintro ⟨c,d,r,h,p,q,m⟩
    exact ⟨r,⟨c,d,h,(prod _ _ _).mpr p,(prod _ _ _).mpr q⟩,(prod _ _ _).mpr m⟩
  have blank {i : X} (zi : Origin Q i) : SameRow Q i o :=
    fun t => ⟨fun q => (zi t q).elim,fun q => (zero t q).elim⟩
  constructor
  · intro x y a
    exact (kc x y a).trans (exists_congr (fun z => and_congr Iff.rfl (action z e a)))
  intro x y b
  apply (lp x y b).trans
  constructor
  · rintro ⟨z,t,read,neg,h|⟨h,bo⟩⟩
    · exact ⟨z,t,o,read,zero,neg,.inl ((action _ _ _).mp h)⟩
    exact ⟨z,t,o,read,zero,neg,.inr ⟨(action _ _ _).mp h,fun i q => zero i ((bo i).mp q)⟩⟩
  rintro ⟨z,t,i,read,zi,neg,h⟩
  refine ⟨z,t,read,(ag_rows w am_refl am_refl (blank zi)).mp neg,?_⟩
  rcases h with h|⟨h,zb⟩
  · exact .inl ((action _ _ _).mpr h)
  obtain ⟨r,p,m⟩ := (action _ _ _).mpr h
  exact .inr ⟨⟨r,p,am_move w m am_refl am_refl (blank zi)⟩,blank zb⟩

end

/-! ## RHReadingGeometry -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M : X → X → Prop}
variable {e f a d i j t u x y : X}
variable {h : X}
variable {A U V R S : X → X → Prop}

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

end

/-! ## RHScalarNorm -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a n s : X}

/-- The scalar norm exists at every aligned point. -/
theorem scalar_norm (w : rw_marked Q e o f M D P) (rs : Aligned Q e s) :
    ∃ n, NormAt Q e o s n := by
  obtain ⟨a,_,sa,_⟩ := am_star_total w rs
  obtain ⟨n,sn,_⟩ := am_total w rs a
  exact ⟨n,a,sa,sn⟩

end

/-! ## RHSelfCrossing -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b k t u x y z : X}
variable {h : X}
variable {A : X → X → Prop}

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

end

/-! ## RHSelfDirection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o k p r t u x y z : X}
variable {h : X}
variable {A : X → X → Prop}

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

end

/-! ## RHLiftEquality -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f b d i j k l m t u v x y z : X}
variable {h : X}
variable {A R : X → X → Prop}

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

end

/-! ## RHLiftRecovery -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a k u v x y : X}
variable {A : X → X → Prop}

/-- Even the projection at the reference mark follows from equality
    on return. It is the first entry of a local evaluation. -/
theorem lift_at_mark (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  intro x
  obtain ⟨_,_,_,_,_,a,_,_,_,ea,xa,_⟩ := (lift_equality.mp eq).1 x
  exact ⟨a,ea,xa⟩

end

/-! ## RHLiftSeparation -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d k p q t u v x y z : X}
variable {h : X}
variable {A R : X → X → Prop}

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

end

/-! ## RHLiftProxy -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b j k p q r t u v x y z : X}
variable {h : X}
variable {A R : X → X → Prop}

/-- The preimage of k sees f. It is silent in the entire direction
    of k because every relevant test is reached by a paired change. -/
theorem lift_partner (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (ke : Q k e) :
    ∃ u, Q u f ∧ sx_quiet Q k u := by
  obtain ⟨u,uk⟩ := rot.1.right k
  refine ⟨u,(rot.1.edge uk fe).mpr ke,?_⟩
  intro t kt ut
  obtain ⟨_,_,p,h⟩ := early_line_motion sym loop zero rot fe run cover ke (rw_align kt)
    (fun z => z u (sym _ _ ut))
  obtain ⟨j,ju⟩ := p.2.1.2.1 u
  have jk := (sc_swap sym p).2.2 ju h |>.mpr ut
  exact rot.2 u k uk j (total_aligned_flip ((p.2.1.2.2 ju u).mpr am_unit)) jk

/-- Match any transverse reading by a row silent at k. No reading
    of the pair (k,y) is necessary to do this. -/
theorem lift_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (project : ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) (ke : Q k e) (y : X) :
    ∃ r, Same Q f r y ∧ Same Q k r o := by
  obtain ⟨b,fb,yb⟩ := lift_at_other sym rot fe project y
  have by' := (frame_directional sym).mp yb
  rcases lift_other sym loop run rot fe fb with z|⟨_,_,p,h⟩
  · exact ⟨o,fun t ft => ⟨fun q => (zero t q).elim,fun q => (z t ((by' t ft).mp q)).elim⟩,
      fun _ _ => Iff.rfl⟩
  obtain ⟨u,uf,quiet⟩ := lift_partner sym loop run rot fe zero cover ke
  obtain ⟨r,ur⟩ := p.1.1 u
  have rb := hs_pair_same sym (rb_shift_back p) ur h
    (rb_shift_meet sym uf ((rot.1.edge fe fe).mpr loop))
  have miss := oc_quiet sym p ur quiet
  exact ⟨r,fun t ft => (rb t ft).trans (by' t ft).symm,
    fun t kt => ⟨fun h => (miss t kt h).elim,fun h => (zero t h).elim⟩⟩

/-- Move a silent row onto the requested row by changing its first
    reading. The blank moves along the unit axis. Their agreement at
    k survives, supplying the requested representative on that axis. -/
theorem lift_proxy (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ k, Q k e → ∀ y, ∃ a, Aligned Q e a ∧ Same Q k y a := by
  obtain ⟨o,zero,oe⟩ := lift_blank sym loop run rot fe eq
  have cover := lift_cover sym loop run rot fe eq
  have travel := lift_travel sym loop run rot fe zero cover (lift_step sym eq) oe
  have project := lift_at_mark eq
  intro k ke y
  obtain ⟨r,ry,ro⟩ := lift_silent sym loop run rot fe zero cover project ke y
  obtain ⟨a,ea,ra⟩ := project r
  obtain ⟨b,eb,yb⟩ := project y
  obtain ⟨_,move,ab⟩ := travel a b (frame_direction.mp ea) (frame_direction.mp eb)
  obtain ⟨u,ru⟩ := move.1 r
  obtain ⟨v,ov⟩ := move.1 o
  have ub := (frame_directional sym).mpr (move.2.1 (fun z => z e loop) ru ab
    ((frame_directional sym).mp ra))
  have same : Same Q f u y := fun t ft => (move.2.2 ru t ft).symm.trans (ry t ft)
  have row := lift_two_axes eq u y
    (fun t et => (ub t et).trans (yb t et).symm) ((frame_directional sym).mpr same)
  have ev := (cover v).resolve_left (fun ⟨t,ft,vt⟩ => zero t ((move.2.2 ov t ft).mpr vt))
  have uv := move.2.1 (fun z => z e ke) ru ov ro
  exact ⟨v,ev,fun t kt => (row t).symm.trans (uv t kt)⟩

end

/-! ## RHLiftDetect -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k p q t u v x y z : X}
variable {h : X}
variable {H G A B R : X → X → Prop}

/-- A representative on the unit axis gives either an actual hit
    or a proof that no paired change can give a hit. -/
theorem lift_decide_unit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (proxy : ∀ k, Q k e → ∀ y, ∃ a, Aligned Q e a ∧ Same Q k y a)
    (ke : Q k e) (y : X) : (∃ H G i, sc_pair Q H G ∧ H k i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H k i → ¬ Q i y) := by
  obtain ⟨a,ea,ya⟩ := proxy k ke y
  rcases contact_reach sym loop run ea with z|⟨_,_,p,h⟩
  · right
    intro H G i q ki iy
    exact z i (((frame_directional sym).mpr ya i
      (frame_direction.mpr (q.1.aligned ki))).mp (sym _ _ iy))
  obtain ⟨i,ki⟩ := p.2.1.1 k
  have ai := (p.2.2 h ki).mp (sym _ _ ke)
  have yi := ((frame_directional sym).mpr ya i
    (frame_direction.mpr (p.2.1.aligned ki))).mpr ai
  exact .inl ⟨_,_,i,sc_swap sym p,ki,sym _ _ yi⟩

/-- Moving along the direction does not change detectability. -/
theorem lift_decide_along (p : sc_pair Q A B) (uk : A u k)
    (h : (∃ H G i, sc_pair Q H G ∧ H u i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H u i → ¬ Q i y)) :
    (∃ H G i, sc_pair Q H G ∧ H k i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H k i → ¬ Q i y) := by
  rcases h with ⟨_,_,i,q,ui,iy⟩|miss
  · exact .inl ⟨_,_,i,sc_join (rb_shift_back p) q,⟨u,uk,ui⟩,iy⟩
  exact .inr fun _ _ i q ki => miss _ _ i (sc_join p q) ⟨k,uk,ki⟩

/-- Both alternatives transport through the perpendicular motion.
    No identification of the labels on the two axes is used. -/
theorem lift_decide_across (rot : hs_perp_motion Q R) (ku : R k u) (yv : R y v)
    (h : (∃ H G i, sc_pair Q H G ∧ H u i ∧ Q i v) ∨
      (∀ H G i, sc_pair Q H G → H u i → ¬ Q i v)) :
    (∃ H G i, sc_pair Q H G ∧ H k i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H k i → ¬ Q i y) := by
  rcases h with ⟨_,_,i,q,ui,iv⟩|miss
  · obtain ⟨t,ti⟩ := rot.1.right i
    exact .inl ⟨_,_,t,ir_pair rot.1.flip q,⟨u,i,ku,ti,ui⟩,(rot.1.edge ti yv).mpr iv⟩
  right
  intro H G i q ki iy
  obtain ⟨t,it⟩ := rot.1.left i
  exact miss _ _ t (ir_pair rot.1 q) ⟨k,i,ku,it,ki⟩ ((rot.1.edge it yv).mp iy)

/-- The two available directions suffice to decide detectability
    everywhere. A point off the first axis has a transverse contact. -/
theorem lift_decide_cell (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (k y : X) :
    (∃ H G i, sc_pair Q H G ∧ H k i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H k i → ¬ Q i y) := by
  have decideAt {b : X} (h : Q b e) := lift_decide_unit sym loop run (lift_proxy sym loop run rot fe eq) h
  rcases lift_cover sym loop run rot fe eq k with ⟨t,ft,kt⟩|ek
  · obtain ⟨_,_,p,h⟩ := (lift_other sym loop run rot fe
      (frame_direction.mpr (rw_align ft))).resolve_left (fun z => z k (sym _ _ kt))
    obtain ⟨a,ak⟩ := p.2.1.2.1 k
    have af := (sc_swap sym p).2.2 ak h |>.mpr kt
    obtain ⟨u,au⟩ := rot.1.left a
    obtain ⟨v,yv⟩ := rot.1.left y
    exact lift_decide_along (sc_swap sym p) ak (lift_decide_across rot au yv
      (decideAt ((rot.1.edge au fe).mp af) v))
  rcases contact_reach sym loop run ek with z|⟨_,_,p,h⟩
  · exact .inr fun _ _ _ q ki => (sc_origin q ki).mp z y
  exact lift_decide_along p h (decideAt loop y)

/-- Full opposite return with no projection assumption and no
    identification of a point by its own reading. -/
theorem lift_whole (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) : WholeReading Q e := by
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  obtain ⟨o,zero,_⟩ := lift_blank sym loop run rot fe eq
  refine (raw_whole sym loop).mpr ⟨run,?_⟩
  intro k y
  rcases lift_decide_cell sym loop run rot fe eq k y with ⟨_,_,_,p,h,hit⟩|miss
  · exact lift_detect sym loop off run p h hit
  exact ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ _ p i j ki _ =>
    ⟨fun iy => (miss _ _ i (repeat_paired.mp p) ki iy).elim,
     fun jo => (zero j (sym _ _ jo)).elim⟩,.inl zero⟩

end

/-! ## RHLiftColumn -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b d i j k m n t u v x y : X}
variable {H G A R : X → X → Prop}

/-- A single column suffices. No need to ask for a successful test,
    only to rule out total silence there. -/
theorem lift_column_cycle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (column : ∀ k, Q k e → ¬ (∀ t, Contact.A Q k t → ¬ Q k t)) :
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧ (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) := by
  have whole := lift_whole sym loop run rot fe eq
  have step := lift_step sym eq
  have cover := lift_cover sym loop run rot fe eq
  obtain ⟨o,zero,oe⟩ := lift_blank sym loop run rot fe eq
  obtain ⟨_,d,de,df,_⟩ := step.1 e
  have slide := local_slide sym loop zero rot fe whole cover step oe
  refine ⟨(early_cycle sym loop zero rot fe whole cover (lift_two_axes eq) slide
    ⟨e,oe,am_refl⟩).mp ?_,_,d,step,⟨d,de,df,local_hit sym loop zero rot fe de df⟩,de⟩
  intro x a xe read blank
  have same := (frame_directional sym).mpr (early_diag_silent sym loop blank rot fe run cover xe read)
  exact column x xe (fun t xt hit => blank t ((same t xt).mp hit))

/-- Forward route from the tests on directions and readings. No
    global projection, chart or common-contact witness is an input. -/
theorem lift_column (rest : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (column : ∀ k, Q k e → ¬ (∀ t, Contact.A Q k t → ¬ Q k t)) : DirectionTests Q e := by
  obtain ⟨sym,loop,roots,_,f,rot,fe,eq⟩ := rest
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  have whole := lift_whole sym loop run rot fe eq
  obtain ⟨cycle,_,_,m,fy,ye⟩ := lift_column_cycle sym loop run rot fe eq column
  obtain ⟨sep,move⟩ := early_orbit loop cycle
  obtain ⟨j,ej⟩ := rot.1.left e
  exact early_recover sym loop whole (contact_transport rot.1) fe ej ((rot.1.edge ej ej).mp loop)
    (fun x u xu y yx => rot.2 x u xu y (frame_direction.mp yx)) (lift_two_axes eq)
    m fy ye sep move

end

/-! ## RHSelfCriterion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a i k p r x : X}
variable {h : X}
variable {A : X → X → Prop}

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

end

/-! ## RHSelfProjection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b k q t u v x z : X}
variable {h : X}
variable {A : X → X → Prop}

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

end

/-! ## RHLiftCriterion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f a k t u v x y : X}
variable {K L : X → X → X → Prop} {h : X}
variable {H G A R S : X → X → Prop}

/-- One application of (6), with its first input fixed at the unit,
    supplies the internal contact. -/
theorem lift_unit_contact (sym : ∀ x y, Q x y → Q y x)
    (equal : ∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) :
    ∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t := by
  intro k ke
  obtain ⟨a,ka,_,ak⟩ := (equal e k).mp (sym _ _ ke)
  exact ⟨a,ka,sym _ _ ak⟩

/-- Recover each test separately, starting at the earlier solved pair. -/
theorem lift_necessary (h : DirectionTests Q e) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  obtain ⟨sym,loop,whole,R,S,f,_,tr,fe,ej,jj,quiet,both,move,_⟩ := raw_criterion.mp h
  have off : ¬ ∀ t, Contact.A Q e t := fun all => quiet f e fe e (all f) loop
  have run := ((raw_whole sym loop).mp whole).1
  have rot := contact_perp sym loop off run tr ej jj quiet
  have col := lift_unit_contact (e:=e) sym (self_contact_iff.mpr (fun x k _ => self_project h k x))
  exact ⟨sym,loop,col,(lift_square sym loop off).mp run,R,f,rot,fe,
    lift_from_motion sym loop whole rot fe (self_witness w).1 both move⟩

/-- The full criterion has no reading predicate, universal projection,
    prescribed cycle, chart, common-contact witness or chosen arithmetic. -/
theorem lift_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v := by
  refine ⟨fun sol => lift_necessary (contact_direction_iff.mpr sol),?_⟩
  rintro ⟨sym,loop,col,rest⟩
  exact contact_direction_iff.mp (lift_column ⟨sym,loop,rest⟩ (fun k ke miss => by
    obtain ⟨t,kt,hit⟩ := col k ke
    exact miss t kt hit))

end

/-! ## RHSelfReturn -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a p q r t u v x y : X}
variable {h : X}
variable {A : X → X → Prop}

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

end

/-! ## RHShearDiagonal -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b d i j m n p t u x y z : X}
variable {g h : X}
variable {H A R S : X → X → Prop}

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

end

/-! ## RHShearProduct -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b i j m p q t u v x y z : X}
variable {h : X}
variable {H G A : X → X → Prop}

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

end

/-! ## RHShearTest -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b k p q r s t x y z : X}
variable {h : X}
variable {A : X → X → Prop}
variable {U : X → X → X → Prop}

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

end

/-! ## RHShearIdentity -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k l p r s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}
variable {U : X → X → X → Prop}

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

end

/-! ## RHShearOpposite -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l n r t u v x y z : X}
variable {g h : X}
variable {U : X → X → X → Prop}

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

end

/-! ## RHShearRank -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b i j k l n p r s t u v x y z : X}
variable {g h : X}
variable {A R : X → X → Prop}
variable {U : X → X → X → Prop}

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

end

/-! ## RHShearCycle -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M : X → X → Prop}
variable {e f a b i j k l m n p q t u v x y z : X}
variable {H A R S : X → X → Prop}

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

end

/-! ## RHShearCriterion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f a b i j k l m n p q t u v x y z : X}
variable {A R : X → X → Prop}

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

end

/-! ## RHSignedMinor -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c x y z : X}

/-- Reassociate a sum while retaining the name of its result. -/
theorem defect_assoc (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b x) (bc : IntrinsicSum Q b c y) (ay : IntrinsicSum Q a y z) :
    IntrinsicSum Q x c z :=
  an_swap w (az_rotate w (an_swap w bc) (an_swap w ab) (an_swap w ay))

end

/-! ## RHChartArea -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool}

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

end

/-! ## RHBareColumn -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i r t u v x y : X}
variable {h : X}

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

end

/-! ## RHSixClass -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n x y : X}

theorem sign_mul (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q e n o)
    (op : IntrinsicSum Q x y o) : am_mul Q e o n x y := by
  obtain ⟨_,nx,_⟩ := am_total w (az_diff_axis w am_unit (am_null w) neg) x
  exact am_move w nx am_refl am_refl
    (an_unique w (ad_right w (an_group w) neg am_one_left nx am_zero_left) op)

end

/-! ## RHSpinTest -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {a b i m p q s t u v x y z : X}
variable {h : X}
variable {H G : X → X → Prop}

/-- Compare x,u at the marks s,t. A normalized comparison uses a
    contact p of s and a contact q of t with q silent on p's direction.
    This is a predicate on two points. It has no motion parameter. -/
def TurnAt (Q : X → X → Prop) (s t x u : X) :=
  sx_quiet Q x u ∧
  (sx_quiet Q t u → sx_quiet Q s x) ∧
  ∀ p q, Q p s → Q q t → sx_quiet Q p q → Contact.Match Q u q p x

/-- Taking the marks themselves as the normalized pair gives
    the comparison at the marks. -/
theorem spin_reference (ss : Q s s) (tt : Q t t) (st : sx_quiet Q s t)
    (xu : TurnAt Q s t x u) : Contact.Match Q u t s x :=
  xu.2.2 s t ss tt st

/-- At the identity change of names the mark test is an ordinary
    equality of contact answers. -/
theorem spin_mark (sym : ∀ x y, Q x y → Q y x)
    (ss : Q s s) (tt : Q t t) (st : sx_quiet Q s t)
    (xu : TurnAt Q s t x u) : Q x s ↔ Q u t := by
  have m := spin_reference ss tt st xu Eq Eq (repeat_paired.mpr (sc_refl Q)) u s rfl rfl
  exact (Iff.intro (sym x s) (sym s x)).trans m.symm

/-- A paired change transports a silent comparison to a silent one,
    with the inverse partner on the second argument. -/
theorem spin_silent (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H G)
    (yp : H y a) (bv : G b v) (silent : sx_quiet Q y v) : sx_quiet Q a b := by
  intro z az bz
  obtain ⟨w,wz⟩ := p.1.1 z
  have za := total_aligned_flip (rw_align az)
  have yw := (p.1.2.2 wz y).mp
    (total_aligned_flip ((p.1.2.2 yp z).mpr za))
  have wb := (p.2.2 wz bv).mp (sym _ _ bz)
  obtain ⟨i,yi,vi⟩ := rw_hit sym (rw_line.mpr yw) (sym _ _ wb)
  exact silent i yi vi

/-- If a paired change of y contacts the first mark, the two
    pointwise tests force the entire contact comparison of x,y. -/
theorem spin_edge (sym : ∀ x y, Q x y → Q y x)
    (ss : Q s s) (tt : Q t t) (st : sx_quiet Q s t)
    (xu : TurnAt Q s t x u) (yv : TurnAt Q s t y v)
    (hit : ∃ H G i, sc_pair Q H G ∧ H y i ∧ Q i s) : Q x y ↔ Q u v := by
  obtain ⟨H,G,p,h,yp,ps⟩ := hit
  obtain ⟨q,qv⟩ := h.2.1.2.1 v
  obtain ⟨b,bs⟩ := h.2.1.2.1 s
  have inv := repeat_paired.mpr (rb_shift_back (sc_swap sym h))
  have by' := sym _ _ ((h.2.2 yp bs).mpr ps)
  have qt := (spin_reference ss tt st yv _ _ inv q b qv bs).mpr by'
  have m := xu.2.2 p q ps qt (spin_silent sym h yp qv yv.1)
  obtain ⟨i,iu⟩ := h.1.2.1 u
  have read := m _ _ (repeat_paired.mpr (rb_shift_back h)) i y iu yp
  exact (Iff.intro (sym x y) (sym y x)).trans (read.symm.trans (h.2.2 iu qv))

end

/-! ## RHSpinAxes -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i k m p q t u v x y z : X}
variable {h : X}
variable {H G A : X → X → Prop}

/-- A silent reading is equivalently silence on all names of (4). -/
theorem spin_quiet (sym : ∀ x y, Q x y → Q y x) :
    sx_quiet Q k x ↔ ∀ t, Contact.A Q k t → ¬ Q x t := by
  refine ⟨?_,fun h t kt => h t (frame_direction.mpr (rw_align kt))⟩
  intro quiet t kt xt
  obtain ⟨a,ka,xa⟩ := rw_hit sym (rw_line.mpr (frame_direction.mp kt)) xt
  exact quiet a ka xa

/-- Silence of e on the second axis implies the reciprocal silence.
    Move any live test on the first axis back to e. -/
theorem spin_reciprocal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e) : sx_quiet Q e f := by
  intro t et ft
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align et)).resolve_left
    (fun z => z f (sym _ _ ft))
  obtain ⟨b,bf⟩ := p.2.1.2.1 f
  exact (spin_quiet sym).mp fe b (frame_direction.mpr ((p.2.1.2.2 bf f).mpr am_unit))
    ((p.2.2 h bf).mpr (sym _ _ ft))

/-- The first projection of f is blank. The blank evaluates to e.
    The construction uses no perpendicular motion. -/
theorem spin_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (fe : sx_quiet Q f e) :
    ∃ o, Origin Q o ∧ LocalStep Q e f o e := by
  obtain ⟨o,eo,fo⟩ := lift_at_mark eq f
  have quiet := (spin_quiet sym).mp (spin_reciprocal sym loop run fe)
  have zero : Origin Q o := by
    rcases contact_reach sym loop run (frame_direction.mp eo) with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have a := frame_direction.mpr ((p.2.1.2.2 ev e).mp am_unit)
    exact (quiet v a ((fo v a).mpr ((p.2.2 h ev).mp loop))).elim
  have oe : Contact.Agree Q f o e := fun t ft =>
    ⟨fun q => (zero t q).elim,fun q => ((spin_quiet sym).mp fe t ft q).elim⟩
  obtain ⟨_,d,de,df,_⟩ := (lift_equality.mp eq).1 e
  exact ⟨o,zero,d,de,df,oe,o,o,e,e,eo,(fun _ _ => Iff.rfl),
    .inr (fun ⟨t,_,ot⟩ => zero t ot),(fun _ _ => Iff.rfl),loop,oe,
    .inl (fun _ => Iff.rfl),(fun _ _ => Iff.rfl),(fun _ _ => Iff.rfl)⟩

/-- Two readings separate rows. The only rows silent in direction f
    are those on the first axis. -/
theorem spin_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (fe : sx_quiet Q f e) :
    sx_quiet Q f x ↔ Contact.A Q e x := by
  have all (a : X) (ea : Contact.A Q e a) : sx_quiet Q f a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
    · exact fun t _ => z t
    exact oc_quiet sym p h fe
  refine ⟨?_,all x⟩
  intro miss
  obtain ⟨a,ea,xa⟩ := lift_at_mark eq x
  have same : Same Q f a x := fun t ft =>
    ⟨fun h => (all a ea t ft h).elim,fun h => (miss t ft h).elim⟩
  have row := lift_two_axes eq a x (fun t et => (xa t et).symm) ((frame_directional sym).mpr same)
  exact frame_direction.mpr (am_along (frame_direction.mp ea) row)

/-- A name passing the first test transfers a positive unit-axis
    reading to the other axis. For a silent reading use reflection
    of silence. Only the first test at x is needed. -/
theorem spin_visible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (ff : Q f f) (fe : sx_quiet Q f e)
    (xu : TurnAt Q f e x u) :
    sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (lift_at_mark eq) u with z|⟨t,et,ut⟩
  · exact .inl (xu.2.1 z)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z u (sym _ _ ut))
  obtain ⟨i,xi⟩ := p.1.1 x
  have m := raw_transpose sym (spin_reference ff loop fe xu)
  exact .inr ⟨_,_,i,p,xi,(m _ _ (repeat_paired.mpr p) t i h xi).mp (sym _ _ ut)⟩

end

/-! ## RHBlankTest -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i k p q r t u v x y z : X}
variable {g h : X}
variable {H G A : X → X → Prop}

/-- Compare a perpendicular answer with every perpendicular pair
    at the two unit contacts. There is no clause for reflection of
    a silent reading. -/
def TestAt (Q : X → X → Prop) (f e x u : X) :=
  sx_quiet Q x u ∧
    ∀ p q, Q p f → Q q e → sx_quiet Q p q → Contact.Match Q u q p x

theorem blank_forget (xu : TurnAt Q f e x u) : TestAt Q f e x u :=
  ⟨xu.1,xu.2.2⟩

theorem blank_total (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∀ x, ∃ u, TestAt Q f e x u := by
  intro x
  obtain ⟨u,xu,_⟩ := (share x x (.inl rfl)).mp (fun _ _ => Iff.rfl)
  exact ⟨u,xu⟩

/-- At the blank, (5) is comparison of the whole row. -/
theorem blank_read (zero : Origin Q o) :
    Contact.Agree Q o x o ↔ Origin Q x := by
  refine ⟨fun same t xt => zero t ((same t (.inr ?_)).mp xt),?_⟩
  · exact fun ⟨a,oa,_⟩ => zero a oa
  exact fun z t _ => ⟨fun q => (z t q).elim,fun q => (zero t q).elim⟩

theorem blank_self (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) :
    TestAt Q f e o o := by
  refine ⟨fun t _ => zero t,?_⟩
  intro p q _ _ _ H G h b i ob _
  have z := (sc_origin (repeat_paired.mp h) ob).mp zero
  exact ⟨fun hit => (z q hit).elim,fun hit => (zero i (sym _ _ hit)).elim⟩

/-- Only the converse of sharing at the blank is needed here. -/
theorem blank_reflect (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (back : ∀ x, (∃ u, TestAt Q f e x u ∧ TestAt Q f e o u) → Contact.Agree Q o x o) :
    ∀ t, TestAt Q f e t o → Origin Q t :=
  fun x xo => (blank_read zero).mp (back x ⟨o,xo,blank_self sym zero⟩)

/-- If x is silent at every paired image of f, then each test t
    in the f direction that contacts x would admit the blank.
    At a hypothetical contact the paired image of f must equal t
    as a row, making that image visible at x. -/
theorem blank_hidden (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (miss : ∀ H G a, Contact.Paired Q H G → H f a → ¬ Q a x)
    (ft : Contact.A Q f t) (xt : Q x t) : TestAt Q f e t o := by
  refine ⟨fun z _ => zero z,?_⟩
  intro p q pf _ _ H G r b i ob pi
  have z := (sc_origin (repeat_paired.mp r) ob).mp zero
  refine ⟨fun hit => (z q hit).elim,?_⟩
  intro it
  apply False.elim
  obtain ⟨g,fg⟩ := r.2.1.1 f
  have ig := (r.2.2 pi fg).mp pf
  have tg := (r.2.1.2.2 fg t).mp (local_incidence ft)
  have row := ge_touch (frame_direction.mp tg) (sym _ _ it) (sym _ _ ig)
  exact miss G H g (repeat_paired.mpr (sc_swap sym (repeat_paired.mp r))) fg
    ((row x).mp (sym _ _ xt))

/-- Silence on e excludes a contact after every change of f. -/
theorem blank_unseen (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e)
    (xu : TestAt Q f e x u) (quiet : sx_quiet Q e u) :
    ∀ H G a, Contact.Paired Q H G → H f a → ¬ Q a x := by
  intro H G a r fa ax
  obtain ⟨v,uv⟩ := r.1.1 u
  obtain ⟨b,be⟩ := r.2.1.2.1 e
  have ve := (xu.2 f e ff loop fe H G r v a uv fa).mpr ax
  exact (spin_quiet sym).mp quiet b ((r.2.1.2.2 be e).mpr (.inl (fun _ => Iff.rfl)))
    ((r.2.2 uv be).mpr ve)

/-- Reflection of a silent reading follows from the test at the
    blank. No whole-table geometry, steps or motion is needed. -/
theorem blank_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e) (zero : Origin Q o)
    (back : ∀ t, TestAt Q f e t o → Origin Q t)
    (xu : TestAt Q f e x u) (quiet : sx_quiet Q e u) : sx_quiet Q f x := by
  have miss := blank_unseen sym loop ff fe xu quiet
  intro t ft xt
  exact back t (blank_hidden sym zero miss (frame_direction.mpr (rw_align ft)) xt)
    x (sym _ _ xt)

/-- At fixed marks the two predicates coincide on every pair. -/
theorem blank_test (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e) (zero : Origin Q o)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) (x u : X) :
    TestAt Q f e x u ↔ TurnAt Q f e x u := by
  have back := blank_reflect sym zero (fun t h => (share o t (.inr zero)).mpr h)
  exact ⟨fun xu => ⟨xu.1,blank_silent sym loop ff fe zero back xu,xu.2⟩,blank_forget⟩

end

/-! ## RHBlankAccess -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k p q r s t u v x y z : X}
variable {g h : X}
variable {H G A : X → X → Prop}

/-- A point sharing a blank output with a blank has no contacts. -/
theorem blank_output (sym : ∀ x y, Q x y → Q y x) (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u))
    (xu : TestAt Q f e x u) (z : Origin Q u) : Origin Q x :=
  blank_reflect sym z (fun t h => (share u t (.inr z)).mpr h) x xu

/-- The answer at e cannot be blank. Its silence in the direction of
    e supplies a point outside that direction and a blank projection. -/
theorem blank_start (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    Contact.Reproduce Q e ∧ ∃ o, Origin Q o := by
  obtain ⟨j,ej⟩ := blank_total share e
  have quiet := (spin_quiet sym).mp ej.1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => blank_output sym share ej (fun t => quiet t (all t)) e loop
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨o,eo,jo⟩ := lift_at_mark eq j
  refine ⟨run,o,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp eo) with z|⟨_,_,p,h⟩
  · exact z
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have a := frame_direction.mpr (p.2.1.aligned ev)
  exact (quiet v a ((jo v a).mpr ((p.2.2 h ev).mp loop))).elim

/-- A live point of the second direction cannot be excluded
    from all paired changes of its mark. This is double negation. -/
theorem blank_access (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (back : ∀ t, TestAt Q f e t o → Origin Q t) : ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft live miss
  apply live
  apply back
  refine ⟨fun b _ => zero b,?_⟩
  intro p q pf _ _ H G h a i oa pi
  have pair := repeat_paired.mp h
  have z := (sc_origin pair oa).mp zero
  refine ⟨fun aq => (z q aq).elim,?_⟩
  intro it
  obtain ⟨b,bt⟩ := pair.2.1.2.1 t
  have bf := (pair.2.1.2.2 bt f).mpr (frame_direction.mp ft)
  have bp := sym _ _ ((pair.2.2 pi bt).mpr it)
  have fb := ge_touch bf (sym _ _ pf) bp
  obtain ⟨g,fg⟩ := pair.2.1.1 f
  obtain ⟨_,s,sat⟩ := ge_saturate (sc_swap sym pair)
  exact (miss ⟨_,_,s,sat _ _ _ fg (rw_pair_congr (sc_swap sym pair) fg bt fb)⟩).elim

/-- Equal readings on two marks determine a row. In particular
    a point silent in both is blank. -/
theorem blank_both (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
  have row := both x o
    (fun t et => ⟨fun h => ((spin_quiet sym).mp ex t et h).elim,fun h => (zero t h).elim⟩)
    (fun t ft => ⟨fun h => ((spin_quiet sym).mp fx t ft h).elim,fun h => (zero t h).elim⟩)
  exact fun t h => zero t ((row t).mp h)

/-- The two marks do not contact each other. Otherwise both are
    corners and their common row makes the answer at e blank. -/
theorem blank_apart (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (zero : Origin Q o) (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) : ¬ Q f e := by
  intro h
  have row := local_corner sym both h ff loop (sym _ _ h)
  obtain ⟨j,ej⟩ := blank_total share e
  have fj : sx_quiet Q f j := by
    intro t ft
    have et := frame_direction.mpr (total_aligned_flip
      (am_along (total_aligned_flip (rw_align ft)) row))
    exact (spin_quiet sym).mp ej.1 t et
  exact blank_output sym share ej (blank_both sym zero both ej.1 fj) e loop

/-- Any two normalized inputs with a common perpendicular output
    have the same row, by testing at every x. -/
theorem blank_unique (one : ∀ x, ∃ u, TestAt Q f e x u)
    (pf : Q p f) (df : Q d f) (we : Q r e)
    (pw : sx_quiet Q p r) (dw : sx_quiet Q d r) : Contact.Row Q p d := by
  intro x
  obtain ⟨u,xu⟩ := one x
  have id := repeat_paired.mpr (sc_refl Q)
  exact (xu.2 p r pf we pw Eq Eq id u p rfl rfl).symm.trans
    (xu.2 d r df we dw Eq Eq id u d rfl rfl)

end

/-! ## RHBlankStep -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {w e o f a b c d i k p q r t u v x y z : X}
variable {h : X}
variable {H G A N : X → X → Prop}

/-- A blank reading at a contact d of the mark f detects every
    possible b on f. Only double negation of access is required. -/
theorem blank_axis_zero (sym : ∀ x y, Q x y → Q y x)
    (reach : ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t)
    (df : Q d f) (fb : Contact.A Q f b) (miss : sx_quiet Q d b) : Origin Q b := by
  intro t bt
  apply reach b fb (fun z => z t bt)
  rintro ⟨_,_,p,h⟩
  obtain ⟨v,dv⟩ := p.2.1.1 d
  exact (spin_quiet sym).mp miss v (frame_direction.mpr (p.2.1.aligned dv))
    ((p.2.2 h dv).mp (sym _ _ df))

/-- On the blank input the middle point of the unit diagram is
    silent on f and contacts e. The output cannot be blank, since
    then f and the corner would admit this same middle point. -/
theorem blank_step (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (ff : Q f f)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∃ w r, Q w e ∧ sx_quiet Q f w ∧ LocalStep Q e f o r ∧
      sx_quiet Q f r ∧ ¬ Origin Q r := by
  obtain ⟨r,h⟩ := (lift_equality.mp eq).1 o
  have step := h
  obtain ⟨d,de,df,or',a,b,w,u,ea,oa,fb,ab,we,bw,eu,uw,ru⟩ := h
  have projected {a b : X} (z : Origin Q b) (ea : Contact.A Q e a)
      (oa : Contact.Agree Q e b a) : Origin Q a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,x⟩
    · exact z
    obtain ⟨t,et⟩ := p.2.1.1 e
    exact (z t ((oa t (frame_direction.mpr (p.2.1.aligned et))).mpr
      ((p.2.2 x et).mp loop))).elim
  have za := projected zero ea oa
  have reach := blank_access sym zero (fun t h => blank_output sym share h zero)
  have zb := blank_axis_zero sym reach df fb ((spin_quiet sym).mpr
    (fun t dt bt => za t ((ab t dt).mpr bt)))
  have fw : sx_quiet Q f w := (spin_quiet sym).mpr
    (fun t ft wt => zb t ((bw t ft).mpr wt))
  refine ⟨w,r,we,fw,step,(spin_quiet sym).mpr (fun t ft rt => zero t ((or' t ft).mpr rt)),?_⟩
  intro z
  have zu := projected z eu ru
  have dw : sx_quiet Q d w := (spin_quiet sym).mpr fun t dt wt => zu t ((uw t dt).mpr wt)
  have fd := blank_unique (blank_total share) ff df we fw dw
  exact blank_apart sym loop ff zero (lift_two_axes eq) share ((fd e).mpr de)

/-- Scale any live point silent at f to the unique such row
    contacting e. This is independent of perpendicularity of e,f. -/
theorem blank_scale (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (we : Q w e) (fw : sx_quiet Q f w) (fx : sx_quiet Q f x) (live : ¬ Origin Q x) :
    ∃ H G, sc_pair Q H G ∧ H x w := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (lift_at_mark eq) x with ex|⟨t,et,xt⟩
  · exact (live (blank_both sym zero (lift_two_axes eq) ex fx)).elim
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z x (sym _ _ xt))
  obtain ⟨b,bx⟩ := p.2.1.2.1 x
  have be := sym _ _ ((p.2.2 h bx).mpr (sym _ _ xt))
  have q := rb_shift_back (sc_swap sym p)
  have fb := (spin_quiet sym).mp (oc_quiet sym q bx fx)
  have bw := lift_two_axes eq b w ((frame_directional sym).mpr (rb_shift_meet sym be we))
    (fun i fi => ⟨fun a => (fb i fi a).elim,fun a => ((spin_quiet sym).mp fw i fi a).elim⟩)
  obtain ⟨_,r',sat⟩ := ge_saturate q
  exact ⟨_,_,r',sat _ _ _ bx bw⟩

/-- Carry the blank to the middle point. Reflection of (5) survives
    the paired change that transports the original local step. -/
theorem blank_travel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (we : Q w e) (fw : sx_quiet Q f w) (step : LocalStep Q e f o r)
    (fr : sx_quiet Q f r) (live : ¬ Origin Q r) :
    ∃ N, ContactForward Q f N ∧ N o w ∧
      ∀ k x y u v, N x u → N y v → Contact.Agree Q k u v → Contact.Agree Q k x y := by
  obtain ⟨_,_,p,rw⟩ := blank_scale sym loop run zero eq we fw fr live
  obtain ⟨_,q,h,oo⟩ := lift_keep_blank zero p rw
  refine ⟨_,(contact_conjugate sym (lift_step sym eq) q).1,⟨o,r,oo,step,h⟩,?_⟩
  rintro k x y u v ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ same
  have bd := hs_pair_same sym q bu dv ((frame_directional sym).mp same)
  have ac := ((lift_equality.mp eq).2 k a c b d ab cd).mpr ((frame_directional sym).mpr bd)
  exact (frame_directional sym).mpr (hs_pair_same sym (rb_shift_back q) ax cy
    ((frame_directional sym).mp ac))

end

/-! ## RHBlankCross -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop}
variable {w e o f a b i j k m p q t u v x y z : X}
variable {h : X}
variable {H G A N : X → X → Prop}

/-- A contact with the f direction at e would place a live point
    silent at e in contact with v, the answer at f. -/
theorem blank_across (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (ff : Q f f)
    (we : Q w e) (fw : sx_quiet Q f w) (ej : TestAt Q f e e j) (fv : TestAt Q f e f v)
    (p : sc_pair Q H G) (ft : H f t) (et : Q e t) :
    ∃ b, sx_quiet Q e b ∧ Q b v := by
  have vw := (fv.2 f w ff we fw Eq Eq (repeat_paired.mpr (sc_refl Q)) v f rfl rfl).mpr ff
  obtain ⟨_,_,a,vw'⟩ := blank_scale sym loop run zero eq we fw fv.1 (fun z => z w vw)
  obtain ⟨i,ji⟩ := p.1.1 j
  have iw := (ej.2 f w ff we fw _ _ (repeat_paired.mpr p) i t ji ft).mpr (sym _ _ et)
  obtain ⟨b,bi⟩ := a.2.1.2.1 i
  have eb := oc_quiet sym (rb_shift_back (sc_swap sym a)) bi (oc_quiet sym p ji ej.1)
  exact ⟨b,eb,sym _ _ ((a.2.2 vw' bi).mpr (sym _ _ iw))⟩

/-- If z is silent along e and matches q on f, a change carrying
    the blank to w must carry z to the row of q. Any common
    contact v of q and w is then silent against z. -/
theorem blank_cross (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f N) (ow : N o w)
    (back : ∀ k x y u v, N x u → N y v → Contact.Agree Q k u v → Contact.Agree Q k x y)
    (we : Q w e) (qe : Q q e) (wv : Q w v) (qv : Q q v)
    (ez : sx_quiet Q e z) (same : Same Q f z q) : sx_quiet Q v z := by
  obtain ⟨y,zy⟩ := m.1 z
  have zo : Same Q e z o := fun t et =>
    ⟨fun h => (ez t et h).elim,fun h => (zero t h).elim⟩
  have yw := m.2.1 (fun h => h e loop) zy ow zo
  have wq := rb_shift_meet sym we qe
  have yq := both y q
    ((frame_directional sym).mpr (fun t et => (yw t et).trans (wq t et)))
    ((frame_directional sym).mpr (fun t ft => (m.2.2 zy t ft).symm.trans (same t ft)))
  have yv := (yq v).mpr qv
  have test := back v z o y w zy ow ((frame_directional sym).mpr (rb_shift_meet sym yv wv))
  exact (spin_quiet sym).mpr fun t vt zt => zero t ((test t vt).mp zt)

/-- A single contact of q on f would give a paired image of b
    with the same reading there. The previous test forbids this.
    The double negations are eliminated only into False. -/
theorem blank_exclude (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f N) (ow : N o w)
    (back : ∀ k x y u v, N x u → N y v → Contact.Agree Q k u v → Contact.Agree Q k x y)
    (reach : ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t)
    (we : Q w e) (qe : Q q e) (wv : Q w v) (qv : Q q v)
    (eb : sx_quiet Q e b) (bv : Q b v) : sx_quiet Q f q := by
  intro a fa qa
  apply reach a (frame_direction.mpr (rw_align fa)) (fun z => z q (sym _ _ qa))
  rintro ⟨_,_,p,h⟩
  have fb : sx_quiet Q f b := by
    intro i fi bi
    apply reach i (frame_direction.mpr (rw_align fi)) (fun z => z b (sym _ _ bi))
    rintro ⟨_,_,r',k⟩
    have pair := sc_join (rb_shift_back r') p
    obtain ⟨z,bz⟩ := pair.2.1.1 b
    have za := sym _ _ ((pair.2.2 ⟨f,k,h⟩ bz).mp (sym _ _ bi))
    have fz := rsl_read sym (rb_shift_back p) h (rb_shift_meet sym za qa)
    have ez := oc_quiet sym (sc_swap sym pair) bz eb
    have vz := blank_cross sym loop zero both m ow back we qe wv qv ez fz
    have vb := oc_quiet sym (rb_shift_back (sc_swap sym pair)) bz vz
    exact (spin_quiet sym).mp vb v (.inl (fun _ => Iff.rfl)) bv
  exact blank_both sym zero both eb fb v bv

end

/-! ## RHBlankMarks -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {w e o f a b i j k m p q r t u v x y z : X}
variable {h : X}
variable {H G A : X → X → Prop}

/-- If every normalized pair starts in the row of f, every
    point silent at f has the blank as an answer. -/
theorem blank_collapse (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (all : ∀ p q, Q p f → Q q e → sx_quiet Q p q → Contact.Row Q f p)
    (fw : sx_quiet Q f w) : TestAt Q f e w o := by
  refine ⟨fun t _ => zero t,?_⟩
  intro p q pf qe quiet H G h a i oa pi
  have z := (sc_origin (repeat_paired.mp h) oa).mp zero
  have fp := all p q pf qe quiet
  have fi := (h.1.2.2 pi f).mp (.inl (fun t => (fp t).symm))
  exact ⟨fun h => (z q h).elim,fun h => ((spin_quiet sym).mp fw i fi (sym _ _ h)).elim⟩

/-- Perpendicularity is forced. An f-direction contact at e
    collapses every normalized pair to the same two rows, making
    the live middle point of the unit diagram indistinguishable
    from a blank at the test. -/
theorem blank_marks (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (ff : Q f f)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) : sx_quiet Q f e := by
  obtain ⟨w,r,we,fw,step,fr,live⟩ := blank_step sym loop run zero eq ff share
  obtain ⟨_,m,ow,back⟩ := blank_travel sym loop run zero eq we fw step fr live
  have reach := blank_access sym zero (fun t h => blank_output sym share h zero)
  have one := blank_total share
  obtain ⟨v,fv⟩ := one f
  obtain ⟨j,ej⟩ := one e
  have vw := (fv.2 f w ff we fw Eq Eq (repeat_paired.mpr (sc_refl Q)) v f rfl rfl).mpr ff
  intro t ft et
  apply reach t (frame_direction.mpr (rw_align ft)) (fun z => z e (sym _ _ et))
  rintro ⟨_,_,a,h⟩
  obtain ⟨b,eb,bv⟩ := blank_across sym loop run zero eq ff we fw ej fv a h et
  have all : ∀ p q, Q p f → Q q e → sx_quiet Q p q → Contact.Row Q f p := by
    intro p q pf qe pq
    have vq := (fv.2 p q pf qe pq Eq Eq (repeat_paired.mpr (sc_refl Q)) v p rfl rfl).mpr pf
    have fq := blank_exclude sym loop zero (lift_two_axes eq) m ow back reach
      we qe (sym _ _ vw) (sym _ _ vq) eb bv
    have qw := lift_two_axes eq q w ((frame_directional sym).mpr (rb_shift_meet sym qe we))
      ((frame_directional sym).mpr fun i fi =>
        ⟨fun h => (fq i fi h).elim,fun h => (fw i fi h).elim⟩)
    have pw : sx_quiet Q p w := fun i pi wi => pq i pi ((qw i).mpr wi)
    exact blank_unique one ff pf we fw pw
  exact blank_output sym share (blank_collapse sym zero all fw) zero e we

/-- The perpendicularity of the marks and the silent-reading
    implication in the old turn criterion follow from the same
    equality. Both are derived before using a motion. -/
theorem blank_restore (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    sx_quiet Q f e ∧ ∀ x u, TestAt Q f e x u ↔ TurnAt Q f e x u := by
  obtain ⟨run,o,zero⟩ := blank_start sym loop roots eq share
  have fe := blank_marks sym loop run zero eq ff share
  exact ⟨fe,blank_test sym loop ff fe zero share⟩

end

/-! ## RHSpinConjugate -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c i j m p q t u v x y z : X}
variable {h : X}
variable {A B R T : X → X → Prop}

/-- A genuine motion matches every cell in reverse order. The
    inverse partner of each change is derived by conjugation. -/
theorem spin_conjugate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (slide : Slide Q f T) (oe : T o e)
    (xu : R x u) (pq : R p q) : Contact.Match Q u q p x := by
  intro A B h i j ui pj
  have pair := repeat_paired.mp h
  obtain ⟨b,bq⟩ := pair.2.1.2.1 q
  obtain ⟨c,jc⟩ := rot.1.left j
  have row := early_conj_motion sym loop zero rot fe slide oe run pair pj pq jc bq
  exact (pair.2.2 ui bq).symm.trans ((rw_column sym row).symm.trans
    ((rot.1.edge xu jc).symm.trans ⟨sym _ _,sym _ _⟩))

/-- At p contacting f, agreement in the directions of e and p
    suffices. Carry the readings to the transverse direction and
    to a direction contacting e. No placement theorem is needed. -/
theorem spin_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (pf : Q p f) :
    Generation.Separates Q e p := by
  intro x y a b
  obtain ⟨u,xu⟩ := rot.1.left x
  obtain ⟨v,yv⟩ := rot.1.left y
  obtain ⟨c,pc⟩ := rot.1.left p
  obtain ⟨j,ej⟩ := rot.1.left e
  have live : ¬ Origin Q j := fun z => (rot.1.origin ej).mpr z e loop
  have miss : Same Q e j o := fun t et =>
    ⟨fun h => (rot.2 e j ej t (total_aligned_flip (rw_align et)) (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  obtain ⟨_,_,r',fj⟩ := local_transverse sym loop zero rot fe run cover live miss
  have same := rsl_read sym (rb_shift_back r') fj (hs_turn_same rot.1 ej xu yv a)
  exact (ir_push_row rot.1 xu yv).mpr
    (early_separate_f sym loop zero rot fe run cover slide oe ((rot.1.edge pc fe).mp pf)
      same (hs_turn_same rot.1 pc xu yv b))

/-- A normalized pair determines the actual image up to its row.
    The contact with e fixes the scale on the silent direction. -/
theorem spin_normal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (pf : Q p f)
    (qe : Q q e) (quiet : sx_quiet Q p q) (pc : R p c) : Contact.Row Q c q := by
  have first := rb_shift_meet sym ((rot.1.edge pc fe).mp pf) qe
  have other : Same Q p c q := fun t pt =>
    ⟨fun h => (rot.2 p c pc t (total_aligned_flip (rw_align pt)) (sym _ _ h)).elim,
      fun h => (quiet t pt h).elim⟩
  exact spin_separate sym loop zero rot fe run cover slide oe pf first other

/-- Every actual image passes the first test. -/
theorem spin_first (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (xu : R x u) :
    TurnAt Q f e x u := by
  refine ⟨fun t xt ut => rot.2 x u xu t (total_aligned_flip (rw_align xt)) (sym _ _ ut),
    fun miss => rr_quiet rot.1.flip fe xu miss,
    ?_⟩
  intro p q pf qe pq
  obtain ⟨c,pc⟩ := rot.1.left p
  have row := spin_normal sym loop zero rot fe run cover slide oe pf qe pq pc
  have m := spin_conjugate sym loop zero rot fe run slide oe xu pc
  exact fun A B h i j ui pj => (rw_column sym row).symm.trans (m A B h i j ui pj)

end

/-! ## RHSpinEdge -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f i j k p q t u v x y z : X}
variable {h : X}
variable {H G A : X → X → Prop}

/-- Each test in the second direction is blank or reached by a
    paired change. No square or transitivity test at f is supplied. -/
theorem spin_reach (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft
  obtain ⟨u,tu⟩ := one t
  rcases spin_visible sym loop run eq ff fe tu with miss|⟨_,_,i,p,h,hit⟩
  · have et := (spin_axis sym loop run eq fe).mp miss
    rcases contact_reach sym loop run (frame_direction.mp et) with z|⟨_,_,p,h⟩
    · exact .inl z
    have af := (p.1.2.2 h f).mpr (frame_direction.mp ft)
    exact ((spin_quiet sym).mp fe e (frame_direction.mpr af) loop).elim
  have fi := (p.1.2.2 h f).mp (frame_direction.mp ft)
  have row := ge_touch (total_aligned_flip fi) hit ff
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact .inr ⟨_,_,rb_shift_back q,sat _ _ _ h row⟩

/-- The second mark for the next test is supplied by evaluation of e.
    No initial rule assigns it a partner. -/
theorem spin_next (loop : Q e e)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) :
    ∃ j, TurnAt Q f e e j ∧ Q j j ∧
      ∀ x, ∃ u, TurnAt Q f e x u ∧ Contact.Match Q u j e x := by
  obtain ⟨j,ej,more⟩ := total e
  refine ⟨j,ej,(more j ej Eq Eq (repeat_paired.mpr (sc_refl Q)) j e rfl rfl).mpr loop,?_⟩
  intro x
  obtain ⟨u,xu,all⟩ := total x
  exact ⟨u,xu,all j ej⟩

/-- At f the answering row is exactly the row of the unit. -/
theorem spin_unit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e) (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (fu : TurnAt Q f e f u) : Contact.Row Q u e := by
  have ue := (spin_mark sym ff loop fe fu).mp ff
  have quiet : Same Q f u e := fun t ft =>
    ⟨fun h => (fu.1 t ft h).elim,fun h => (fe t ft h).elim⟩
  exact lift_two_axes eq u e ((frame_directional sym).mpr (rb_shift_meet sym ue loop))
    ((frame_directional sym).mpr quiet)

end

/-! ## RHSpinNames -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k m p q s t u x y z : X}
variable {h : X}
variable {H G A B : X → X → Prop}

/-- With access to every nonblank test on an axis, matching all
    changes of name is precisely directional agreement. -/
theorem spin_agree (sym : ∀ x y, Q x y → Q y x)
    (reach : ∀ t, Contact.A Q k t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H k t) :
    Contact.Match Q k x k y ↔ Contact.Agree Q k x y := by
  constructor
  · intro m t kt
    rcases reach t kt with z|⟨_,_,p,h⟩
    · exact ⟨fun q => (z x (sym _ _ q)).elim,fun q => (z y (sym _ _ q)).elim⟩
    have eq := m _ _ (repeat_paired.mpr p) t t h h
    exact ⟨fun q => sym _ _ (eq.mp (sym _ _ q)),fun q => sym _ _ (eq.mpr (sym _ _ q))⟩
  intro eq H G p i j ki kj
  have a := (p.1.2.2 ki k).mp (.inl (fun _ => Iff.rfl))
  have row := sc_row (repeat_paired.mp p) ki kj y
  exact Iff.trans ⟨fun ix => sym _ _ ((eq i a).mp (sym _ _ ix)),
    fun iy => sym _ _ ((eq i a).mpr (sym _ _ iy))⟩ row

/-- Read u against t and name the result on the axis of s.
    Pull a successful comparison and a unit comparison back through
    the same change. A silent reading is named by a blank. -/
theorem spin_name (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e)
    (zero : Origin Q o) (ss : Q s s)
    (read : sx_quiet Q t u ∨ ∃ H G i, sc_pair Q H G ∧ H t i ∧ Q u i) :
    ∃ a, Contact.A Q s a ∧ Contact.Match Q u t s a := by
  rcases read with silent|⟨_,_,i,p,ti,ui⟩
  · refine ⟨o,.inr (fun ⟨b,_,ob⟩ => zero b ob),raw_transpose sym ?_⟩
    intro A B q i j ti oj
    have z := (sc_origin (repeat_paired.mp q) oj).mp zero
    exact ⟨fun iu => ((spin_quiet sym).mp silent i
      ((q.1.2.2 ti t).mp (.inl (fun _ => Iff.rfl))) (sym _ _ iu)).elim,fun h => (z s h).elim⟩
  obtain ⟨a,as'⟩ := p.1.2.1 s
  have m := raw_chain ((lift_contact sym loop off run).mp ui)
    (raw_flip ((lift_contact sym loop off run).mp ss))
  exact ⟨a,frame_direction.mpr ((p.1.2.2 as' s).mpr am_unit),
    raw_second m (sc_swap sym p) ti as'⟩

/-- Naming still works with t any live name reached from k. -/
theorem spin_names (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e)
    (zero : Origin Q o) (ss : Q s s) (kk : Q k k)
    (reach : ∀ t, Contact.A Q k t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H k t)
    (project : ∀ x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (p : sc_pair Q H G) (kt : H k t) :
    ∀ u, ∃ a, Contact.A Q s a ∧ Contact.Match Q u t s a := by
  intro u
  apply spin_name sym loop off run zero ss
  rcases lift_split kk reach project u with miss|⟨i,ki,ui⟩
  · exact .inl ((spin_quiet sym).mpr fun b tb =>
      (spin_quiet sym).mp miss b (local_incidence (frame_direction.mpr
        ((p.1.2.2 kt b).mpr (total_aligned_flip (frame_direction.mp tb))))))
  obtain ⟨_,_,q,h⟩ := (reach i ki).resolve_left (fun z => z u (sym _ _ ui))
  exact .inr ⟨_,_,i,sc_join (rb_shift_back p) q,⟨k,kt,h⟩,ui⟩

/-- The first mark comparison gives a projection onto the second
    direction, without pulling through a pre-existing motion. -/
theorem spin_project (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (names : ∀ u, ∃ a, Contact.A Q f a ∧ Contact.Match Q u e f a)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b := by
  intro x
  obtain ⟨u,xu⟩ := one x
  obtain ⟨a,fa,m⟩ := names u
  exact ⟨a,fa,(spin_agree sym reach).mp (raw_chain (raw_flip (spin_reference ff loop fe xu)) m)⟩

end

/-! ## RHSpinPlace -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b j k m p q t u v x y z : X}
variable {h : X}
variable {H G A B : X → X → Prop}

/-- All names of the second direction are silent at the first. -/
theorem spin_other_quiet (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t) (fb : Contact.A Q f b) : sx_quiet Q e b := by
  rcases reach b fb with z|⟨_,_,p,h⟩
  · exact fun t _ => z t
  exact oc_quiet sym p h (spin_reciprocal sym loop run fe)

/-- A point silent along e agrees everywhere with its projection onto f. -/
theorem spin_other_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (fe : sx_quiet Q f e)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (project : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b)
    (ej : sx_quiet Q e j) : Contact.A Q f j := by
  obtain ⟨b,fb,jb⟩ := project j
  have z := spin_other_quiet sym loop run fe reach fb
  have eq' : Same Q e b j := fun t et =>
    ⟨fun h => (z t et h).elim,fun h => (ej t et h).elim⟩
  have row := lift_two_axes eq b j ((frame_directional sym).mpr eq') (fun t ft => (jb t ft).symm)
  exact frame_direction.mpr (am_along (frame_direction.mp fb) row)

/-- Prescribe the first and second directional readings independently.
    Apply a forward change to b which carries the blank to a. -/
theorem spin_place (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (fe : sx_quiet Q f e)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) :
    ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b := by
  obtain ⟨o,zero,oe⟩ := spin_blank sym loop run eq fe
  obtain ⟨_,m,oa⟩ := lift_leave sym loop run zero (lift_step sym eq) oe (frame_direction.mp ea)
  obtain ⟨x,bx⟩ := m.1 b
  have z := spin_other_quiet sym loop run fe reach fb
  have bo : Same Q e b o := fun t et =>
    ⟨fun h => (z t et h).elim,fun h => (zero t h).elim⟩
  exact ⟨x,(frame_directional sym).mpr (m.2.1 (fun h => h e loop) bx oa bo),
    (frame_directional sym).mpr (fun t ft => (m.2.2 bx t ft).symm)⟩

/-- Matching at e and at the next mark determines the entire row.
    Thus there is at most one answer, allowing several names per row. -/
theorem spin_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (p : sc_pair Q H G) (fj : H f j)
    (first : Contact.Match Q u e v e) (second : Contact.Match Q u j v j) :
    Contact.Row Q u v := by
  have reachJ : ∀ t, Contact.A Q j t → Origin Q t ∨ ∃ A B, sc_pair Q A B ∧ A j t := by
    intro t jt
    have ft := local_incidence (frame_direction.mpr
      ((p.1.2.2 fj t).mpr (total_aligned_flip (frame_direction.mp jt))))
    rcases reach t ft with z|⟨_,_,q,h⟩
    · exact .inl z
    exact .inr ⟨_,_,sc_join (rb_shift_back p) q,f,fj,h⟩
  have j' := (spin_agree sym reachJ).mp (raw_transpose sym second)
  have f' := rsl_read sym (rb_shift_back p) fj ((frame_directional sym).mp j')
  exact lift_two_axes eq u v (raw_agree sym loop run (raw_transpose sym first))
    ((frame_directional sym).mpr f')

end

/-! ## RHSpinDiagonal -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i k m p q r t u v x y z : X}
variable {h : X}
variable {H G A U V : X → X → Prop}

/-- Along any direction contacting e, every live test is attained
    by a paired change. The two projections suffice for this. -/
theorem spin_line (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (proj : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b)
    (ce : Q c e) (ct : Contact.A Q c t) (live : ¬ Origin Q t) :
    ∃ U V, sc_pair Q U V ∧ U c t := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (lift_at_mark eq) t with quiet|⟨k,ek,tk⟩
  · have ft := spin_other_axis sym loop run eq fe reach proj quiet
    obtain ⟨_,_,p,h⟩ := (reach t ft).resolve_left live
    have fc := frame_direction.mpr (total_aligned_flip ((p.1.2.2 h c).mpr (frame_direction.mp ct)))
    exact ((spin_quiet sym).mp fe c fc (sym _ _ ce)).elim
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp ek)).resolve_left
    (fun z => z t (sym _ _ tk))
  obtain ⟨y,yt⟩ := p.2.1.2.1 t
  have ye := (p.2.2 h yt).mpr (sym _ _ tk)
  have cy := ge_touch ((p.2.1.2.2 yt c).mpr (frame_direction.mp ct)) ce (sym _ _ ye)
  obtain ⟨z,cz⟩ := p.2.1.1 c
  have q := sc_swap sym p
  obtain ⟨_,r,sat⟩ := ge_saturate q
  exact ⟨_,_,r,sat _ _ _ cz (rw_pair_congr q cz yt cy)⟩

/-- Any input on the f-axis acquires the e-reading of the unit.
    The step preserves its f-reading. -/
theorem spin_step_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (fb : Contact.A Q f b) (bc : LocalStep Q e f b c) : Q c e ∧ Contact.Agree Q f b c := by
  obtain ⟨o,zero,oe⟩ := spin_blank sym loop run eq fe
  have quiet := (spin_quiet sym).mp (spin_other_quiet sym loop run fe reach fb)
  have bo : Contact.Agree Q e b o := fun t et =>
    ⟨fun q => (quiet t et q).elim,fun q => (zero t q).elim⟩
  have ce := ((lift_equality.mp eq).2 e b o c e bc oe).mp bo
  exact ⟨(ce e (.inl (fun _ => Iff.rfl))).mpr loop,(frame_directional sym).mpr
    ((lift_step sym eq).2.2 bc)⟩

/-- A contact with e is the unit step from its projection onto f. -/
theorem spin_step_back (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (ce : Q c e) (fb : Contact.A Q f b) (cb : Contact.Agree Q f c b) :
    ∃ v, LocalStep Q e f b v ∧ Contact.Row Q v c := by
  obtain ⟨v,bv⟩ := (lift_equality.mp eq).1 b
  obtain ⟨ve,keep⟩ := spin_step_axis sym loop run fe eq reach fb bv
  exact ⟨v,bv,lift_two_axes eq v c ((frame_directional sym).mpr (rb_shift_meet sym ve ce))
    (fun t ft => (keep t ft).symm.trans (cb t ft).symm)⟩

/-- Transport a diagonal comparison across a corner. Both points
    contact e, so every test on the e-axis reads them alike. -/
theorem spin_diagonal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (proj : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b)
    (de : Q d e) (ce : Q c e) (m : Contact.Match Q c c d d)
    (ea : Contact.A Q e a) (da : Contact.Agree Q d d a) : Contact.Agree Q c c a := by
  have same := (frame_directional sym).mpr (rb_shift_meet sym de ce)
  intro t ct
  have test (live : ¬ Origin Q t) : Q c t ↔ Q a t := by
    obtain ⟨_,_,p,h⟩ := spin_line sym loop run fe eq reach proj ce ct live
    obtain ⟨i,di⟩ := p.1.1 d
    obtain ⟨v,va⟩ := p.2.1.2.1 a
    have av := frame_direction.mpr ((p.2.1.2.2 va e).mpr (frame_direction.mp ea))
    have left := m _ _ (repeat_paired.mpr p) t i h di
    have right := (p.2.2 di va).symm.trans ((same v av).trans (p.2.2 h va))
    have middle := da i (frame_direction.mpr (p.1.aligned di))
    have ai : Q i d ↔ Q i a :=
      ⟨fun q => sym _ _ (middle.mp (sym _ _ q)),fun q => sym _ _ (middle.mpr (sym _ _ q))⟩
    have r := left.trans (ai.trans right)
    exact ⟨fun q => sym _ _ (r.mp (sym _ _ q)),fun q => sym _ _ (r.mpr (sym _ _ q))⟩
  exact ⟨fun q => (test (fun z => z c (sym _ _ q))).mp q,
    fun q => (test (fun z => z a (sym _ _ q))).mpr q⟩

end

/-! ## RHSpinOnto -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k m n p q s t u v x y z : X}
variable {h : X}
variable {H G A B : X → X → Prop}

/-- Compute the two naming operations from the first mark and the
    single further mark supplied by evaluating e. -/
theorem spin_basis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) :
    (∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t) ∧
    (∀ u, ∃ a, Contact.A Q f a ∧ Contact.Match Q u e f a) ∧
    ∃ j H G, TurnAt Q f e e j ∧ Q j j ∧ sc_pair Q H G ∧ H f j ∧
      (∀ u, ∃ a, Contact.A Q e a ∧ Contact.Match Q u j e a) := by
  obtain ⟨o,zero,_⟩ := spin_blank sym loop run eq fe
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have one : ∀ x, ∃ u, TurnAt Q f e x u := fun x =>
    (total x).imp (fun _ h => h.1)
  have reach := spin_reach sym loop run ff fe eq one
  have first := spin_names sym loop off run zero ff loop
    (fun t et => contact_reach sym loop run (frame_direction.mp et))
    (lift_at_mark eq) (sc_refl Q) (t:=e) rfl
  have proj := spin_project sym loop ff fe reach first one
  obtain ⟨j,ej,jj,_⟩ := spin_next loop total
  have f' := spin_other_axis sym loop run eq fe reach proj ej.1
  obtain ⟨_,_,p,fj⟩ := (reach j f').resolve_left (fun z => z j jj)
  exact ⟨reach,first,j,_,_,ej,jj,p,fj,spin_names sym loop off run zero loop ff reach proj p fj⟩

/-- A comparison test respects replacement by the same row. -/
theorem spin_change (uv : Contact.Row Q u v) (m : Contact.Match Q u a b x) :
    Contact.Match Q v a b x := by
  intro A B p i j vi bj
  obtain ⟨w,uw⟩ := p.1.1 u
  have wi := rw_pair_congr (repeat_paired.mp p) uw vi uv
  exact (wi a).symm.trans (m A B p w j uw bj)

/-- Names of the same output row are interchangeable at the tests. -/
theorem spin_rename (xu : TurnAt Q s t x u) (uv : Contact.Row Q u v) :
    TurnAt Q s t x v := by
  exact ⟨fun i xi vi => xu.1 i xi ((uv i).mpr vi),
    fun tv => xu.2.1 (fun i ti ui => tv i ti ((uv i).mp ui)),
    fun p q ps qt pq => spin_change uv (xu.2.2 p q ps qt pq)⟩

/-- Construct a predecessor of any requested row. Name its two
    readings, place the corresponding input, then use first and
    second comparisons to identify the output. -/
theorem spin_onto (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) :
    ∀ u, ∃ x, TurnAt Q f e x u ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x := by
  obtain ⟨reach,first,j,_,_,ej,_,p,fj,second⟩ := spin_basis sym loop run ff fe eq total
  intro u
  obtain ⟨b,fb,ub⟩ := first u
  obtain ⟨a,ea,ua⟩ := second u
  obtain ⟨x,xa,xb⟩ := spin_place sym loop run eq fe reach ea fb
  obtain ⟨v,xv,all⟩ := total x
  have m := (spin_agree sym reach).mpr xb
  have n := (spin_agree sym (fun t et => contact_reach sym loop run (frame_direction.mp et))).mpr xa
  have vu := spin_unique sym loop run eq reach p fj
    (raw_chain (spin_reference ff loop fe xv) (raw_chain m (raw_flip ub)))
    (raw_chain (all j ej) (raw_chain n (raw_flip ua)))
  exact ⟨x,spin_rename xv vu,fun k ek => spin_change vu (all k ek)⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
