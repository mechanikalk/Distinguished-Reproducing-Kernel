import ReturnUnitSigns
import ReturnHomogeneousInvariance

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

open HistoricalGram
variable {s : mg_side Q e f} {q r : X} {A B C U V W : X × X × X}

def mg_form (Q : X → X → Prop) (e f : X) (s : mg_side Q e f) (A B : X × X × X) (u : X) :=
  ∃ x y z w, hg_slot Q e f A.1 B.1 x ∧ hg_slot Q e f A.2.1 B.2.1 y ∧
    hg_slot Q e f A.2.2 B.2.2 z ∧ Plus Q e f y z w ∧ mg_sign Q e f s x w u

theorem mg_value (p : Spine Q e f o) (s : mg_side Q e f) (ha : hg_vector Q e A)
    (hb : hg_vector Q e B) : ∃ u, Radial Q e u ∧ mg_form Q e f s A B u := by
  obtain ⟨_,ra,x⟩ := hg_slot_value p ha.1 hb.1
  obtain ⟨_,rb,y⟩ := hg_slot_value p ha.2.1 hb.2.1
  obtain ⟨_,rc,z⟩ := hg_slot_value p ha.2.2 hb.2.2
  obtain ⟨_,yz⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rb rc
  obtain ⟨_,ru,h⟩ := mg_sign_value p s ra yz.1
  exact ⟨_,ru,_,_,_,_,x,y,z,yz,h⟩

theorem mg_unique (p : Spine Q e f o) (l : mg_form Q e f s A B u)
    (r : mg_form Q e f s A B v) : u=v := by
  obtain ⟨_,_,_,_,x,y,z,yz,h⟩ := l
  obtain ⟨_,_,_,_,x',y',z',yz',h'⟩ := r
  obtain rfl := hg_slot_unique p x x'
  obtain rfl := hg_slot_unique p y y'
  obtain rfl := hg_slot_unique p z z'
  obtain rfl := (Seed.moves p.incidence p.moves).single p.origin yz yz'
  exact mg_sign_unique p h h'

theorem mg_adj (p : Spine Q e f o) (l : mg_form Q e f s A B u)
    (r : mg_form Q e f s B A v) : Adjoint Q e f u v := by
  obtain ⟨_,_,_,_,x,y,z,yz,h⟩ := l
  obtain ⟨_,_,_,_,x',y',z',yz',h'⟩ := r
  exact mg_sign_adj p (hg_slot_adj p x x')
    ((hg_slot_adj p y y').add p (hg_slot_adj p z z') yz yz') h h'

theorem mg_mul_left (p : Spine Q e f o) (l : mg_form Q e f s A B u)
    (ka : hg_scale Q e f k A C) (ku : Times Q e f k u v) : mg_form Q e f s C B v := by
  obtain ⟨_,_,_,_,x,y,z,yz,h⟩ := l
  have rk := (product_axes ku).1
  obtain ⟨_,kx⟩ := p.product rk (hg_slot_axis x)
  obtain ⟨_,ky⟩ := p.product rk (hg_slot_axis y)
  obtain ⟨_,kz⟩ := p.product rk (hg_slot_axis z)
  obtain ⟨_,kw⟩ := p.product rk yz.1
  exact ⟨_,_,_,_,hg_slot_mul p x ka.1 kx,hg_slot_mul p y ka.2.1 ky,hg_slot_mul p z ka.2.2 kz,
    p.left_dist yz ky kz kw,mg_sign_mul p h kx kw ku⟩

theorem mg_add_left (p : Spine Q e f o) (l : mg_form Q e f s A B u)
    (r : mg_form Q e f s C B v) (ac : hg_plus Q e f A C U) (uv : Plus Q e f u v w) :
    mg_form Q e f s U B w := by
  obtain ⟨_,_,_,_,x,y,z,yz,h⟩ := l
  obtain ⟨_,_,_,_,x',y',z',yz',h'⟩ := r
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,ax⟩ := ops.sum_exists p.origin (hg_slot_axis x) (hg_slot_axis x')
  obtain ⟨_,ay⟩ := ops.sum_exists p.origin (hg_slot_axis y) (hg_slot_axis y')
  obtain ⟨_,az⟩ := ops.sum_exists p.origin (hg_slot_axis z) (hg_slot_axis z')
  obtain ⟨_,aw⟩ := ops.sum_exists p.origin yz.1 yz'.1
  exact ⟨_,_,_,_,hg_slot_add p x x' ac.1 ax,hg_slot_add p y y' ac.2.1 ay,
    hg_slot_add p z z' ac.2.2 az,p.plus_medial ay az yz yz' aw,mg_sign_add p h h' ax aw uv⟩

def mg_project (Q : X → X → Prop) (e f o : X) (s : mg_side Q e f)
    (A B U W : X × X × X) (k : X) :=
  mg_form Q e f s U B o ∧ hg_scale Q e f k B W ∧ hg_plus Q e f W U A

theorem mg_projection (p : Spine Q e f o) (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (xy : mg_form Q e f s A B a) (yy : mg_form Q e f s B B v)
    (nv : ¬ Origin Q v) :
    ∃ U W k, mg_project Q e f o s A B U W k ∧
      hg_vector Q e U ∧ hg_vector Q e W ∧ Times Q e f k v a ∧
      ∀ C V j, mg_project Q e f o s A B C V j → C=U ∧ V=W ∧ j=k := by
  have ops := Seed.moves p.incidence p.moves
  have rv := (mg_adj p yy yy).1
  obtain ⟨_,_,yx⟩ := mg_value p s hb ha
  obtain ⟨k,rk,kv,one⟩ := p.divide_right rv nv (mg_adj p xy yx).radial
  obtain ⟨W,sc,hw⟩ := hg_scale_exists p rk hb
  obtain ⟨U,add,hu⟩ := hg_solve p hw ha
  have wy := mg_mul_left p yy sc kv
  obtain ⟨r,rr,uy⟩ := mg_value p s hu hb
  obtain ⟨_,ar⟩ := ops.sum_exists p.origin (product_axis kv) rr
  obtain rfl := mg_unique p (mg_add_left p wy uy add ar) xy
  have eq := ops.cancel p.origin ar (ops.plus_zero (product_axis kv) p.origin)
  refine ⟨U,W,k,⟨eq ▸ uy,sc,add⟩,hu,hw,kv,?_⟩
  rintro C V j ⟨cb,sh,vca⟩
  obtain ⟨z,jv⟩ := p.product (product_axes sh.1).1 rv
  have zy := mg_mul_left p yy sh jv
  have za := mg_unique p (mg_add_left p zy cb vca (ops.plus_zero (product_axis jv) p.origin)) xy
  have jk := one j (za ▸ jv)
  subst j
  have vw := hg_scale_unique p sh sc
  subst V
  exact ⟨hg_cancel p vca add,rfl,rfl⟩

theorem mg_reflect (p : Spine Q e f o) (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (xy : mg_form Q e f s A B a) (ab : Adjoint Q e f a b) :
    mg_form Q e f s B A b := by
  obtain ⟨_,_,yx⟩ := mg_value p s hb ha
  exact adjoint_unique p (mg_adj p xy yx) ab ▸ yx

theorem mg_orthogonal (p : Spine Q e f o) (hb : hg_vector Q e B)
    (hu : hg_vector Q e U) (hw : hg_vector Q e W)
    (proj : mg_project Q e f o s A B U W k) :
    mg_form Q e f s U W o ∧ mg_form Q e f s W U o := by
  have bu := mg_reflect p hu hb proj.1 (adjoint_zero p)
  have wu := mg_mul_left p bu proj.2.1 (p.times_zero_right (product_axes proj.2.1.1).1)
  exact ⟨mg_reflect p hw hu wu (adjoint_zero p),wu⟩

theorem mg_norms (p : Spine Q e f o)
    (ha : hg_vector Q e A) (hu : hg_vector Q e U) (hw : hg_vector Q e W)
    (xx : mg_form Q e f s A A u) (yx : mg_form Q e f s B A b)
    (proj : mg_project Q e f o s A B U W k)
    (uw : mg_form Q e f s U W o) (wu : mg_form Q e f s W U o) :
    ∃ m r, mg_form Q e f s W W m ∧ mg_form Q e f s U U r ∧
      mg_form Q e f s A W m ∧ mg_form Q e f s W A m ∧
      mg_form Q e f s A U r ∧ mg_form Q e f s U A r ∧
      Times Q e f k b m ∧ Plus Q e f m r u ∧ Adjoint Q e f m m ∧ Adjoint Q e f r r := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨m,rm,ww⟩ := mg_value p s hw hw
  obtain ⟨r,rr,uu⟩ := mg_value p s hu hu
  have fm := mg_adj p ww ww
  have fr := mg_adj p uu uu
  have aw := mg_add_left p ww uw proj.2.2 (ops.plus_zero rm p.origin)
  have au := mg_add_left p wu uu proj.2.2 (ops.commute p.origin (ops.plus_zero rr p.origin))
  have wa := mg_reflect p ha hw aw fm
  have ua := mg_reflect p ha hu au fr
  obtain ⟨_,_,xy⟩ := mg_value p s ha (B:=B)
    ⟨(product_axes proj.2.1.1).2,(product_axes proj.2.1.2.1).2,(product_axes proj.2.1.2.2).2⟩
  obtain ⟨z,kb⟩ := p.product (product_axes proj.2.1.1).1 (mg_adj p xy yx).1
  have eq := mg_unique p (mg_mul_left p yx proj.2.1 kb) wa
  obtain ⟨d,mr⟩ := ops.sum_exists p.origin rm rr
  have du := mg_unique p (mg_add_left p wa ua proj.2.2 mr) xx
  exact ⟨m,r,ww,uu,aw,wa,au,ua,eq ▸ kb,du ▸ mr,fm,fr⟩

theorem mg_split (p : Spine Q e f o) (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (xx : mg_form Q e f s A A u) (yy : mg_form Q e f s B B v)
    (xy : mg_form Q e f s A B a) (yx : mg_form Q e f s B A b)
    (nv : ¬ Origin Q v) :
    ∃ U W k m r, mg_project Q e f o s A B U W k ∧
      (∀ C V j, mg_project Q e f o s A B C V j → C=U ∧ V=W ∧ j=k) ∧
      hg_vector Q e U ∧ hg_vector Q e W ∧
      mg_form Q e f s U W o ∧ mg_form Q e f s W U o ∧
      mg_form Q e f s W W m ∧ mg_form Q e f s U U r ∧
      mg_form Q e f s A W m ∧ mg_form Q e f s W A m ∧
      mg_form Q e f s A U r ∧ mg_form Q e f s U A r ∧
      Times Q e f k v a ∧ Times Q e f k b m ∧ Plus Q e f m r u ∧
      Adjoint Q e f m m ∧ Adjoint Q e f r r := by
  obtain ⟨U,W,k,proj,hu,hw,kv,one⟩ := mg_projection p ha hb xy yy nv
  obtain ⟨uw,wu⟩ := mg_orthogonal p hb hu hw proj
  obtain ⟨m,r,ww,uu,aw,wa,au,ua,kb,mr,fm,fr⟩ := mg_norms p ha hu hw xx yx proj uw wu
  exact ⟨U,W,k,m,r,proj,one,hu,hw,uw,wu,ww,uu,aw,wa,au,ua,kv,kb,mr,fm,fr⟩

def mg_read (Q : X → X → Prop) (e f o : X) (s : mg_side Q e f)
    (A B : X × X × X) (q t : X) :=
  ∃ u v U W k r m, mg_form Q e f s A A u ∧ mg_form Q e f s B B v ∧
    ¬ Origin Q u ∧ ¬ Origin Q v ∧ mg_project Q e f o s A B U W k ∧
    mg_form Q e f s U U r ∧ mg_form Q e f s W W m ∧ Times Q e f q u r ∧ Times Q e f t u m

theorem mg_ratios (p : Spine Q e f o) (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (xx : mg_form Q e f s A A u) (yy : mg_form Q e f s B B v)
    (xy : mg_form Q e f s A B a) (yx : mg_form Q e f s B A b)
    (nv : ¬ Origin Q v) (kv : Times Q e f k v a)
    (kb : Times Q e f k b m) (mr : Plus Q e f m r u) :
    mg_read Q e f o s A B q t ↔ ¬ Origin Q u ∧ Times Q e f q u r ∧ Times Q e f t u m := by
  obtain ⟨U,W,j,l,z,proj,one,_,_,_,_,ww,uu,_,_,_,_,jv,jb,lz,_⟩ :=
    mg_split p ha hb xx yy xy yx nv
  have jk := p.cancel_right nv jv kv
  subst j
  have lm := p.incidence.rays.single jb kb
  subst l
  have zr := (Seed.moves p.incidence p.moves).cancel p.origin lz mr
  subst z
  refine ⟨?_,fun h => ⟨u,v,U,W,k,r,m,xx,yy,h.1,nv,proj,uu,ww,h.2⟩⟩
  rintro ⟨i,_,C,V,h,c,d,ii,_,ni,_,other,cc,vv,qi,ti⟩
  have iu := mg_unique p ii xx
  subst i
  obtain ⟨rfl,rfl,_⟩ := one _ _ _ other
  obtain rfl := mg_unique p cc uu
  obtain rfl := mg_unique p vv ww
  exact ⟨ni,qi,ti⟩

theorem mg_swap (p : Spine Q e f o) (proj : mg_project Q e f o s A B U W k) :
    mg_project Q e f o s A U W U e := by
  have ops := Seed.moves p.incidence p.moves
  have hu := hg_retained_valid p proj.2.2
  obtain ⟨hb,hw⟩ := hg_scaled_valid proj.2.1
  have orth := mg_orthogonal p hb hu hw proj
  exact ⟨orth.2,⟨p.unit_left hu.1,p.unit_left hu.2.1,p.unit_left hu.2.2⟩,
    ops.commute p.origin proj.2.2.1,ops.commute p.origin proj.2.2.2.1,
    ops.commute p.origin proj.2.2.2.2⟩

theorem mg_projection_identity (p : Spine Q e f o)
    (reading : mg_read Q e f o s A B q t) (proj : mg_project Q e f o s A B U W k)
    (norm : mg_form Q e f s U U r) (live : ¬ Origin Q r) :
    mg_read Q e f o s A U t q := by
  obtain ⟨u,v,C,V,j,x,y,aa,bb,nu,nv,old,cc,vv,qu,tu⟩ := reading
  have ha : hg_vector Q e A := ⟨proj.2.2.1.1,proj.2.2.2.1.1,proj.2.2.2.2.1⟩
  have hb := (hg_scaled_valid proj.2.1).1
  obtain ⟨_,_,ab⟩ := mg_value p s ha hb
  obtain ⟨Z,T,i,_,_,_,_,one⟩ := mg_projection p ha hb ab bb nv
  have cu := (one C V j old).1.trans (one U W k proj).1.symm
  have vw := (one C V j old).2.1.trans (one U W k proj).2.1.symm
  subst C
  subst V
  have eq := mg_unique p cc norm
  subst x
  exact ⟨u,r,W,U,e,y,r,aa,norm,nu,live,mg_swap p proj,vv,norm,tu,qu⟩

theorem mg_mul_right (p : Spine Q e f o) (ha : hg_vector Q e A)
    (ab : mg_form Q e f s A B a) (sc : hg_scale Q e f k B C)
    (kl : Adjoint Q e f k l) (al : Times Q e f a l b) : mg_form Q e f s A C b := by
  obtain ⟨hb,hc⟩ := hg_scaled_valid sc
  obtain ⟨_,_,ba⟩ := mg_value p s hb ha
  have adj := mg_adj p ba ab
  obtain ⟨_,z⟩ := p.product (product_axes sc.1).1 adj.radial
  exact mg_reflect p hc ha (mg_mul_left p ba sc z) (kl.product p adj z al)

theorem mg_add_right (p : Spine Q e f o)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C)
    (l : mg_form Q e f s A B u) (r : mg_form Q e f s A C v)
    (bc : hg_plus Q e f B C U) (uv : Plus Q e f u v w) : mg_form Q e f s A U w := by
  have hu : hg_vector Q e U := ⟨bc.1.1,bc.2.1.1,bc.2.2.1⟩
  obtain ⟨_,rx,ba⟩ := mg_value p s hb ha
  obtain ⟨_,ry,ca⟩ := mg_value p s hc ha
  obtain ⟨_,xy⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rx ry
  exact mg_reflect p hu ha (mg_add_left p ba ca bc xy)
    ((mg_adj p ba l).add p (mg_adj p ca r) xy uv)

theorem mg_scaled_norm (p : Spine Q e f o) (comm : Abelian Q e f)
    (aa : mg_form Q e f s A A a) (sc : hg_scale Q e f k A C)
    (kl : Adjoint Q e f k l) (klm : Times Q e f k l m) (am : Times Q e f a m b) :
    mg_form Q e f s C C b := by
  obtain ⟨_,ka⟩ := p.product (product_axes klm).1 (product_axes am).1
  have aux := p.associate (comm ka) klm am
  exact mg_mul_right p (hg_scaled_valid sc).2 (mg_mul_left p aa sc ka) sc kl aux

theorem mg_nonnull (p : Spine Q e f o) (comm : Abelian Q e f)
    (aa : mg_form Q e f s A A a) (sc : hg_scale Q e f k A C)
    (na : ¬ Origin Q a) (nk : ¬ Origin Q k) :
    ∃ b, mg_form Q e f s C C b ∧ ¬ Origin Q b := by
  have rk := (product_axes sc.1).1
  obtain ⟨_,kl⟩ := adjoint_exists p rk
  obtain ⟨_,klm⟩ := p.product rk kl.1
  obtain ⟨_,am⟩ := p.product (mg_adj p aa aa).1 (product_axis klm)
  exact ⟨_,mg_scaled_norm p comm aa sc kl klm am,p.product_nonzero na
    (p.product_nonzero nk (kl.live p nk) klm) am⟩

theorem mg_gram (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (aa : mg_form Q e f s A A u) (bb : mg_form Q e f s B B v)
    (ab : mg_form Q e f s A B a) (ba : mg_form Q e f s B A b)
    (uv : Times Q e f u v d) (prod : Times Q e f a b c) :
    mg_read Q e f o s A B q t ↔ ¬ Origin Q d ∧ Plus Q e f t q e ∧ Times Q e f t d c := by
  have ops := Seed.moves p.incidence p.moves
  have ru := (product_axes uv).1
  have rv := (product_axes uv).2
  rcases p.split rv with ov|nv
  · refine ⟨?_,fun h => ((live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr uv) h.1).2 ov).elim⟩
    rintro ⟨_,_,_,_,_,_,_,_,yy,_,ny,_⟩
    exact (ny (mg_unique p bb yy ▸ ov)).elim
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,kv,kb,mr,_,_⟩ :=
    mg_split p ha hb aa bb ab ba nv
  obtain ⟨_,vb⟩ := p.product rv (product_axes prod).2
  have mv := p.associate kb (comm vb) (hg_chain p kv vb prod)
  apply (mg_ratios p ha hb aa bb ab ba nv kv kb mr).trans
  constructor
  · rintro ⟨nu,qu,tu⟩
    exact ⟨p.product_nonzero nu nv uv,(HistoricalGram.unit_sum p nu tu qu).mp mr,
      (HistoricalGram.cancel_pole p nv uv mv).mpr tu⟩
  rintro ⟨nd,sum,td⟩
  have tu := (HistoricalGram.cancel_pole p nv uv mv).mp td
  obtain ⟨_,qu⟩ := p.product ((p.incidence.projective_plus p.moves _ _ _).mpr sum).2.1 ru
  have eq := ops.cancel p.origin (p.right_dist sum tu qu (p.unit_left ru)) mr
  exact ⟨(live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr uv) nd).1,eq ▸ qu,tu⟩

theorem mg_transpose (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (hu : hg_vector Q e U) (hv : hg_vector Q e V)
    (aa : mg_form Q e f s A A u) (bb : mg_form Q e f s B B v)
    (ab : mg_form Q e f s A B a) (ba : mg_form Q e f s B A b)
    (uu : mg_form Q e f s U U u) (vv : mg_form Q e f s V V v)
    (vu : mg_form Q e f s V U a) (uv : mg_form Q e f s U V b) :
    mg_read Q e f o s A B q t ↔ mg_read Q e f o s U V q t := by
  obtain ⟨_,d⟩ := p.product (mg_adj p aa aa).1 (mg_adj p bb bb).1
  obtain ⟨_,c⟩ := p.product (mg_adj p ba ab).1 (mg_adj p ab ba).1
  exact (mg_gram p comm ha hb aa bb ab ba d c).trans
    (mg_gram p comm hu hv uu vv uv vu d (comm c)).symm

theorem mg_star_form (p : Spine Q e f o) (comm : Abelian Q e f)
    (au : hg_star Q e f A U) (bv : hg_star Q e f B V) (ab : mg_form Q e f s A B a) :
    mg_form Q e f s V U a := by
  obtain ⟨_,_,_,_,x,y,z,yz,h⟩ := ab
  exact ⟨_,_,_,_,hg_star_slot p comm au.1 bv.1 x,hg_star_slot p comm au.2.1 bv.2.1 y,
    hg_star_slot p comm au.2.2 bv.2.2 z,yz,h⟩

theorem mg_star_read (p : Spine Q e f o) (comm : Abelian Q e f)
    (au : hg_star Q e f A U) (bv : hg_star Q e f B V) :
    mg_read Q e f o s A B q t ↔ mg_read Q e f o s U V q t := by
  have ha : hg_vector Q e A := ⟨au.1.radial,au.2.1.radial,au.2.2.radial⟩
  have hb : hg_vector Q e B := ⟨bv.1.radial,bv.2.1.radial,bv.2.2.radial⟩
  have hu : hg_vector Q e U := ⟨au.1.1,au.2.1.1,au.2.2.1⟩
  have hv : hg_vector Q e V := ⟨bv.1.1,bv.2.1.1,bv.2.2.1⟩
  obtain ⟨_,_,aa⟩ := mg_value p s ha ha
  obtain ⟨_,_,bb⟩ := mg_value p s hb hb
  obtain ⟨_,_,ab⟩ := mg_value p s ha hb
  obtain ⟨_,_,ba⟩ := mg_value p s hb ha
  exact mg_transpose p comm ha hb hu hv aa bb ab ba
    (mg_star_form p comm au au aa) (mg_star_form p comm bv bv bb)
    (mg_star_form p comm au bv ab) (mg_star_form p comm bv au ba)

theorem mg_scale_projection (p : Spine Q e f o)
    (proj : mg_project Q e f o s A B U W k)
    (ac : hg_scale Q e f a A C) (bv : hg_scale Q e f b B V) (nb : ¬ Origin Q b)
    {L M : X × X × X} (ul : hg_scale Q e f a U L) (wm : hg_scale Q e f a W M) :
    ∃ j, mg_project Q e f o s C V L M j := by
  have ra := (product_axes ac.1).1
  have rb := (product_axes bv.1).1
  obtain ⟨_,ak⟩ := p.product ra (product_axes proj.2.1.1).1
  obtain ⟨j,rj,jb,_⟩ := p.divide_right rb nb (product_axis ak)
  obtain ⟨T,jt,_⟩ := hg_scale_exists p rj (hg_scaled_valid bv).2
  have eq := hg_scale_unique p (hg_scale_twice p bv jt jb) (hg_scale_twice p proj.2.1 wm ak)
  subst T
  obtain ⟨_,bd⟩ := adjoint_exists p rb
  have lb := mg_mul_left p proj.1 ul (p.times_zero_right ra)
  have lv := mg_mul_right p (hg_scaled_valid ul).2 lb bv bd (p.times_zero_left bd.1)
  exact ⟨j,lv,jt,hg_scale_add p proj.2.2 wm ul ac⟩

theorem mg_scale_read (p : Spine Q e f o) (comm : Abelian Q e f)
    (ac : hg_scale Q e f a A C) (bv : hg_scale Q e f b B V)
    (na : ¬ Origin Q a) (nb : ¬ Origin Q b) (reading : mg_read Q e f o s A B q t) :
    mg_read Q e f o s C V q t := by
  obtain ⟨u,v,U,W,k,r,m,aa,bb,nu,nv,proj,uu,ww,qu,tu⟩ := reading
  have ra := (product_axes ac.1).1
  obtain ⟨L,ul,_⟩ := hg_scale_exists p ra (hg_retained_valid p proj.2.2)
  obtain ⟨M,wm,_⟩ := hg_scale_exists p ra (hg_scaled_valid proj.2.1).2
  obtain ⟨_,proj'⟩ := mg_scale_projection p proj ac bv nb ul wm
  obtain ⟨_,vv,nv'⟩ := mg_nonnull p comm bb bv nv nb
  obtain ⟨_,ad⟩ := adjoint_exists p ra
  obtain ⟨_,factor⟩ := p.product ra ad.1
  have rf := product_axis factor
  have nf := p.product_nonzero na (ad.live p na) factor
  obtain ⟨_,uf⟩ := p.product (product_axes qu).2 rf
  obtain ⟨_,rf'⟩ := p.product (product_axis qu) rf
  obtain ⟨_,mf⟩ := p.product (product_axis tu) rf
  exact ⟨_,_,L,M,_,_,_,mg_scaled_norm p comm aa ac ad factor uf,vv,
    p.product_nonzero nu nf uf,nv',proj',mg_scaled_norm p comm uu ul ad factor rf',
    mg_scaled_norm p comm ww wm ad factor mf,hg_chain p qu uf rf',hg_chain p tu uf mf⟩

theorem mg_rescaling (p : Spine Q e f o) (comm : Abelian Q e f)
    (ac : hg_scale Q e f a A C) (bv : hg_scale Q e f b B V)
    (na : ¬ Origin Q a) (nb : ¬ Origin Q b) :
    mg_read Q e f o s A B q t ↔ mg_read Q e f o s C V q t := by
  obtain ⟨_,nx,ca⟩ := hg_scale_reverse p ac na
  obtain ⟨_,ny,vb⟩ := hg_scale_reverse p bv nb
  exact ⟨mg_scale_read p comm ac bv na nb,mg_scale_read p comm ca vb nx ny⟩

theorem mg_domain (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (aa : mg_form Q e f s A A u) (bb : mg_form Q e f s B B v) :
    (¬ Origin Q u ∧ ¬ Origin Q v) ↔ ∃ q t, mg_read Q e f o s A B q t ∧
      (∀ x y, mg_read Q e f o s A B x y → x=q ∧ y=t) ∧
      Plus Q e f q t e ∧ Adjoint Q e f q q ∧ Adjoint Q e f t t ∧
      (Origin Q t ↔ mg_form Q e f s A B o) := by
  have ops := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨nu,nv⟩
    obtain ⟨a,ra,ab⟩ := mg_value p s ha hb
    obtain ⟨b,rb,ba⟩ := mg_value p s hb ha
    have fu := mg_adj p aa aa
    have fv := mg_adj p bb bb
    have sym := mg_adj p ab ba
    obtain ⟨d,uv⟩ := p.product fu.1 fv.1
    obtain ⟨c,prod⟩ := p.product ra rb
    have nd := p.product_nonzero nu nv uv
    obtain ⟨t,rt,td,one⟩ := p.divide_right (product_axis uv) nd (product_axis prod)
    obtain ⟨q,sum⟩ := ops.solve p.origin rt (.inl rfl)
    have fd := fu.product p fv uv (comm uv)
    have fc := sym.product p (sym.reverse p) prod prod
    have ft := HistoricalGram.fixed_ratio p comm nd fd fc td
    have fq := HistoricalGram.complement_fixed p ft sum
    refine ⟨q,t,(mg_gram p comm ha hb aa bb ab ba uv prod).mpr ⟨nd,sum,td⟩,
      ?_,ops.commute p.origin sum,fq,ft,?_⟩
    · intro x y val
      obtain ⟨_,add,yd⟩ := (mg_gram p comm ha hb aa bb ab ba uv prod).mp val
      have eq := one y yd
      subst y
      exact ⟨ops.cancel p.origin add sum,rfl⟩
    apply (HistoricalGram.incidence p nd sym prod td).trans
    exact ⟨fun h => p.pin h ▸ ab, fun z => (mg_unique p ab z).symm ▸ p.origin⟩
  rintro ⟨_,_,⟨_,_,_,_,_,_,_,xx,yy,nx,ny,_⟩,_⟩
  exact ⟨mg_unique p xx aa ▸ nx,mg_unique p yy bb ▸ ny⟩

#print axioms mg_form
#print axioms mg_value
#print axioms mg_unique
#print axioms mg_adj
#print axioms mg_mul_left
#print axioms mg_add_left
#print axioms mg_project
#print axioms mg_projection
#print axioms mg_reflect
#print axioms mg_orthogonal
#print axioms mg_norms
#print axioms mg_split
#print axioms mg_read
#print axioms mg_ratios
#print axioms mg_swap
#print axioms mg_projection_identity
#print axioms mg_mul_right
#print axioms mg_add_right
#print axioms mg_scaled_norm
#print axioms mg_nonnull
#print axioms mg_gram
#print axioms mg_transpose
#print axioms mg_star_form
#print axioms mg_star_read
#print axioms mg_scale_projection
#print axioms mg_scale_read
#print axioms mg_rescaling
#print axioms mg_domain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
