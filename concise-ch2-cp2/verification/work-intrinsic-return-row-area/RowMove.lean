import ReturnOrderCalibration

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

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

/-- Require every entering point to have an image, exchange of labels
    under the adjoint, and collapse at a single opposite point. -/
def rmv_law (Q : X → X → Prop) (e o : X) (C : X → X → X → Prop) :=
  (∀ x y v, ∃ u, rmv_slide Q e o C x y v u) ∧ rmv_paired Q e o C ∧
    ∃ n, IntrinsicSum Q e n o ∧ rmv_slide Q e o C n e e o

variable {W : X → X → X → Prop}

theorem rmv_realizes (w : rw_marked Q e o f M D P) :
    rmv_law Q e o (ap_value Q e o) := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  exact ⟨rmv_total w,fun a b c d => rmv_adj w a b c d,n,en,rmv_collapse w en⟩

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

/-- The only remaining degree of freedom in an adjoint family of
    displacements is multiplication by one self-adjoint scalar. -/
theorem rmv_scalar (w : rw_marked Q e o f M D P) (pair : rmv_paired Q e o W)
    (ref : W e e i) (ri : Aligned Q e i) :
    am_star Q e o i i ∧
    ∀ {v y a b}, W v y a → Aligned Q e a → ap_value Q e o v y b → am_mul Q e o b i a := by
  obtain ⟨j,_,ij,_⟩ := am_star_total w ri
  have one := rmv_scale w pair ref ij ref ri (ap_scalar w am_unit)
  have ii := am_star_move w ij am_refl (am_congr w am_one_left one am_refl am_refl)
  exact ⟨ii,fun p ra h => rmv_scale w pair ref ii p ra h⟩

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

theorem rmv_force (w : rw_marked Q e o f M D P) (law : rmv_law Q e o W) :
    rmv_slide Q e o W x y v u ↔ rmv Q e o x y v u := by
  obtain ⟨total,pair,n,en,atneg⟩ := law
  have convert {t} (h : rmv_slide Q e o W x y v t) : rmv Q e o x y v t := by
    obtain ⟨a,b,p,m,s⟩ := h
    exact ⟨a,b,rmv_coefficient w pair en atneg p (ad_axis w m),m,s⟩
  refine ⟨convert,?_⟩
  intro h
  obtain ⟨t,ht⟩ := total x y v
  have tu := rmv_unique w (convert ht) h
  obtain ⟨a,b,p,m,s⟩ := ht
  exact ⟨a,b,p,m,(ag_rows w am_refl am_refl tu).mp s⟩

theorem rmv_iff (w : rw_marked Q e o f M D P) :
    rmv_law Q e o W ↔ ∀ x y v u, rmv_slide Q e o W x y v u ↔ rmv Q e o x y v u := by
  refine ⟨fun law _ _ _ _ => rmv_force w law,?_⟩
  intro h
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  refine ⟨?_,?_,n,en,(h n e e o).mpr (rmv_collapse w en)⟩
  · intro x y v
    obtain ⟨u,p⟩ := rmv_total w x y v
    exact ⟨u,(h x y v u).mpr p⟩
  · intro x y v k u t a b l r pa pb
    exact rmv_adj w ((h x y v u).mp l) ((h y x k t).mp r) pa pb

/-- The direction x itself is multiplied by the shifted comparison. -/
theorem rmv_axis (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (shift : IntrinsicSum Q e a b) :
    rmv Q e o x y x u ↔ am_mul Q e o b x u := by
  have rb := an_sum_axis w am_unit xy.1 shift
  have back {z} (p : am_mul Q e o b x z) : rmv Q e o x y x z := by
    obtain ⟨c,ax,_⟩ := am_total w xy.1 x
    exact ⟨a,c,xy,ax,ad_right w (an_group w) shift am_one_left ax p⟩
  refine ⟨?_,back⟩
  intro h
  obtain ⟨z,p,_⟩ := am_total w rb x
  exact am_move w p am_refl am_refl (rmv_unique w (back p) h)

/-- h(A(v),y) = (1 + h(x,y))h(v,y). -/
theorem rmv_read (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (shift : IntrinsicSum Q e a b)
    (move : rmv Q e o x y v u) (vy : ap_value Q e o v y c)
    (uy : ap_value Q e o u y d) : am_mul Q e o b c d := by
  obtain ⟨i,j,p,m,s⟩ := move
  obtain ⟨z,ia,_⟩ := am_total w p.1 a
  obtain ⟨r,ib,_⟩ := am_total w p.1 b
  have sum := ag_distrib w shift (am_one_right w p.1) ia ib
  have ur := ap_add w p (ap_linear w xy m ia) s sum
  exact am_move w (ah_reverse w (an_sum_axis w am_unit xy.1 shift) ib)
    am_refl (ap_unique w p vy) (ap_unique w ur uy)

/-- The rank-one change kills a nonzero vector exactly at the compact
    contact level. At that level x itself witnesses the collapse. -/
theorem rmv_singular (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) :
    (∃ v, ¬ SameRow Q v o ∧ rmv Q e o x y v o) ↔ IntrinsicSum Q e a o := by
  constructor
  · rintro ⟨v,nv,h⟩
    obtain ⟨b,shift⟩ := (an_group w).reversible.total e a
    obtain ⟨i,j,p,m,s⟩ := h
    have bi := rmv_read w xy shift ⟨i,j,p,m,s⟩ p (ap_zero w y)
    rcases (am_zero w bi).mp am_refl with bo|io
    · exact (ag_rows w am_refl am_refl bo).mp shift
    · have jo := (am_zero w m).mpr (.inl io)
      have vo := (ag_rows w am_refl jo am_refl).mp s
      exact (nv ((an_group w).single ((an_group w).reversible.zero (ra_origin w) v).2 vo)).elim
  intro shift
  refine ⟨x,?_,(rmv_axis w xy shift).mpr am_zero_left⟩
  intro xo
  have ao := ap_unique w (ap_compat w xy xo am_refl am_refl) (ap_zero w y)
  exact (an_axis w shift).2 ao

/-- Away from collapse the inverse exists at every row and is unique on
    rows. The inverse is constructed by solving for one coefficient. -/
theorem rmv_regular (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (reg : ¬ IntrinsicSum Q e a o) (u : X) :
    ∃ v, rmv Q e o x y v u ∧ ∀ t, rmv Q e o x y t u → SameRow Q t v := by
  have g := an_group w
  obtain ⟨b,rb,shift,_⟩ := ah_sum w am_unit xy.1
  have nb : ¬ SameRow Q b o := fun bo =>
    reg ((ag_rows w am_refl am_refl bo).mp shift)
  obtain ⟨d,uy,_⟩ := ap_total w u y
  obtain ⟨c,cb⟩ := ap_divide w rb uy.1 nb
  have rc := ad_axis w cb
  obtain ⟨k,cx,_⟩ := am_total w rc x
  obtain ⟨v,sum⟩ := g.reversible.onto k u
  obtain ⟨i,vy,_⟩ := ap_total w v y
  obtain ⟨z,ca,_⟩ := am_total w rc a
  have ky := ap_linear w xy cx ca
  obtain ⟨j,iz⟩ := g.reversible.total i z
  have uj := ap_add w vy ky (an_swap w sum) iz
  have cz := ag_distrib w shift (am_one_right w rc) ca cb
  have ic := g.cancel (an_swap w iz) (an_swap w cz) (ap_unique w uj uy)
  refine ⟨v,⟨c,k,ap_compat w vy am_refl am_refl ic,cx,an_swap w sum⟩,?_⟩
  intro t h
  obtain ⟨l,m,ty,lx,s⟩ := h
  have bl := rmv_read w xy shift ⟨l,m,ty,lx,s⟩ ty uy
  have lc := (am_cancel w nb bl (ah_reverse w rb cb)).mpr am_refl
  have mk := am_congr w lx cx lc am_refl
  exact g.cancel ((ag_rows w mk am_refl am_refl).mp (an_swap w s)) sum am_refl

/-- One nonzero collapse at any compact contact suffices. -/
theorem rmv_shared (w : rw_marked Q e o f M D P)
    (total : ∀ x y v, ∃ u, rmv_slide Q e o W x y v u)
    (pair : rmv_paired Q e o W)
    (xy : ap_value Q e o x y a) (ea : IntrinsicSum Q e a o)
    (nv : ¬ SameRow Q v o) (hit : rmv_slide Q e o W x y v o) :
    rmv_law Q e o W := by
  have g := an_group w
  obtain ⟨_,i,_,ref,im,_⟩ := total e e e
  have ri := ad_axis w im
  obtain ⟨c,j,p,m,s⟩ := hit
  have rc := ad_axis w m
  have nc : ¬ SameRow Q c o := by
    intro co
    have jo := (am_zero w m).mpr (.inl co)
    exact nv (g.single (g.reversible.zero g.origin v).2 ((ag_rows w am_refl jo am_refl).mp s))
  obtain ⟨z,ca,_⟩ := am_total w rc a
  have cz := ag_distrib w ea (am_one_right w rc) ca (am_zero_right w rc)
  have jy := ap_linear w xy m ca
  obtain ⟨b,vy,_⟩ := ap_total w v y
  obtain ⟨l,bz⟩ := g.reversible.total b z
  have lo := ap_unique w (ap_add w vy jy s bz) (ap_zero w y)
  have bc := g.cancel (an_swap w bz) (an_swap w cz) lo
  have vc := ap_compat w vy am_refl am_refl bc
  have ci := (rmv_scalar w pair ref ri).2 p rc vc
  have ie := (am_cancel w nc ci (am_one_right w rc)).mpr am_refl
  obtain ⟨n,en,_⟩ := g.inverse e
  exact ⟨total,pair,n,en,i,n,ref,am_move w am_one_left (am_rev ie) am_refl am_refl,en⟩

/-- Existence, identification and regularity use one marked presentation. -/
theorem rmv_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧ rmv_law Q e o (ap_value Q e o) ∧
      (∀ x y v, ∃ u, rmv Q e o x y v u ∧ ∀ t, rmv Q e o x y v t → SameRow Q t u) ∧
      (∀ W, rmv_law Q e o W ↔ ∀ x y v u, rmv_slide Q e o W x y v u ↔ rmv Q e o x y v u) ∧
      (∀ W, (∀ x y v, ∃ u, rmv_slide Q e o W x y v u) → rmv_paired Q e o W →
        (∃ x y a v, ap_value Q e o x y a ∧ IntrinsicSum Q e a o ∧
          ¬ SameRow Q v o ∧ rmv_slide Q e o W x y v o) →
        ∀ x y v u, rmv_slide Q e o W x y v u ↔ rmv Q e o x y v u) ∧
      ∀ x y a, ap_value Q e o x y a →
        ((∃ v, ¬ SameRow Q v o ∧ rmv Q e o x y v o) ↔ IntrinsicSum Q e a o) ∧
        (¬ IntrinsicSum Q e a o → ∀ u,
          ∃ v, rmv Q e o x y v u ∧ ∀ t, rmv Q e o x y t u → SameRow Q t v) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  refine ⟨e,o,f,M,D,P,w,rmv_realizes w,?_,fun _ => rmv_iff w,?_,
    fun _ _ _ xy => ⟨rmv_singular w xy,rmv_regular w xy⟩⟩
  · intro x y v
    obtain ⟨u,p⟩ := rmv_total w x y v
    exact ⟨u,p,fun _ k => rmv_unique w k p⟩
  · rintro W total pair ⟨x,y,a,v,xy,ea,nv,hit⟩
    exact (rmv_iff w).mp (rmv_shared w total pair xy ea nv hit)

#print axioms rmv
#print axioms rmv_total
#print axioms rmv_unique
#print axioms rmv_change
#print axioms rmv_adj
#print axioms rmv_collapse
#print axioms rmv_slide
#print axioms rmv_paired
#print axioms rmv_law
#print axioms rmv_realizes
#print axioms rmv_anchor
#print axioms rmv_scale
#print axioms rmv_scalar
#print axioms rmv_coefficient
#print axioms rmv_force
#print axioms rmv_iff
#print axioms rmv_axis
#print axioms rmv_read
#print axioms rmv_singular
#print axioms rmv_regular
#print axioms rmv_shared
#print axioms rmv_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
