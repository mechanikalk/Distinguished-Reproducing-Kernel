import RowAreaBase
import RowMove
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

variable {p q r s n g : X}

variable {W : X → X → X → Prop} {Z : X → X → X → X → Prop}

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

/-- One nontrivial collapse on the compact side fixes the remaining
    scalar. Its location and its witnessing vector can both vary. -/
def rpb_law (Q : X → X → Prop) (e o : X) (Z : X → X → X → X → Prop) :=
  rpb_test Q o Z ∧ ∃ x y v u, ((Q e e ∧ po_flip Q o x y) ∨ (¬ Q e e ∧ Q x y)) ∧
    ¬ Origin Q v ∧ Z x y v u ∧ Origin Q u

theorem rpb_contact (w : rw_marked Q e o f M D P) (h : ap_value Q e o x y a) :
    ((Q e e ∧ po_flip Q o x y) ∨ (¬ Q e e ∧ Q x y)) ↔ IntrinsicSum Q e a o := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have eq : IntrinsicSum Q e a o ↔ SameRow Q a n :=
    ⟨fun z => an_unique w z en,fun r => (ag_rows w am_refl r am_refl).mpr en⟩
  have read := ac_contacts w h en
  have rn := (an_axis w en).1
  rcases rt_decide w with pos|neg
  · have test := (eq.trans (ac_level w h.1 rn (((an_map w).1.2.2 en en).mp pos))).trans read.2.symm
    exact ⟨fun d => test.mpr ((d.resolve_right (fun z => z.1 pos)).2),
      fun hit => .inl ⟨pos,test.mp hit⟩⟩
  have test := (eq.trans (ac_level w h.1 rn ((an_contact w en).resolve_left neg))).trans read.1.symm
  exact ⟨fun d => test.mpr ((d.resolve_left (fun z => neg z.1)).2),
    fun hit => .inr ⟨neg,test.mp hit⟩⟩

theorem rpb_force (w : rw_marked Q e o f M D P) (law : rpb_law Q e o Z)
    (z : Z x y v u) : rmv Q e o x y v u := by
  obtain ⟨p,i,j,k,l,contact,nk,d,ol⟩ := law
  obtain ⟨a,ij,_⟩ := ap_total w i j
  obtain ⟨b,c,h,m,s⟩ := rpb_include w p d
  have hit : rmv_slide Q e o (rpb_coeff Q e Z) i j k o :=
    ⟨b,c,h,m,(ag_rows w am_refl am_refl ((am_is_zero w).mp ol)).mp s⟩
  have total (x y v) : ∃ u, rmv_slide Q e o (rpb_coeff Q e Z) x y v u := by
    obtain ⟨t,g⟩ := p.1 x y v
    exact ⟨t,rpb_include w p g⟩
  have l' := rmv_shared w total (rpb_adj w p) ij ((rpb_contact w ij).mp contact)
    (fun ko => nk ((am_is_zero w).mpr ko)) hit
  exact (rmv_force w l').mp (rpb_include w p z)

theorem rpb_iff (w : rw_marked Q e o f M D P) :
    rpb_law Q e o Z ↔ (∀ x y v, ∃ u, Z x y v u) ∧
      ∀ {x y v u}, Z x y v u → rmv Q e o x y v u := by
  refine ⟨fun h => ⟨h.1.1,fun z => rpb_force w h z⟩,?_⟩
  rintro ⟨total,sub⟩
  refine ⟨⟨total,?_,?_,?_⟩,?_⟩
  · intro k x a y v u b nk xu ab xa
    obtain ⟨i,j,h,m,s⟩ := sub xu
    obtain ⟨l,t,p,r,d⟩ := sub ab
    have ia := am_move w r (ap_unique w p h) am_refl am_refl
    exact (an_group w).reversible.compatible nk (fun _ _ => Iff.rfl) (ad_compare w nk m ia xa) s d
  · intro y v u z
    obtain ⟨a,b,h,m,s⟩ := sub z
    have ob := (am_is_zero w).mpr ((am_zero w m).mpr (.inr am_refl))
    exact (an_group w).single s ((an_group w).reversible.zero ob v).2
  · intro x y v k u t l r
    obtain ⟨a,uk,_⟩ := ap_total w u k
    obtain ⟨b,vt,_⟩ := ap_total w v t
    exact (ap_contact uk).trans (((rmv_adj w (sub l) (sub r) uk vt) e).trans (ap_contact vt).symm)
  · obtain ⟨n,en,_⟩ := (an_group w).inverse e
    obtain ⟨u,z⟩ := total n e e
    have on' := rmv_unique w (sub z) (rmv_collapse w en)
    exact ⟨n,e,e,u,(rpb_contact w (ap_scalar w (an_axis w en).1)).mpr en,
      fun h => am_one_live w ((am_is_zero w).mp h),z,(am_is_zero w).mpr on'⟩

theorem rpb_realizes (w : rw_marked Q e o f M D P) :
    rpb_law Q e o (rmv Q e o) :=
  (rpb_iff w).mpr ⟨rmv_total w,fun z => z⟩

theorem rpb_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧ rpb_law Q e o (rmv Q e o) ∧
      (∀ Z, rpb_test Q o Z → ∀ {x y v k u t a b}, Z x y v u → Z y x k t →
        ap_value Q e o u k a → ap_value Q e o v t b → SameRow Q a b) ∧
      ∀ Z, rpb_law Q e o Z ↔ (∀ x y v, ∃ u, Z x y v u) ∧
        ∀ {x y v u}, Z x y v u → rmv Q e o x y v u := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  exact ⟨e,o,f,M,D,P,w,rpb_realizes w,fun _ p _ _ _ _ _ _ _ _ l r =>
    rpb_adj w p (rpb_include w p l) (rpb_include w p r),fun _ => rpb_iff w⟩

#print axioms rpb_test
#print axioms rpb_coeff
#print axioms rpb_coeff_total
#print axioms rpb_slide
#print axioms rpb_axis
#print axioms rpb_include
#print axioms rpb_edge
#print axioms rpb_level
#print axioms rpb_join
#print axioms rpb_fibre
#print axioms rpb_transfer
#print axioms rpb_same
#print axioms rpb_scale
#print axioms rpb_scalar
#print axioms rpb_adj
#print axioms rpb_law
#print axioms rpb_contact
#print axioms rpb_force
#print axioms rpb_iff
#print axioms rpb_realizes
#print axioms rpb_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
