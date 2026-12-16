import ReturnArithmeticForm
import ReturnArithmeticCommutative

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


variable {p q r s n l' t' q' : X}

/-- The complementary fraction t is obtained by normalizing the product
    of the cross readings. Its complement q is projective quadrance, or
    the spread between the directions represented by x and y. -/
def aq_read (Q : X → X → Prop) (e o x y q t : X) :=
  ∃ a b c d r s, ap_value Q e o x x a ∧ ap_value Q e o y y b ∧
    ap_value Q e o x y c ∧ ap_value Q e o y x d ∧
    am_mul Q e o a b r ∧ am_mul Q e o c d s ∧ ¬ SameRow Q r o ∧
    IntrinsicSum Q q t e ∧ am_mul Q e o t r s

theorem aq_comm (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (rb : Aligned Q e b) : am_mul Q e o b a c := by
  obtain ⟨d,ba,_⟩ := am_total w rb a
  exact am_move w ba am_refl am_refl (az_commute w (ap_star_add w) ba ab)

theorem aq_star (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (yx : ap_value Q e o y x b) : am_star Q e o a b := by
  obtain ⟨c,_,ac,_⟩ := am_star_total w xy.1
  exact am_star_move w ac am_refl (ap_unique w (ap_swap w xy ac) yx)

theorem aq_star_zero (w : rw_marked Q e o f M D P)
    (ab : am_star Q e o a b) : SameRow Q b o ↔ SameRow Q a o :=
  ⟨am_star_congr w (am_star_rev w ab) am_star_zero,am_star_congr w ab am_star_zero⟩

theorem aq_live (w : rw_marked Q e o f M D P) (ab : am_mul Q e o a b c)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) : ¬ SameRow Q c o :=
  fun h => ((am_zero w ab).mp h).elim na nb

/-- The criterion is independent of the names of the four readings and
    of the products supplied as numerator and denominator. -/
theorem aq_gram (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b)
    (xy : ap_value Q e o x y c) (yx : ap_value Q e o y x d)
    (ab : am_mul Q e o a b r) (cd : am_mul Q e o c d s) :
    aq_read Q e o x y q t ↔
      ¬ SameRow Q r o ∧ IntrinsicSum Q q t e ∧ am_mul Q e o t r s := by
  refine ⟨?_,fun ⟨nr,h,m⟩ => ⟨a,b,c,d,r,s,xx,yy,xy,yx,ab,cd,nr,h,m⟩⟩
  rintro ⟨_,_,_,_,_,_,u,v,i,j,l,k,n,h,m⟩
  have left := am_congr w l ab (ap_unique w u xx) (ap_unique w v yy)
  have right := am_congr w k cd (ap_unique w i xy) (ap_unique w j yx)
  exact ⟨fun ro => n (am_trans left ro),h,am_move w m am_refl left right⟩

theorem aq_unique (w : rw_marked Q e o f M D P)
    (h : aq_read Q e o x y q t) (k : aq_read Q e o x y q' t') :
    SameRow Q q q' ∧ SameRow Q t t' := by
  obtain ⟨a,b,c,d,r,s,xx,yy,xy,yx,ab,cd,nr,sum,m⟩ := h
  obtain ⟨_,sum',m'⟩ := (aq_gram w xx yy xy yx ab cd).mp k
  have rr := am_closed w ab yy.1
  have tt := (am_cancel w nr (aq_comm w m rr) (aq_comm w m' rr)).mpr am_refl
  have h' := (ag_rows w am_refl tt am_refl).mp sum
  exact ⟨(an_group w).cancel (an_swap w h') (an_swap w sum') am_refl,tt⟩

theorem aq_swap (w : rw_marked Q e o f M D P)
    (h : aq_read Q e o x y q t) : aq_read Q e o y x q t := by
  obtain ⟨a,b,c,d,r,s,xx,yy,xy,yx,ab,cd,nr,sum,m⟩ := h
  exact ⟨b,a,d,c,r,s,yy,xx,yx,xy,aq_comm w ab yy.1,aq_comm w cd yx.1,nr,sum,m⟩

theorem aq_laws (w : rw_marked Q e o f M D P) (h : aq_read Q e o x y q t) :
    IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
    (SameRow Q t o ↔ ap_value Q e o x y o) ∧
    (SameRow Q q e ↔ ap_value Q e o x y o) := by
  obtain ⟨a,b,c,d,r,s,xx,yy,xy,yx,ab,cd,nr,sum,m⟩ := h
  have g := an_group w
  have rr := am_closed w ab yy.1
  have sr := am_anti w (aq_star w xx xx) (aq_star w yy yy) ab (aq_comm w ab yy.1)
  have ss := am_anti w (aq_star w xy yx) (aq_star w yx xy) cd cd
  have rt := ad_axis w m
  have rq := az_diff_axis w rt am_unit (an_swap w sum)
  obtain ⟨u,ru,tu,_⟩ := am_star_total w rt
  obtain ⟨v,uv,_⟩ := am_total w ru r
  have sv := am_anti w tu sr m (aq_comm w uv rr)
  have eq := (am_cancel w nr (aq_comm w m rr) (aq_comm w uv rr)).mpr
    (am_star_congr w ss sv am_refl)
  have tt := am_star_move w tu am_refl (am_rev eq)
  obtain ⟨j,_,qj,_⟩ := am_star_total w rq
  obtain ⟨k,jt⟩ := g.reversible.total j t
  have ek := am_star_congr w am_star_one (ap_star_add w qj tt sum jt) am_refl
  have qeq := g.cancel (an_swap w sum) (an_swap w jt) ek
  have orth : SameRow Q t o ↔ ap_value Q e o x y o := by
    constructor
    · intro h
      have so := (am_zero w m).mpr (.inl h)
      have co := ((am_zero w cd).mp so).elim id (aq_star_zero w (aq_star w xy yx)).mp
      exact ap_compat w xy am_refl am_refl co
    intro h
    have so := (am_zero w cd).mpr (.inl (ap_unique w xy h))
    exact ((am_zero w m).mp so).resolve_right nr
  refine ⟨sum,am_star_move w qj am_refl (am_rev qeq),tt,orth,?_⟩
  apply Iff.trans _ orth
  have eo := (g.reversible.zero g.origin e).2
  exact ⟨fun h => g.cancel ((ag_rows w h am_refl am_refl).mp sum) eo am_refl,
    fun h => g.cancel (an_swap w ((ag_rows w am_refl h am_refl).mp sum)) (an_swap w eo) am_refl⟩


/-- Existence and uniqueness on exactly the nonzero-denominator domain. -/
theorem aq_domain (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b) :
    (¬ SameRow Q a o ∧ ¬ SameRow Q b o) ↔ ∃ q t, aq_read Q e o x y q t ∧
      (∀ i j, aq_read Q e o x y i j → SameRow Q i q ∧ SameRow Q j t) ∧
      IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
      (SameRow Q t o ↔ ap_value Q e o x y o) ∧
      (SameRow Q q e ↔ ap_value Q e o x y o) := by
  constructor
  · rintro ⟨na,nb⟩
    obtain ⟨c,xy,_⟩ := ap_total w x y
    obtain ⟨d,yx,_⟩ := ap_total w y x
    obtain ⟨r,ab,_⟩ := am_total w xx.1 b
    obtain ⟨s,cd,_⟩ := am_total w xy.1 d
    have nr := aq_live w ab na nb
    obtain ⟨t,tr⟩ := ap_divide w (am_closed w ab yy.1) (am_closed w cd yx.1) nr
    obtain ⟨q,tq⟩ := (an_group w).reversible.onto t e
    have h : aq_read Q e o x y q t := ⟨a,b,c,d,r,s,xx,yy,xy,yx,ab,cd,nr,an_swap w tq,tr⟩
    exact ⟨q,t,h,fun _ _ other => aq_unique w other h,aq_laws w h⟩
  rintro ⟨_,_,⟨_,_,_,_,_,_,u,v,_,_,ab,_,nr,_⟩,_⟩
  exact ⟨fun h => nr ((am_zero w ab).mpr (.inl (am_trans (ap_unique w u xx) h))),
    fun h => nr ((am_zero w ab).mpr (.inr (am_trans (ap_unique w v yy) h)))⟩

theorem aq_diagonal (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (na : ¬ SameRow Q a o) : aq_read Q e o x x o e := by
  obtain ⟨r,aa,_⟩ := am_total w xx.1 a
  exact ⟨a,a,a,a,r,r,xx,xx,xx,xx,aa,aa,aq_live w aa na na,
    ((an_group w).reversible.zero (ra_origin w) e).1,am_one_left⟩

theorem aq_quad (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (ij : am_mul Q e o i j k)
    (ai : am_mul Q e o a i x) (bj : am_mul Q e o b j y)
    (ck : am_mul Q e o c k z) : am_mul Q e o x y z := by
  obtain ⟨u,bu,_⟩ := am_total w (ad_axis w bj) k
  obtain ⟨v,iv,_⟩ := am_total w (ad_axis w ij) y
  obtain ⟨r,ar,_⟩ := am_total w (ad_axis w ab) v
  have uv := az_actions w (ap_star_add w) ij bu bj iv
  have cr := am_compose w ab (am_move w bu am_refl am_refl uv) ar
  exact am_move w (am_compose w ai iv ar) am_refl am_refl (am_congr w cr ck am_refl am_refl)

/-- Scaling the second argument uses the adjoint scalar. -/
theorem aq_second (w : rw_marked Q e o f M D P)
    (yx : ap_value Q e o y x b) (lm : am_star Q e o l m)
    (lx : am_mul Q e o l x u) (mb : am_mul Q e o m b c) :
    ap_value Q e o y u c := by
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨v,la,_⟩ := am_total w (ad_axis w lx) a
  have vc := am_anti w lm (aq_star w xy yx) la (aq_comm w mb yx.1)
  exact ap_swap w (ap_linear w xy lx la) vc

theorem aq_norm (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (lx : am_mul Q e o l x u)
    (lm : am_star Q e o l m) (norm : am_mul Q e o l m n)
    (na : am_mul Q e o n a b) : ap_value Q e o u u b := by
  obtain ⟨i,mi,_⟩ := am_total w (am_star_axis w (am_star_rev w lm)) a
  obtain ⟨j,lj,_⟩ := am_total w (ad_axis w lx) i
  have jb := am_congr w (am_compose w norm mi lj) na am_refl am_refl
  exact ap_linear w (aq_second w xx lm lx mi) lx (am_move w lj am_refl am_refl jb)

/-- Both the numerator and denominator acquire the same nonzero factor. -/
theorem aq_scale (w : rw_marked Q e o f M D P)
    (lx : am_mul Q e o l x u) (nl : ¬ SameRow Q l o)
    (h : aq_read Q e o x y q t) : aq_read Q e o u y q t := by
  obtain ⟨a,b,c,d,r,s,xx,yy,xy,yx,ab,cd,nr,sum,tr⟩ := h
  have rl := ad_axis w lx
  obtain ⟨m,rm,lm,_⟩ := am_star_total w rl
  obtain ⟨n,norm,_⟩ := am_total w rl m
  have rn := am_closed w norm rm
  have nn := aq_live w norm nl (fun h => nl ((aq_star_zero w lm).mp h))
  obtain ⟨a',na',_⟩ := am_total w rn a
  obtain ⟨c',lc',_⟩ := am_total w rl c
  obtain ⟨d',md',_⟩ := am_total w rm d
  obtain ⟨r',rr,_⟩ := am_total w rn r
  obtain ⟨s',ss,_⟩ := am_total w rn s
  obtain ⟨v,tv,_⟩ := am_total w (ad_axis w tr) r'
  have vs := az_actions w (ap_star_add w) rr tv tr ss
  exact ⟨a',b,c',d',r',s',aq_norm w xx lx lm norm na',yy,
    ap_linear w xy lx lc',aq_second w yx lm lx md',am_compose w na' ab rr,
    aq_quad w norm cd lc' md' ss,aq_live w rr nn nr,sum,am_move w tv am_refl am_refl vs⟩

theorem aq_rescaling (w : rw_marked Q e o f M D P)
    (lx : am_mul Q e o l x u) (my : am_mul Q e o m y v)
    (nl : ¬ SameRow Q l o) (nm : ¬ SameRow Q m o) :
    aq_read Q e o x y q t ↔ aq_read Q e o u v q t := by
  have inv {i a b} (ia : am_mul Q e o i a b) (ni : ¬ SameRow Q i o) :
      ∃ j, am_mul Q e o j b a ∧ ¬ SameRow Q j o := by
    obtain ⟨j,rj,nj,_,_,ji,_⟩ := am_inverse w (ad_axis w ia) ni
    obtain ⟨c,jc,_⟩ := am_total w rj b
    have ca := am_congr w (am_compose w ji ia jc) am_one_left am_refl am_refl
    exact ⟨j,am_move w jc am_refl am_refl ca,nj⟩
  obtain ⟨_,iu,ni⟩ := inv lx nl
  obtain ⟨_,jv,nj⟩ := inv my nm
  exact ⟨fun h => aq_swap w (aq_scale w my nm (aq_swap w (aq_scale w lx nl h))),
    fun h => aq_swap w (aq_scale w jv nj (aq_swap w (aq_scale w iu ni h)))⟩

/-- The normalized reading equals the fraction of the self-pairing
    carried by the projection on y. The complementary fraction is
    carried by the orthogonal residual. -/
theorem aq_projection (w : rw_marked Q e o f M D P)
    (h : aq_read Q e o x y q t) (xx : ap_value Q e o x x a) :
    ∃ k u v i j, am_mul Q e o k y u ∧ IntrinsicSum Q u v x ∧
      ap_value Q e o v y o ∧ ap_value Q e o v u o ∧ ap_value Q e o u v o ∧
      ap_value Q e o u u i ∧ ap_value Q e o v v j ∧ IntrinsicSum Q i j a ∧
      am_mul Q e o t a i ∧ am_mul Q e o q a j := by
  have g := an_group w
  have zero := g.reversible.zero g.origin
  obtain ⟨a',b,c,d,r,s,xx',yy,xy,yx,ab',cd,nr,qt,tr⟩ := h
  have ab := am_move w ab' (ap_unique w xx' xx) am_refl am_refl
  have nb : ¬ SameRow Q b o := fun bo => nr ((am_zero w ab).mpr (.inr bo))
  obtain ⟨k,kb⟩ := ap_divide w yy.1 xy.1 nb
  have rk := ad_axis w kb
  obtain ⟨u,ky,_⟩ := am_total w rk y
  obtain ⟨v,uv⟩ := g.reversible.onto u x
  have uy := ap_linear w yy ky kb
  obtain ⟨l,vy,_⟩ := ap_total w v y
  obtain ⟨n,cl⟩ := g.reversible.total c l
  have lo := g.cancel cl (zero c).2 (ap_unique w (ap_add w uy vy uv cl) xy)
  have vy' := ap_compat w vy am_refl am_refl lo
  obtain ⟨m,rm,km,_⟩ := am_star_total w rk
  have vu := aq_second w vy' km ky (am_zero_right w rm)
  have uv' := ap_swap w vu am_star_zero
  obtain ⟨i,ii,_⟩ := ap_total w u u
  obtain ⟨j,jj,_⟩ := ap_total w v v
  have ux := ap_swap w (ap_add w ii vu uv (zero i).2) (aq_star w ii ii)
  have vx := ap_swap w (ap_add w uv' jj uv (zero j).1) (aq_star w jj jj)
  obtain ⟨z,iz⟩ := g.reversible.total i j
  have ij := (ag_rows w am_refl am_refl (ap_unique w (ap_add w ux vx uv iz) xx)).mp iz
  obtain ⟨p,kp,_⟩ := am_total w rk d
  have ki := am_move w kp am_refl am_refl (ap_unique w (ap_linear w yx ky kp) ux)
  have bi : am_mul Q e o b i s := by
    obtain ⟨h,bo,_⟩ := am_total w yy.1 i
    exact am_move w bo am_refl am_refl
      (am_congr w (am_compose w (aq_comm w kb yy.1) ki bo) cd am_refl am_refl)
  obtain ⟨p,tp,_⟩ := am_total w (ad_axis w tr) a
  have bp := aq_comm w (am_compose w tp ab tr) yy.1
  have ti := am_move w tp am_refl am_refl ((am_cancel w nb bp bi).mpr am_refl)
  obtain ⟨m,qm,_⟩ := am_total w (az_diff_axis w (ad_axis w tr) am_unit (an_swap w qt)) a
  have im := ad_right w g (an_swap w qt) ti qm am_one_left
  exact ⟨k,u,v,i,j,ky,uv,vy',vu,uv',ii,jj,ij,ti,
    am_move w qm am_refl am_refl (g.cancel im ij am_refl)⟩

/-- The spread times the product of self-pairings is the Gram determinant.
    This version is division free, with subtraction expressed by addition. -/
theorem aq_spread (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b)
    (xy : ap_value Q e o x y c) (yx : ap_value Q e o y x d)
    (ab : am_mul Q e o a b r) (cd : am_mul Q e o c d s) :
    (∃ t, aq_read Q e o x y q t) ↔
      ¬ SameRow Q r o ∧ ∃ j, am_mul Q e o q r j ∧ IntrinsicSum Q j s r := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨nr,qt,tr⟩ := (aq_gram w xx yy xy yx ab cd).mp h
    have rq := az_diff_axis w (ad_axis w tr) am_unit (an_swap w qt)
    obtain ⟨j,qj,_⟩ := am_total w rq r
    exact ⟨nr,j,qj,ad_right w (an_group w) qt qj tr am_one_left⟩
  rintro ⟨nr,j,qj,js⟩
  have g := an_group w
  obtain ⟨t,qt⟩ := g.reversible.onto q e
  have rt := az_diff_axis w (ad_axis w qj) am_unit qt
  obtain ⟨v,tv,_⟩ := am_total w rt r
  have jv := ad_right w g qt qj tv am_one_left
  exact ⟨t,(aq_gram w xx yy xy yx ab cd).mpr
    ⟨nr,qt,am_move w tv am_refl am_refl (g.cancel jv js am_refl)⟩⟩


/-- At a vanishing diagonal reading no positive contact can survive. -/
theorem aq_null (w : rw_marked Q e o f M D P) (h : ap_value Q e o v v o) :
    Origin Q v := by
  intro t vt
  have vo := ap_equal w (fun z => z t vt) h (ap_zero w v)
  exact an_nonisotropic w vt (fun k rk vk => ra_origin w k ((vo k rk).mp vk))

theorem aq_nonnull (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x x a) (na : ¬ SameRow Q a o) : ¬ Origin Q x :=
  fun z => na (ap_unique w h (ap_null w z x))

/-- Nonempty rows are exactly the allowed representatives. -/
theorem aq_range (w : rw_marked Q e o f M D P) :
    (∃ q t, aq_read Q e o x y q t) ↔ ¬ Origin Q x ∧ ¬ Origin Q y := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,xx,yy,_,_,ab,_,nr,_⟩
    exact ⟨aq_nonnull w xx (fun h => nr ((am_zero w ab).mpr (.inl h))),
      aq_nonnull w yy (fun h => nr ((am_zero w ab).mpr (.inr h)))⟩
  rintro ⟨nx,ny⟩
  obtain ⟨a,xx,_⟩ := ap_total w x x
  obtain ⟨b,yy,_⟩ := ap_total w y y
  obtain ⟨q,t,h,_⟩ := (aq_domain w xx yy).mp
    ⟨fun h => nx (aq_null w (ap_compat w xx am_refl am_refl h)),
      fun h => ny (aq_null w (ap_compat w yy am_refl am_refl h))⟩
  exact ⟨q,t,h⟩

/-- Vanishing quadrance detects equality of projective directions,
    including distinct names and distinct nonzero rescalings. -/
theorem aq_zero (w : rw_marked Q e o f M D P) (h : aq_read Q e o x y q t) :
    SameRow Q q o ↔ Aligned Q x y := by
  obtain ⟨nx,ny⟩ := (aq_range w).mp ⟨q,t,h⟩
  constructor
  · intro qo
    obtain ⟨a,xx,_⟩ := ap_total w x x
    obtain ⟨k,u,v,i,j,ky,uv,_,_,_,_,vv,_,_,qj⟩ := aq_projection w h xx
    have jo := (am_zero w qj).mpr (.inl qo)
    have vz := aq_null w (ap_compat w vv am_refl am_refl jo)
    have ux := (an_group w).single ((an_group w).reversible.zero vz u).2 uv
    rcases am_move w ky am_refl am_refl ux with ⟨_,xo⟩|⟨_,_,p,_,yx⟩
    · exact (nx ((am_is_zero w).mpr xo)).elim
    exact total_aligned_flip (p.1.aligned yx)
  intro al
  obtain ⟨H,J,p,yx⟩ := af_orbit w ny nx (total_aligned_flip al)
  obtain ⟨k,ek⟩ := p.1.1 e
  obtain ⟨b,yy,_⟩ := ap_total w y y
  have nb : ¬ SameRow Q b o := fun h => ny (aq_null w (ap_compat w yy am_refl am_refl h))
  exact (aq_unique w h (aq_scale w (am_of p ek yx) (rw_excluded w p ek)
    (aq_diagonal w yy nb))).1

#print axioms aq_read
#print axioms aq_comm
#print axioms aq_star
#print axioms aq_star_zero
#print axioms aq_live
#print axioms aq_gram
#print axioms aq_unique
#print axioms aq_swap
#print axioms aq_laws
#print axioms aq_domain
#print axioms aq_diagonal
#print axioms aq_quad
#print axioms aq_second
#print axioms aq_norm
#print axioms aq_scale
#print axioms aq_rescaling
#print axioms aq_projection
#print axioms aq_spread
#print axioms aq_null
#print axioms aq_nonnull
#print axioms aq_range
#print axioms aq_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
