import RHPointScale

set_option autoImplicit false
set_option genInjectivity false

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

-- Adapted from SignedLines.lean 76–99 and SignedBasis.lean 18–151.
-- The base already supplies the scaling of three coordinates.
theorem hp_line_laws (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s)
    (h : hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v q t) :
    IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
      (SameRow Q q e ↔ hp_exterior Q e o sign A.1 x B.1 y F.1 u G.1 v o) ∧
      ∀ i j, hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v i j → SameRow Q q i ∧ SameRow Q t j := by
  have tz := (hp_line_iff w left right).mp h
  obtain ⟨sum,sq,st,_,unit⟩ := hs_laws w (hs_read_swap w tz)
  exact ⟨sum,sq,st,unit.trans (hp_lagrange w left right).symm,
    fun _ _ g => hs_read_unique w tz ((hp_line_iff w left right).mp g)⟩

/-- This includes independent choices of nonzero volume for the two poles.
    A volume factor acts by its adjoint on the corresponding pole. -/
theorem hp_volume (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o)
    (il : am_star Q e o i l) (jm : am_star Q e o j m)
    (lt : am_mul Q e o l T.1 a) (lp : am_mul Q e o l p b)
    (mz : am_mul Q e o m Z.1 c) (ms : am_mul Q e o m s d) :
    hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v q t ↔
      hs_read Q e o sign a b c d q t :=
  (hp_line_iff w left right).trans (hs_projective w
    (fun z' => ni ((aq_star_zero w il).mp z')) (fun z' => nj ((aq_star_zero w jm).mp z'))
    lt lp mz ms)

/-- One coordinate of a linear combination. -/
def hp_combine (Q : X → X → Prop) (e o l k a b r : X) :=
  ∃ i j, am_mul Q e o l a i ∧ am_mul Q e o k b j ∧ IntrinsicSum Q i j r

def hp_span (Q : X → X → Prop) (e o l k : X) (A B U : X × X × X) :=
  hp_combine Q e o l k A.1 B.1 U.1 ∧ hp_combine Q e o l k A.2.1 B.2.1 U.2.1 ∧
    hp_combine Q e o l k A.2.2 B.2.2 U.2.2

/-- The columns of [[a,b],[c,d]] give U and V. Singular matrices are allowed. -/
def hp_change (Q : X → X → Prop) (e o : X) (A B U V : X × X × X) (r : X) :=
  ∃ a b c d, hp_minor Q e o a b c d r ∧ hp_span Q e o a c A B U ∧ hp_span Q e o b d A B V

theorem hp_smul_total (w : rw_marked Q e o f M D P) (rl : Aligned Q e l)
    (A : X × X × X) : ∃ U, hp_smul Q e o l A U := by
  obtain ⟨i,ai,_⟩ := am_total w rl A.1
  obtain ⟨j,bj,_⟩ := am_total w rl A.2.1
  obtain ⟨k,ck,_⟩ := am_total w rl A.2.2
  exact ⟨(i,j,k),ai,bj,ck⟩

theorem hp_change_axis (w : rw_marked Q e o f M D P)
    (h : hp_change Q e o A B U V r) : Aligned Q e r := by
  obtain ⟨_,_,_,_,det,ac,bd⟩ := h
  obtain ⟨_,_,_,cx,_⟩ := ac.1
  obtain ⟨_,_,_,dx,_⟩ := bd.1
  exact hp_minor_axis w (ad_axis w cx) (ad_axis w dx) det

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

theorem hp_change_wedge (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B)
    (h : hp_wedge Q e o A B C) (g : hp_change Q e o A B U V r)
    (scale : hp_smul Q e o r C W) : hp_wedge Q e o U V W := by
  obtain ⟨_,_,_,_,det,ac,bd⟩ := g
  exact ⟨hp_two w ha.2.1 ha.2.2 hb.2.1 hb.2.2 det h.1
      ac.2.1 ac.2.2 bd.2.1 bd.2.2 scale.1,
    hp_two w ha.2.2 ha.1 hb.2.2 hb.1 det h.2.1
      ac.2.2 ac.1 bd.2.2 bd.1 scale.2.1,
    hp_two w ha.1 ha.2.1 hb.1 hb.2.1 det h.2.2 ac.1 ac.2.1 bd.1 bd.2.1 scale.2.2⟩

theorem hp_correct_scale (w : rw_marked Q e o f M D P)
    (ct : hp_correct Q e o sign C T) (rm : am_star Q e o r m)
    (rc : hp_smul Q e o r C W) (mt : hp_smul Q e o m T Z) : hp_correct Q e o sign W Z := by
  obtain ⟨i,j,ca,di,ej,ib,jc⟩ := ct
  obtain ⟨u,mi,_⟩ := am_total w (ad_axis w mt.1) i
  obtain ⟨v,mj,_⟩ := am_total w (ad_axis w mt.1) j
  exact ⟨u,v,ac_star_product w rm ca rc.1 mt.1,ac_star_product w rm di rc.2.1 mi,
    ac_star_product w rm ej rc.2.2 mj,hs_sign_scale w ib mi mt.2.1,
    hs_sign_scale w jc mj mt.2.2⟩

/-- For every change of the two spanning columns, including determinant
    zero, the new pole is multiplied by the adjoint of the determinant. -/
theorem hp_covariance (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p)
    (g : hp_change Q e o A B U V r) (xu : hp_coords Q e o f U u) (yv : hp_coords Q e o f V v) :
    ∃ m Z s, am_star Q e o r m ∧ hp_smul Q e o m T Z ∧ am_mul Q e o m p s ∧
      hp_polar Q e o f sign U u V v Z s := by
  obtain ⟨xa,yb,tp,C,ab,ct⟩ := left
  have rr := hp_change_axis w g
  obtain ⟨m,mm,rm,_⟩ := am_star_total w rr
  obtain ⟨W,rc⟩ := hp_smul_total w rr C
  obtain ⟨Z,mt⟩ := hp_smul_total w mm T
  obtain ⟨s,ms,_⟩ := am_total w mm p
  exact ⟨m,Z,s,rm,mt,ms,xu,yv,hp_coords_scale w tp mt ms,W,
    hp_change_wedge w xa.1 yb.1 ab g rc,hp_correct_scale w ct rm rc mt⟩

theorem hp_span_total (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (rl : Aligned Q e l) (rk : Aligned Q e k) :
    ∃ U u, hp_span Q e o l k A B U ∧ hp_coords Q e o f U u := by
  have one {a b : X} (ra : Aligned Q e a) (rb : Aligned Q e b) :
      ∃ z, hp_combine Q e o l k a b z ∧ Aligned Q e z := by
    obtain ⟨i,la,_⟩ := am_total w rl a
    obtain ⟨j,kb,_⟩ := am_total w rk b
    obtain ⟨z,ij⟩ := (an_group w).reversible.toProbeSum.total i j
    exact ⟨z,⟨i,j,la,kb,ij⟩,an_sum_axis w (am_closed w la ra) (am_closed w kb rb) ij⟩
  obtain ⟨i,ci,ri⟩ := one ha.1 hb.1
  obtain ⟨j,cj,rj⟩ := one ha.2.1 hb.2.1
  obtain ⟨z,cz,rz⟩ := one ha.2.2 hb.2.2
  have h : hp_axes Q e (i,j,z) := ⟨ri,rj,rz⟩
  obtain ⟨u,cu⟩ := hp_coords_total w h
  exact ⟨(i,j,z),u,⟨ci,cj,cz⟩,cu⟩

theorem hp_change_total (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d) :
    ∃ U V u v r, hp_minor Q e o a b c d r ∧ hp_span Q e o a c A B U ∧
      hp_span Q e o b d A B V ∧ hp_change Q e o A B U V r ∧
      hp_coords Q e o f U u ∧ hp_coords Q e o f V v := by
  obtain ⟨r,det⟩ := hp_minor_total w ra rb c d
  obtain ⟨U,u,ac,xu⟩ := hp_span_total w ha hb ra rc
  obtain ⟨V,v,bd,yv⟩ := hp_span_total w ha hb rb rd
  exact ⟨U,V,u,v,r,det,ac,bd,⟨a,b,c,d,det,ac,bd⟩,xu,yv⟩

theorem hp_line_basis (w : rw_marked Q e o f M D P)
    {x' y' u' v' : X}
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s)
    (g : hp_change Q e o A B U V i) (h : hp_change Q e o F G W C j)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o)
    (xu : hp_coords Q e o f U x') (yv : hp_coords Q e o f V y')
    (uw : hp_coords Q e o f W u') (vc : hp_coords Q e o f C v') :
    hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v q t ↔
      hp_line Q e o sign U.1 x' V.1 y' W.1 u' C.1 v' q t := by
  obtain ⟨_,_,_,il,lt,lp,first⟩ := hp_covariance w left g xu yv
  obtain ⟨_,_,_,jm,mz,ms,second⟩ := hp_covariance w right h uw vc
  exact (hp_volume w left right ni nj il jm lt.1 lp mz.1 ms).trans
    (hp_line_iff w first second).symm

#print axioms hp_line_laws
#print axioms hp_volume
#print axioms hp_smul_total
#print axioms hp_change_axis
#print axioms hp_two
#print axioms hp_change_wedge
#print axioms hp_correct_scale
#print axioms hp_covariance
#print axioms hp_span_total
#print axioms hp_change_total
#print axioms hp_line_basis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
