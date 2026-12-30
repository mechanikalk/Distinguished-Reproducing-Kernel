import RHRepeatModulus
import RHNormDifference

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
variable {K L : X → X → X → Prop}

/-- If u=t−a and v=t−b then t(a+b)+uv=ab+t². -/
theorem repeat_center (w : rw_marked Q e o f M D P)
    (au : IntrinsicSum Q a u t) (bv : IntrinsicSum Q b v t)
    (ab : am_mul Q e o a b p) (uv : am_mul Q e o u v q)
    (tt : am_mul Q e o t t n) (sum : IntrinsicSum Q a b s)
    (ts : am_mul Q e o t s r) (pn : IntrinsicSum Q p n z) : IntrinsicSum Q r q z := by
  have g := an_group w
  obtain ⟨m,em,_⟩ := g.inverse e
  obtain ⟨i,ui,_⟩ := g.inverse u
  obtain ⟨j,vj,_⟩ := g.inverse v
  have mm := (an_left w em).mpr (an_swap w em)
  have ij := aq_quad w mm uv ((an_left w em).mpr ui) ((an_left w em).mpr vj) am_one_left
  exact norm_difference w (ro_back w au ui) (ro_back w bv vj) ab tt sum ts pn ij

/-- A common sum and product determine the two rows in either order.
    Subtract a from both c and d. The remaining product must vanish. -/
theorem repeat_split (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b t) (cd : IntrinsicSum Q c d t)
    (p : am_mul Q e o a b n) (q : am_mul Q e o c d n) :
    SameRow Q a c ∨ SameRow Q a d := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have ra := ad_axis w p
  obtain ⟨i,ai⟩ := g.reversible.onto a c
  obtain ⟨j,aj⟩ := g.reversible.onto a d
  obtain ⟨_,aa,_⟩ := am_total w ra a
  obtain ⟨_,at',_⟩ := am_total w ra t
  obtain ⟨_,ij,_⟩ := am_total w (az_diff_axis w ra (ad_axis w q) ai) j
  have prod := norm_difference w ai aj q aa cd at' (an_swap w (ag_distrib w ab aa p at')) ij
  rcases (am_zero w ij).mp (g.cancel prod (zero _).2 am_refl) with io|jo
  · exact .inl (g.single (zero a).2 ((ag_rows w am_refl io am_refl).mp ai))
  exact .inr (g.single (zero a).2 ((ag_rows w am_refl jo am_refl).mp aj))

/-- The two squared magnitudes determine the sum of the compact
    pair by cancellation of two. Its product is already known. -/
theorem repeat_polynomial (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (ai : IntrinsicSum Q a i t) (bj : IntrinsicSum Q b j t)
    (ck : IntrinsicSum Q c k t) (dl : IntrinsicSum Q d l t)
    (ab : am_mul Q e o a b p) (cd : am_mul Q e o c d p)
    (ij : am_mul Q e o i j q) (kl : am_mul Q e o k l q) :
    SameRow Q a c ∨ SameRow Q a d := by
  have g := an_group w
  have rt := an_sum_axis w am_unit am_unit two
  obtain ⟨n,tt,_⟩ := am_total w rt t
  obtain ⟨_,pn⟩ := g.reversible.toProbeSum.total p n
  obtain ⟨s,first⟩ := g.reversible.toProbeSum.total a b
  obtain ⟨r,next⟩ := g.reversible.toProbeSum.total c d
  obtain ⟨_,ts,_⟩ := am_total w rt s
  obtain ⟨_,tr,_⟩ := am_total w rt r
  have left := repeat_center w ai bj ab ij tt first ts pn
  have right := repeat_center w ck dl cd kl tt next tr pn
  have rs := (am_cancel w (ri_two_live w two) tr ts).mpr
    (g.cancel (an_swap w right) (an_swap w left) am_refl)
  exact repeat_split w first ((ag_rows w am_refl am_refl rs).mp next) ab cd

/-- The two reports are allowed to choose different orientations.
    Together they recover the original pairing in one common order.
    No uniqueness of the names on the scalar axis is used. -/
theorem repeat_unordered (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) (hk : Contact.Echo K x y u v) (hl : Contact.Echo L x y u v) :
    ap_value Q e o u v a ∨ ap_value Q e o v u a := by
  have g := an_group w
  obtain ⟨_,two⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨_,yx,_⟩ := ap_total w y x
  obtain ⟨_,uv,_⟩ := ap_total w u v
  obtain ⟨_,vu,_⟩ := ap_total w v u
  obtain ⟨b,i,hb,hi,eb,bi⟩ := repeat_shifts w two xy
  obtain ⟨c,j,hc,hj,_,cj⟩ := repeat_shifts w two yx
  obtain ⟨d,k,hd,hk',ed,dk⟩ := repeat_shifts w two uv
  obtain ⟨r,l,hr,hl',er,rl⟩ := repeat_shifts w two vu
  obtain ⟨p,bc,_⟩ := am_total w (hs_axis w hb) c
  obtain ⟨q,ij,_⟩ := am_total w (hs_axis w hi) j
  have dr : am_mul Q e o d r p := by
    refine repeat_face w ?_ hb hc hd hr hk bc
    intro x y u v z a b
    obtain ⟨m,h,mz⟩ := (hs_compact w).mp ((k' _ _ _).mp a)
    obtain ⟨n,h',nz⟩ := (hs_compact w).mp ((k' _ _ _).mp b)
    exact ⟨m,n,z,h,h',mz,nz⟩
  have kl : am_mul Q e o k l q := repeat_face (K:=L) w
    (fun _ _ _ _ _ h j => repeat_denominators w l' h j) hi hj hk' hl' hl ij
  rcases repeat_polynomial w two bi cj dk rl bc dr ij kl with bd|br
  · exact .inl (ap_compat w uv am_refl am_refl (g.cancel ed eb (am_rev bd)))
  exact .inr (ap_compat w vu am_refl am_refl (g.cancel er eb (am_rev br)))

#print axioms repeat_center
#print axioms repeat_split
#print axioms repeat_polynomial
#print axioms repeat_unordered
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
