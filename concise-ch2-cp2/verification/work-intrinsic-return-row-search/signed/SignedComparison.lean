import SignedRecovery
import SignedMeasure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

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

#print axioms hs_zero_translate
#print axioms hs_comparison_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
