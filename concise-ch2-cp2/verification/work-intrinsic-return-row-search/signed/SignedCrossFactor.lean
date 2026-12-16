import SignedCrossing

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- The second use of closure factors every nonblank axial position
    into one inverse-partner motion and one common motion. -/
theorem hs_cross_factor (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (all : hs_axis_closure Q e) (ea : Aligned Q e a) (na : ¬ Origin Q a) :
    ∃ A D r, sc_pair Q A (fun x y => A y x) ∧ sc_pair Q D D ∧ A e r ∧ D r a := by
  let S := fun x => ∃ A D r, sc_pair Q A (fun i j => A j i) ∧ sc_pair Q D D ∧ A e r ∧ D r x
  have idpair : sc_pair Q Eq (fun x y => y = x) := by
    refine hs_replace_partner sym (sc_refl Q) (rb_shift_back (sc_refl Q)) ?_
    intro x u v xu vx
    cases xu
    cases vx
    exact fun _ => Iff.rfl
  have init : S e := ⟨Eq,Eq,e,idpair,sc_refl Q,rfl,rfl⟩
  refine (all S init ?_ a ea).resolve_left na
  rintro H G h x z y ⟨A,D,r,p,d,er,rx⟩ xz (zy|yz)
  · have c := hs_cross_common sym comm h
    exact ⟨A,_,r,p,sc_join d c,er,x,rx,z,xz,zy⟩
  have t := hs_cross_inverse sym h
  have u := hs_compose_inverse sym comm p t
  obtain ⟨b,rb⟩ := t.1.1 r
  obtain ⟨v,bv⟩ := d.1.1 b
  have vy : SameRow Q v y := comm t d rb bv rx ⟨z,xz,yz⟩
  obtain ⟨C,c,sat⟩ := hs_expand_common sym d
  exact ⟨_,C,b,u,c,⟨r,er,rb⟩,sat _ _ _ bv vy⟩

/-- A factorization at the mark controls both legs everywhere.
    The first legs agree on outputs and the partners agree on inputs. -/
theorem hs_pair_faithful (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (p : sc_pair Q H G) (q : sc_pair Q A B) (ha : H e a) (aa : A e a) :
    (∀ {x u v}, H x u → A x v → SameRow Q u v) ∧
    (∀ {x y z}, G x z → B y z → SameRow Q x y) := by
  have both := pmv_of (sc_join p (rb_shift_back q))
  have ee : Chain H (fun i j => A j i) e e := ⟨a,ha,aa⟩
  constructor
  · intro x u v xu xv
    obtain ⟨t,tu⟩ := q.1.2.1 u
    have xt := rw_motion_fixed (x := x) (z := t) sym axes off both ee ⟨u,xu,tu⟩
    exact rw_pair_congr q tu xv (fun k => (xt k).symm)
  intro x y z xz yz
  exact rw_motion_other sym axes off both ee
    (show Chain G (fun i j => B j i) x y from ⟨z,xz,yz⟩)

/-- In the factorization H = D after A, the partner acts by D after
    the inverse of A. Forward crossing cancels A and backward crossing
    cancels D. The two resulting square laws hold on all input rows. -/
theorem hs_cross_squares (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (all : hs_axis_closure Q e) (ne : ¬ Origin Q e) (h : sc_pair Q H G) :
    ∃ A D, sc_pair Q A (fun i j => A j i) ∧ sc_pair Q D D ∧
      (∀ x z y, H x z → G z y → ∀ b v, D x b → D b v → SameRow Q v y) ∧
      (∀ x z y, H x z → G y z → ∀ b v, A x b → A b v → SameRow Q v y) := by
  obtain ⟨a,ea⟩ := h.1.1 e
  have al := (h.1.2.2 ea e).mp (rw_align (.inl rfl))
  obtain ⟨A,D,r,p,d,er,ra⟩ := hs_cross_factor sym comm all al
    (fun blank => ne ((sc_origin h ea).mpr blank))
  have m := sc_join p d
  have eq := hs_pair_faithful sym axes off h m ea ⟨r,er,ra⟩
  refine ⟨A,D,p,d,?_,?_⟩
  · intro x z y xz zy b v xb bv
    obtain ⟨u,xu⟩ := p.1.1 x
    obtain ⟨w,uw⟩ := d.1.1 u
    obtain ⟨q,bq⟩ := p.1.1 b
    have zw := eq.1 xz (show Chain A D x w from ⟨u,xu,uw⟩)
    have wq := comm p d xu uw xb bq
    obtain ⟨l,ly⟩ := m.2.1.2.1 y
    have zl := eq.2 zy ly
    have ql : SameRow Q q l := fun k => ((zw k).trans (wq k)).symm.trans (zl k)
    exact rw_pair_congr (sc_swap sym m)
      (show Chain (fun i j => A j i) D q v from ⟨b,bq,bv⟩) ly ql
  intro x z y xz yz b v xb bv
  obtain ⟨w,bw⟩ := d.1.1 b
  have zw := eq.1 xz (show Chain A D x w from ⟨b,xb,bw⟩)
  obtain ⟨l,lz⟩ := m.2.1.2.1 z
  have yl := eq.2 yz lz
  have lv := (ge_rows (sc_swap sym m) lz
    (show Chain (fun i j => A j i) D v w from ⟨b,bv,bw⟩)).mpr zw
  exact fun k => ((yl k).trans (lv k)).symm

#print axioms hs_cross_factor
#print axioms hs_pair_faithful
#print axioms hs_cross_squares
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
