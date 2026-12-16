import NativeAreaTransposeActions

/-! The unit-column test on a transposed table passes exactly when
all axial scalars are fixed by conjugation. Compare each scalar and
its conjugate at three successive translates to remove cube ambiguity. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Conjugate Plus)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i j x y z w u v : X}
variable {K : X → X → X → Prop}

variable (p : ReciprocalPanel Q e f i)
include p

omit p in
theorem transpose_entry {b : Bool} (form : Projective.form Q e b x y u)
    (cube : Cube Q e u z) (read : ReadLabel Q e b z w) : Dual Q e b x y w := by
  cases b
  · exact ⟨u,form,z,cube,read⟩
  · exact ⟨u,form,(show z=w from read) ▸ cube⟩

theorem transpose_common_cube {b : Bool} (form : Projective.form Q e b x y u)
    (back : Projective.form Q e b y x v) (k : Dual Q e b x y z) (l : Dual Q e b y x z) :
    ∃ t, Cube Q e u t ∧ Cube Q e v t := by
  obtain ⟨_,h,c⟩ := k
  obtain ⟨_,g,d⟩ := l
  have one {x y s t} (a : Projective.form Q e b x y s) (a' : Projective.form Q e b x y t) :=
    p.moves.form_unique p.reflection p.projection ((p.form_iff _ _ _ _).mp a) ((p.form_iff _ _ _ _).mp a')
  obtain rfl := one h form
  obtain rfl := one g back
  cases b
  · obtain ⟨_,left,r⟩ := c
    obtain ⟨_,right,s⟩ := d
    exact ⟨_,left,(reciprocal_single p s r) ▸ right⟩
  · exact ⟨z,c,d⟩

variable (b : Bool) (a : Agree K (Dual Q e b))
include b a

theorem transpose_shift_test (test : ScaleTest Q e (Transposed K) b) (cx : Conjugate Q e f x y) :
    ∃ z, Cube Q e x z ∧ Cube Q e y z := by
  obtain ⟨u,ru,h⟩ := chart_form p b cx.1
  have g := (p.form_iff _ _ _ _).mpr (p.signed_hermitian ((p.form_iff _ _ _ _).mp h) cx)
  obtain ⟨z,_,l,_⟩ := transpose_value p b a u e
  exact transpose_common_cube p h g (test u z ru l) ((a e u z).mp l)

theorem transpose_scale_iff (clean : ∀ x, ¬ Q x x) :
    ScaleTest Q e (Transposed K) b ↔ ∀ x y, Conjugate Q e f x y → x=y := by
  constructor
  · intro test x y c
    obtain ⟨_,g,r,_⟩ := p.toPanel
    obtain ⟨_,ho⟩ := r.origin
    obtain ⟨_,add⟩ := g.sum_exists ho c.1 (.inl rfl)
    obtain ⟨_,sub⟩ := g.solve ho (.inl rfl) c.1
    obtain ⟨_,ca⟩ := g.conjugate_exists r add.1
    obtain ⟨_,cs⟩ := g.conjugate_exists r ((g.vertical ho).mpr sub).axes.2.1
    have unit := g.conj_unit r
    obtain ⟨_,k,l⟩ := transpose_shift_test p b a test c
    obtain ⟨_,kp,lp⟩ := transpose_shift_test p b a test ca
    obtain ⟨_,km,lm⟩ := transpose_shift_test p b a test cs
    exact interpolate p clean add ((g.conj_plus r c unit ca).mp add)
      (g.commute ho sub) (g.commute ho ((g.conj_plus r unit cs c).mp sub)) k l kp lp km lm
  · intro fixed x z _ l
    obtain ⟨t,_,g,_⟩ := p.dual_value b x e
    exact fixed t z (transpose_star p b a ((a _ _ _).mpr g) l) ▸ g

theorem transpose_agree_iff (clean : ∀ x, ¬ Q x x) :
    Agree (Transposed K) (Dual Q e b) ↔ ∀ x y, Conjugate Q e f x y → x=y := by
  apply Iff.trans _ (transpose_scale_iff p b a clean)
  apply (calibrate p b).trans
  exact ⟨fun h => h.2.2,fun t => ⟨fun x y => (transpose_value p b a x y).imp fun _ h => h.2.1,
    transpose_projects p b a,t⟩⟩

theorem transpose_recompute (clean : ¬ Q e e) : Agree (Recompute (Transposed K)) K := by
  have edges := transpose_incidence p b a
  have pole := (transpose_pole p b a).symm.trans (a.pole.trans (p.table_sign clean b))
  have clear : ¬ TableEdges (Transposed K) e e := fun h => clean ((edges _ _).mpr h)
  have test : SignAt (Transposed K) e b := ⟨fun _ => pole,fun hit => False.elim (clear hit)⟩
  intro x y z
  apply Iff.trans _ (a x y z).symm
  constructor
  · rintro ⟨o,t,s,row,sign,value⟩
    obtain rfl := ((transpose_constant p b a _ _).mp row).2
    have eq : s=b := by
      have agree := (sign.1 clear).symm.trans pole
      cases s <;> cases b
      · rfl
      · exact Bool.noConfusion (agree.mp rfl)
      · exact Bool.noConfusion (agree.mpr rfl)
      · rfl
    exact eq ▸ (edges.dual _ _ _ _ _).mpr value
  · intro k
    obtain ⟨_,ho⟩ := p.incidence.origin
    exact ⟨_,e,b,(transpose_constant p b a _ _).mpr ⟨ho,rfl⟩,test,(edges.dual _ _ _ _ _).mp k⟩

theorem transpose_generated_iff (clean : ¬ Q e e) :
    Generated (Transposed K) ↔ Agree (Transposed K) (Dual Q e b) := by
  constructor
  · intro gen
    obtain ⟨_,_,_,r⟩ := generated_iff.mp gen
    exact fun x y z => (r.again x y z).trans
      ((transpose_recompute p b a clean x y z).trans (a x y z))
  · exact fun h => ⟨_,_,_,_,b,geometric_iff.mpr p,h⟩

#print axioms transpose_entry
#print axioms transpose_common_cube
#print axioms transpose_shift_test
#print axioms transpose_scale_iff
#print axioms transpose_agree_iff
#print axioms transpose_recompute
#print axioms transpose_generated_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
