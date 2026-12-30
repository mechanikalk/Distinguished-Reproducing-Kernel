import BDrDouble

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- If the two squared differences disagree, exactly one ordinate
    has changed sign. The second square is the square of the sum. -/
theorem bdr_signs (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (next : BUPoint Q e o A B u v)
    (pt' : BUPoint Q e o A B x a) (next' : BUPoint Q e o A B u b)
    (yp : IntrinsicSum Q y p v) (ar : IntrinsicSum Q a r b)
    (pp : am_mul Q e o p p i) (rr : am_mul Q e o r r j)
    (ne : ¬ SameRow Q i j) (yv : IntrinsicSum Q y v q) : am_mul Q e o q q j := by
  have grp := an_group w
  rcases bdr_sign w pt pt' with ya|ya <;> rcases bdr_sign w next next' with vb|vb
  · have pr := grp.cancel ((ag_rows w ya am_refl vb).mp yp) ar am_refl
    exact (ne (am_congr w pp rr pr pr)).elim
  · have qr := defect_assoc w (an_swap w yv) ((ag_rows w (am_rev ya) am_refl am_refl).mp ar) vb
    exact bs_neg_sq w rr (an_swap w qr)
  · have qr := grp.cancel (an_swap w (ro_back w (an_swap w yv) ya)) ar vb
    exact am_move w rr (am_rev qr) (am_rev qr) am_refl
  obtain ⟨s,pr⟩ := grp.reversible.toProbeSum.total p r
  have so := (rc_add_zero w am_refl).mp (an_swap w (bp_grid w yp ar vb ya pr))
  have neg := (ag_rows w am_refl am_refl so).mp pr
  exact (ne (am_congr w (bs_neg_sq w pp neg) rr am_refl am_refl)).elim

/-- Both lines have the same two input abscissas. The sum of the
    two cleared slope squares is exactly twice the sum of the two
    ordinate squares, also when a third abscissa repeats an input. -/
theorem bdr_squares (w : rw_marked Q e o f M D P)
    (ne : ¬ SameRow Q x u) (nz : ¬ SameRow Q z t)
    (first : BULine Q e o A B x u z) (second : BULine Q e o A B x u t)
    (xu : IntrinsicSum Q x u s) (sz : IntrinsicSum Q s z a) (st : IntrinsicSum Q s t b)
    (xg : IntrinsicSum Q x g u) (gg : am_mul Q e o g g h)
    (ah : am_mul Q e o a h i) (bh : am_mul Q e o b h j) (ji : IntrinsicSum Q j i k) :
    ∃ y v c d l, BUPoint Q e o A B x y ∧ BUPoint Q e o A B u v ∧
      am_mul Q e o y y c ∧ am_mul Q e o v v d ∧
      IntrinsicSum Q d c l ∧ IntrinsicSum Q l l k := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨y,v,p,_,pt,next,yp,pp,ai⟩ := bdr_gap w first xu sz xg gg
  obtain ⟨Y,V,r,_,pt',next',Yr,rr,bj⟩ := bdr_gap w second xu st xg gg
  have pi := am_move w pp am_refl am_refl (am_congr w ai ah am_refl am_refl)
  have rj := am_move w rr am_refl am_refl (am_congr w bj bh am_refl am_refl)
  have ng : ¬ SameRow Q g o := fun go => ne ((rc_add_zero w go).mp xg)
  have different : ¬ SameRow Q i j := fun ij =>
    nz (grp.cancel sz st (ho_cancel w (aq_live w gg ng ng) (am_move w ah am_refl am_refl ij) bh))
  obtain ⟨q,yv⟩ := plus y v
  have qj := bdr_signs w pt next pt' next' yp Yr pi rj different yv
  have ry := pt.2.1
  have rv := next.2.1
  obtain ⟨c,yy,_⟩ := am_total w (zr_axis w ry) y
  obtain ⟨d,vv,_⟩ := am_total w (zr_axis w rv) v
  obtain ⟨l,dc⟩ := plus d c
  obtain ⟨n,ll⟩ := plus l l
  have order := bdr_double w yy vv yv yp qj pi dc ll
  exact ⟨y,v,c,d,l,pt,next,yy,vv,dc,(ag_rows w am_refl am_refl (grp.single order ji)).mp ll⟩

#print axioms bdr_signs
#print axioms bdr_squares
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
