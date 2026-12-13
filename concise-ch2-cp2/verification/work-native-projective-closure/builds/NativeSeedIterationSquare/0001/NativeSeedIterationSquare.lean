import NativeSeedIterationPrefix

/-! A square determines its input up to sign. In a finite set of
marks, put a square in the positive colour and its reflection about
the opposite unit in the other colour. If two squares cannot add
to the opposite unit, this injection omits that unit. -/
set_option genInjectivity false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Opposite Conjugate Grid)
open PencilMoves (zero_axis product_axis cancel_factor)
open Projective (Mark plus)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z j a b : X} {C : X → Prop}

def SquareGap (Q : X → X → Prop) (e f : X) :=
  ∀ {x y a b j}, Mark Q e x → Mark Q e y → Times Q e f x x a → Times Q e f y y b →
    Opposite Q e f e j → Plus Q e f a b j → False

def Fold (Q : X → X → Prop) (e f j : X) (C : X → Prop) (x z : X) :=
  (C x ∧ Times Q e f x x z) ∨ (¬ C x ∧ ∃ a, Times Q e f x x a ∧ Plus Q e f a z j)

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem mark_fixed (m : Mark Q e x) : Conjugate Q e f x x := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  refine m.induction (fun a => Conjugate Q e f a a) ?_ ?_
  · intro z ho
    obtain ⟨_,cz⟩ := p.conjugate_exists r (zero_axis ho)
    obtain ⟨v,hv,_,g⟩ := p.conj_map r
    have eq := (g cz).symm.trans (p.zero_unique ((v.origin _).mp ho) ho)
    exact eq ▸ cz
  · intro x y _ cx s
    obtain ⟨_,ho⟩ := r.origin
    obtain ⟨_,cy⟩ := p.conjugate_exists r s.2.2.1
    have t := (h.plus_iff _ _ _).mp s
    exact p.single ho ((p.conj_plus r cx (p.conj_unit r) cy).mp t) t ▸ cy

theorem gap_of_grids (clean : ∀ {a b v}, Mark Q e a → Mark Q e b → Grid Q e f a b v → ¬ Q v v) :
    SquareGap Q e f := by
  intro x y a b j mx my xx yy neg s
  obtain ⟨v,g⟩ := h.moves.make _ _ mx.radial my.radial
  exact clean mx my g ((h.toPanel.edge
    ⟨_,_,_,_,_,_,_,_,g,g,h.mark_fixed mx,h.mark_fixed my,xx,yy,s⟩).mpr neg)

theorem same_square_sign (rx : Radial Q e x) (ry : Radial Q e y)
    (xx : Times Q e f x x z) (yy : Times Q e f y y z) :
    x=y ∨ Projective.opposite Q e x y := by
  obtain ⟨_,p,r,t⟩ := h.toPanel
  obtain ⟨o,ho⟩ := r.origin
  rcases p.axis_split r rx ry with eq|ne
  · exact .inl eq
  obtain ⟨d,xd⟩ := p.solve ho rx ry
  have nd : ¬ Origin Q d := fun zero => ne (p.single ho (p.plus_zero rx zero) xd)
  have rd := ((p.vertical ho).mpr xd).axes.2.1
  obtain ⟨_,xy⟩ := p.product_exists r t rx ry
  obtain ⟨_,u⟩ := p.product_exists r t rx rd
  obtain ⟨_,v⟩ := p.product_exists r t ry rd
  obtain ⟨_,sum⟩ := p.sum_exists ho rx ry
  obtain ⟨_,prod⟩ := p.product_exists r t sum.1 rd
  have left := p.left_dist r t h.no_box xd xx u xy
  have right := p.right_dist r t h.no_box xd xy (h.drawing_comm v) yy
  have dist := p.right_dist r t h.no_box sum u v prod
  have zero := p.cancel ho (p.regroup r t h.no_box left dist right)
    (p.plus_zero (product_axis xx) ho)
  have eq := p.right_cancel r t h.no_box nd (zero ▸ prod) (h.drawing_comm (h.mul_zero rd ho))
  exact .inr ⟨o,ho,(h.plus_iff _ _ _).mpr (eq ▸ sum)⟩

theorem fold_injective (sign : SignSplit Q e C) (gap : SquareGap Q e f) (neg : Opposite Q e f e j)
    (mx : Mark Q e x) (my : Mark Q e y) (l : Fold Q e f j C x z) (r : Fold Q e f j C y z) :
    x=y := by
  obtain ⟨_,p,k,_⟩ := h.toPanel
  obtain ⟨_,ho⟩ := k.origin
  rcases p.axis_split k mx.radial my.radial with eq|ne
  · exact eq
  have apart {u} (xx : Times Q e f x x u) (yy : Times Q e f y y u) : C x ↔ ¬ C y :=
    sign.2 _ _ mx my ne ((h.same_square_sign mx.radial my.radial xx yy).resolve_left ne)
  exfalso
  rcases l with ⟨cx,xx⟩|⟨nx,_,xx,s⟩ <;> rcases r with ⟨cy,yy⟩|⟨ny,_,yy,t⟩
  · exact (apart xx yy).mp cx cy
  · exact gap my mx yy xx neg t
  · exact gap mx my xx yy neg s
  · obtain rfl := p.cancel ho (p.commute ho s) (p.commute ho t)
    exact nx ((apart xx yy).mpr ny)

theorem fold_total (ho : Origin Q o) (mj : Mark Q e j) (last : plus Q e j e o)
    (sign : SignSplit Q e C) (mx : Mark Q e x) :
    ∃ z, Mark Q e z ∧ Fold Q e f j C x z := by
  obtain ⟨_,_,sq,_⟩ := h.ring.times _ _ mx.radial mx.radial
  have ms := h.mark_mul mx mx sq
  have xx := (h.times_iff _ _ _).mp sq
  rcases sign.1 x mx with cx|nx
  · exact ⟨_,ms,.inl ⟨cx,xx⟩⟩
  obtain ⟨_,rn,opp,_⟩ := h.ring.opposite _ ms.radial
  obtain ⟨_,_,sub,_⟩ := h.ring.plus _ _ mj.radial rn
  have sum := (h.ring.subtract _ _ _ _ mj.radial ms.radial opp).mpr sub
  exact ⟨_,h.mark_add mj (h.mark_neg ho mj last ms opp) sub,
    .inr ⟨nx,_,xx,(h.plus_iff _ _ _).mp sum⟩⟩

theorem fold_missing (ho : Origin Q o) (co : C o) (gap : SquareGap Q e f)
    (neg : Opposite Q e f e j) (mx : Mark Q e x) : ¬ Fold Q e f j C x j := by
  obtain ⟨_,p,r,t⟩ := h.toPanel
  rintro (⟨_,xx⟩|⟨nx,_,xx,s⟩)
  · exact gap mx (Mark.zero ho) xx (h.mul_zero (zero_axis ho) ho) neg
      (p.plus_zero (product_axis xx) ho)
  · have eq := p.cancel ho (p.commute ho s) (p.plus_zero s.1 ho)
    rcases p.origin_split r mx.radial with hx|nz
    · exact nx (p.zero_unique ho hx ▸ co)
    · have xo := cancel_factor (p.full_rays r t) nz (eq ▸ xx) (h.mul_zero mx.radial ho)
      exact nx (xo.symm ▸ co)

theorem no_return_of_gap (gap : SquareGap Q e f) : NoReturn Q e := by
  intro j o mj last ho
  have neg : Opposite Q e f e j := ⟨o,ho,h.moves.commute ho ((h.plus_iff _ _ _).mp last)⟩
  obtain ⟨S,fin,all⟩ := h.finite_marks ho mj last
  obtain ⟨C,sign,co⟩ := h.signs ho fin all
  have total (x) (sx : S x) : ∃ y, S y ∧ Fold Q e f j C x y := by
    obtain ⟨_,my,t⟩ := h.fold_total ho mj last sign ((all _).mp sx)
    exact ⟨_,(all _).mpr my,t⟩
  have hit := fin.onto (Fold Q e f j C) total
    (fun _ _ _ sx sy => h.fold_injective sign gap neg ((all _).mp sx) ((all _).mp sy))
  obtain ⟨_,sx,tx⟩ := hit j ((all _).mpr mj)
  exact h.fold_missing ho co gap neg ((all _).mp sx) tx

theorem no_return_of_grids
    (clean : ∀ {a b v}, Mark Q e a → Mark Q e b → Grid Q e f a b v → ¬ Q v v) :
    NoReturn Q e :=
  h.no_return_of_gap (h.gap_of_grids clean)

theorem no_return (clean : ∀ x, ¬ Q x x) : NoReturn Q e :=
  h.no_return_of_grids (fun {_ _ x} _ _ _ => clean x)

#print axioms mark_fixed
#print axioms gap_of_grids
#print axioms same_square_sign
#print axioms fold_injective
#print axioms fold_total
#print axioms fold_missing
#print axioms no_return_of_gap
#print axioms no_return_of_grids
#print axioms no_return
end ReciprocalPanel
#print axioms Fold
#print axioms SquareGap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
