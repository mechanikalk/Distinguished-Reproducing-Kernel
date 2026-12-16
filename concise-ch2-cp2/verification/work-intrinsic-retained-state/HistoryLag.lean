import HistoryExact


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

variable {S : X → Prop} {R : X → X → Prop} {n : Nat}

theorem diagonal_square (law : ReturnsAt K e f o) (mx : Mark (Links K) e x)
    (xx : Times (Links K) e f x x a) (row : K x x d) : NormBelow (Links K) e f a d := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  obtain ⟨b,up⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) (product_axis xx)
  obtain ⟨c,bb⟩ := p.product up.1 up.1
  obtain ⟨v,cb⟩ := p.product (product_axis bb) up.1
  have out := (Growth.evaluate p mx mx xx up bb cb).1
  have eq := datum_functional law.datum _ _ _ _ ((ag _ _ _).mpr out) row
  subst v
  have ma := mark_mul p mx mx xx
  have mb := mark_add p (depth_unit p) ma up
  have mc := mark_mul p mb mb bb
  have cd := norm_mul p (unit_central ab) (nonnegative p anc mc) (p.unit_right mc.radial) cb
    ⟨a,nonnegative p anc ma,up⟩
  exact norm_trans p anc ⟨e,unit_square p,op.commute p.origin up⟩
    (norm_trans p anc (Growth.increase p anc ab mb bb) cd)

theorem quarter_iff (law : ReturnsAt K e f o) (row : K x x d)
    (dd : Times (Links K) e f d d r) :
    (∃ w u, Weight K e f x 2 w ∧ Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u)
      ↔ NormBelow (Links K) e f r m := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨w,wt,sw,nw,only⟩ := weight law x 2
  have inv : Times (Links K) e f r w e := by
    obtain ⟨d',v,entry,⟨q,⟨_,⟨_,rfl⟩,ed⟩,qd⟩,bal⟩ := wt
    obtain rfl := datum_functional law.datum _ _ _ _ row entry
    obtain rfl := p.incidence.rays.single ed (p.unit_left (product_axes dd).1)
    exact p.incidence.rays.single qd dd ▸ bal
  constructor
  · rintro ⟨b,u,wb,mb,eu⟩
    have eq := only _ wb
    subst b
    exact (norm_mul_iff p (unit_central ab) sw nw (ab inv) (ab mb)).mp eu
  rintro ⟨v,sv,add⟩
  obtain ⟨u,mw⟩ := p.product add.1 (norm_square_fixed p sw).1
  exact ⟨w,u,wt,mw,norm_mul p (unit_central ab) sw (ab inv) (ab mw) ⟨v,sv,add⟩⟩

/-- For the strict branch the next state contains no adequate scale.
    Two steps suffice, using an actual returned label at T = 1/4. -/
theorem two_steps (law : ReturnsAt K e f o) (hn : 1 ≤ n) :
    ∃ x d h r, Growth.Stage K n x ∧ K x x d ∧ Layer K n d ∧ K d d h ∧ Layer K (n+1) h ∧
      Times (Links K) e f d d r ∧
      (∀ m, Growth.Stage K (n+1) m → ∀ (i j : Nat) (w u : X), 1 ≤ j → Decays K e f i j →
        Temperature.Response K e f x i j w → Times (Links K) e f m w u →
        ¬ NormBelow (Links K) e f e u) ∧
      (∀ m, (∀ y, Growth.Stage K n y → ∃ w u, Weight K e f y 2 w ∧
        Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u) ↔ NormBelow (Links K) e f r m) ∧
      NormBelow (Links K) e f r h := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
  obtain ⟨x,d,sx,_,row,fd,md,_,_,top,all,strict⟩ := exact_scale law n
  obtain ⟨h,out,_,dh,_⟩ := Growth.bound p anc ab md
  have kh := (ag _ _ _).mpr out
  have fh : Layer K (n+1) h :=
    ⟨.inr ⟨d,d,fd.1,fd.1,kh⟩,fun sh => dh.2 (norm_antisymm p ((norm_test p anc _ _).mp dh.1) (top h sh))⟩
  obtain ⟨r,dd⟩ := p.product md.radial md.radial
  refine ⟨x,d,h,r,sx,row,fd,kh,fh,dd,?_,?_,diagonal_square law md dd kh⟩
  · intro m sm i j w u hj dec resp mw eu
    have lt := strict hn i j w m u hj ((sharp law).mp dec) resp mw eu
    exact lt.2 (norm_antisymm p ((norm_test p anc _ _).mp lt.1) (top m sm))
  intro m
  refine ⟨fun ok => (quarter_iff law row dd).mp (ok x sx),?_⟩
  intro rm y sy
  obtain ⟨v,_,ky,_⟩ := Release.rises law y
  have vd := (visible_iff law ky).mp ((all d).mpr (norm_refl p md.radial) y sy)
  obtain ⟨_,_,marked⟩ := stage_max law (n+1)
  have mv := (marked v (.inr ⟨y,y,sy,sy,ky⟩)).1
  obtain ⟨q,vv⟩ := p.product mv.radial mv.radial
  exact (quarter_iff law ky vv).mpr (norm_trans p anc (Growth.products p anc ab mv md vd vd vv dd) rm)

#print axioms diagonal_square
#print axioms quarter_iff
#print axioms two_steps
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
