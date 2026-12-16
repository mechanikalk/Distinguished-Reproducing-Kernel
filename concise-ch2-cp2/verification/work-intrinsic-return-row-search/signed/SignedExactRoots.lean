import SignedExactInverse
import SignedAltRectangle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

variable {H J A B : X → X → Prop}

/-- Any image of a live mark under a forward pair is live. -/
theorem hs_exact_live_image (zero : Origin Q o) (live : ¬ Origin Q e)
    (p : pmv_pair Q H J) (ea : H e a) : ¬ SameRow Q a o := by
  intro ao
  apply live
  intro k ek
  obtain ⟨b,kb⟩ := p.2.1.1 k
  exact zero b ((ao b).mp (p.2.2 ea kb ek))

/-- Two motions evaluated at the same point agree if their
    second legs send a shared column to the unit. -/
theorem hs_exact_same_column (sym : ∀ i j, Q i j → Q j i)
    (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ i j, am_mul Q e o e i j ↔ SameRow Q i j)
    (p : pmv_pair Q H J) (q : pmv_pair Q A B) (ve : J v e) (we : B v e)
    (xy : H x y) (xz : A x z) : SameRow Q y z := by
  have swap {S T} (h : pmv_pair Q S T) : pmv_pair Q T S :=
    ⟨h.2.1,h.1,fun {_ _ _ _} r s t => sym _ _ (h.2.2 s r (sym _ _ t))⟩
  have r := hs_exact_reverse (reflect J H (swap p))
  have s := hs_exact_reverse (reflect B A (swap q))
  have nz := hs_exact_live_image zero live r ve
  intro k
  obtain ⟨t,tk⟩ := p.2.1.2.1 k
  obtain ⟨l,tl⟩ := q.2.1.1 t
  have kl : SameRow Q k l := hs_exact_cancel_input reflect unit nz
    (x := k) (y := l) (z := t) (.inr ⟨_,_,r,ve,tk⟩) (.inr ⟨_,_,s,we,tl⟩)
  have hl := ((reflect H J p).2.2 xy tk).symm.trans ((reflect A B q).2.2 xz tl)
  exact hl.trans ⟨fun h => sym _ _ ((kl z).mpr (sym _ _ h)),
    fun h => sym _ _ ((kl z).mp (sym _ _ h))⟩

/-- The action on an input has at most one output row.
    This follows by applying the reciprocal to both outputs. -/
theorem hs_exact_single (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ i j, am_mul Q e o e i j ↔ SameRow Q i j)
    (nz : ¬ SameRow Q a o)
    (h : am_mul Q e o a x y) (g : am_mul Q e o a x z) : SameRow Q y z := by
  obtain ⟨_,nb,_,ab,_⟩ := hs_exact_active reflect zero live unit a nz ⟨_,_,h⟩
  exact hs_exact_cancel_input reflect unit nb
    (hs_exact_undo reflect zero live unit ab h) (hs_exact_undo reflect zero live unit ab g)

/-- The same two roots must work for both mixed products. No
    commutation law for all movements is postulated. -/
theorem hs_exact_roots (sym : ∀ i j, Q i j → Q j i)
    (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ i j, am_mul Q e o e i j ↔ SameRow Q i j) :
    hs_rectangle Q e ↔
      ∀ a b, Aligned Q e a → Aligned Q e b → Origin Q a ∨ Origin Q b ∨
        ∃ u p t, (¬ SameRow Q u o) ∧ (¬ SameRow Q p o) ∧
          am_mul Q e o u u a ∧ am_mul Q e o p p b ∧
          am_mul Q e o u p t ∧ am_mul Q e o p u t := by
  have step {v u i j} (base : ∃ H J, pmv_pair Q H J ∧ H e u ∧ J v e)
      (test : ∃ A B, pmv_pair Q A B ∧ A i j ∧ B v e) : am_mul Q e o u i j := by
    obtain ⟨H,J,h,eu,ve⟩ := base
    obtain ⟨A,B,g,ij,we⟩ := test
    obtain ⟨z,iz⟩ := h.1.1 i
    have zj := hs_exact_same_column sym reflect zero live unit h g ve we iz ij
    exact hs_exact_alias (fun _ => Iff.rfl) zj (.inr ⟨H,J,h,eu,iz⟩)
  constructor
  · intro joint a b ea eb
    rcases joint a b ea eb with z|z|⟨u,v,p,q,t,r,s,m,n,i,j⟩
    · exact .inl z
    · exact .inr (.inl z)
    have nz {v u} (leg : ∃ H J, pmv_pair Q H J ∧ H e u ∧ J v e) : ¬ SameRow Q u o := by
      obtain ⟨_,_,h,eu,_⟩ := leg
      exact hs_exact_live_image zero live h eu
    exact .inr (.inr ⟨u,p,t,nz r,nz m,step r s,step m n,step r i,step m j⟩)
  intro roots a b ea eb
  rcases roots a b ea eb with z|z|⟨u,p,t,nu,np,aa,bb,up,pu⟩
  · exact .inl z
  · exact .inr (.inl z)
  obtain ⟨H,J,h,eu,ua⟩ := aa.resolve_left (fun r => nu r.1)
  obtain ⟨A,B,g,ep,pb⟩ := bb.resolve_left (fun r => np r.1)
  obtain ⟨v,ve⟩ := h.2.1.2.1 e
  obtain ⟨q,qe⟩ := g.2.1.2.1 e
  obtain ⟨i,pi⟩ := h.1.1 p
  obtain ⟨j,uj⟩ := g.1.1 u
  have it := hs_exact_single reflect zero live unit nu (.inr ⟨H,J,h,eu,pi⟩) up
  have jt := hs_exact_single reflect zero live unit np (.inr ⟨A,B,g,ep,uj⟩) pu
  exact .inr (.inr ⟨u,v,p,q,t,⟨H,J,h,eu,ve⟩,⟨H,J,h,ua,ve⟩,⟨A,B,g,ep,qe⟩,⟨A,B,g,pb,qe⟩,
    ⟨_,J,hs_exact_saturate h,⟨i,pi,it⟩,ve⟩,⟨_,B,hs_exact_saturate g,⟨j,uj,jt⟩,qe⟩⟩)

/-- The six placements in terms of comparisons on the recovered
    multiplication table. Both roots and the common mixed value
    are sought simultaneously. -/
theorem hs_exact_kernel_roots (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z)
    (keep : ∀ H J, pmv_pair (Links (fun i j t => F i j = t)) H J →
      ∀ x y u v, H x u → J y v → G u v = F x y) :
    let Q := Links (fun i j t => F i j = t)
    let e := F o o
    hs_rectangle Q e ↔
      ∀ a b, Aligned Q e a → Aligned Q e b → Origin Q a ∨ Origin Q b ∨
        ∃ u p t, (¬ SameRow Q u o) ∧ (¬ SameRow Q p o) ∧
          am_mul Q e o u u a ∧ am_mul Q e o p p b ∧
          am_mul Q e o u p t ∧ am_mul Q e o p u t := by
  intro Q e
  obtain ⟨_,_,_,_,zero,live,_,rows,_⟩ := hs_exact_whole F G o c left right many next agree
  have reflect := (hs_exact_invert F G o c left right many next agree keep).1
  exact hs_exact_roots (fun _ _ h => h.elim Or.inr Or.inl) reflect zero live rows

/-- If there is a nontrivial self-inverse coefficient, the
    equal-target case alone gives a four-cycle at the unit.
    All four arrows belong to one forward movement. Its first
    and third images are distinct mutual reciprocals. -/
theorem hs_exact_quarter (sym : ∀ i j, Q i j → Q j i)
    (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ i j, am_mul Q e o e i j ↔ SameRow Q i j)
    (joint : hs_rectangle Q e) (square : am_mul Q e o d d e)
    (diff : ¬ SameRow Q d e) :
    ∃ u v H J, pmv_pair Q H J ∧ H e u ∧ H u d ∧ H d v ∧ H v e ∧
      am_mul Q e o u u d ∧ am_mul Q e o u v e ∧ am_mul Q e o v u e ∧
      (¬ SameRow Q u v) ∧ (¬ SameRow Q u e) ∧ (¬ SameRow Q u d) ∧
      (¬ SameRow Q v e) ∧ (¬ SameRow Q v d) ∧
      ∀ x z, (∃ s t w, am_mul Q e o u x s ∧ am_mul Q e o u s t ∧
        am_mul Q e o u t w ∧ am_mul Q e o u w z) ↔ SameRow Q x z := by
  obtain ⟨nd,⟨A,B,g,ed,_⟩,_⟩ := hs_exact_reciprocal reflect zero live square
  have al := (g.1.2.2 ed e).mp ⟨e,.inl rfl,fun _ => Iff.rfl⟩
  have ad : ¬ Origin Q d := fun z => nd
    (fun k => ⟨fun q => (z k q).elim,fun q => (zero k q).elim⟩)
  rcases (hs_exact_roots sym reflect zero live unit).mp joint d d al al with
    z|z|⟨u,_,_,nu,_,root,_⟩
  · exact (ad z).elim
  · exact (ad z).elim
  obtain ⟨H,J,p,eu,ud⟩ := root.resolve_left (fun r => nu r.1)
  let twice (S : X → X → Prop) (x y : X) := ∃ t, S x t ∧ S t y
  have line {S} (m : LineMotion Q S) : LineMotion Q (twice S) := by
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨t,it⟩ := m.1 i
      obtain ⟨j,tj⟩ := m.1 t
      exact ⟨j,t,it,tj⟩
    · intro j
      obtain ⟨t,tj⟩ := m.2.1 j
      obtain ⟨i,it⟩ := m.2.1 t
      exact ⟨i,t,it,tj⟩
    rintro _ _ ⟨_,h,r⟩ k
    exact (m.2.2 h k).trans (m.2.2 r k)
  have pp : pmv_pair Q (twice H) (twice J) := by
    refine ⟨line p.1,line p.2.1,?_⟩
    rintro _ _ _ _ ⟨_,h,r⟩ ⟨_,j,s⟩ q
    exact p.2.2 r s (p.2.2 h j q)
  have step {x y} (h : H x y) : am_mul Q e o u x y := .inr ⟨H,J,p,eu,h⟩
  have dbl {x y z} (h : H x y) (j : H y z) : am_mul Q e o d x z :=
    .inr ⟨_,_,pp,⟨u,eu,ud⟩,⟨y,h,j⟩⟩
  obtain ⟨v,dv⟩ := p.1.1 d
  obtain ⟨t,vt⟩ := p.1.1 v
  have te := hs_exact_single reflect zero live unit nd (dbl dv vt) square
  have uv : am_mul Q e o u v e := hs_exact_alias (fun _ => Iff.rfl) te (step vt)
  have vu := (hs_exact_reciprocal reflect zero live uv).2.2
  have single := fun {x y z} => hs_exact_single (x := x) (y := y) (z := z) reflect zero live unit nu
  have separate {x y z w} (h : H x y) (j : H z w) (r : SameRow Q x z) :
      SameRow Q y w := single (hs_exact_input r (step h)) (step j)
  have ue : ¬ SameRow Q u e := fun h => diff (fun k => (separate ud eu h k).trans (h k))
  have vd : ¬ SameRow Q v d := fun h =>
    diff (fun k => (h k).symm.trans (single (step dv) (hs_exact_input h uv) k))
  refine ⟨u,v,_,J,hs_exact_saturate p,⟨u,eu,fun _ => Iff.rfl⟩,⟨d,ud,fun _ => Iff.rfl⟩,
    ⟨v,dv,fun _ => Iff.rfl⟩,⟨t,vt,te⟩,root,uv,vu,?_,ue,?_,?_,vd,?_⟩
  · exact fun h => diff (single (hs_exact_input h root) uv)
  · exact fun h => vd (fun k => (separate ud dv h k).symm)
  · exact fun h => ue (single (step eu) (hs_exact_input h uv))
  intro x z
  have double {a b c} (ab : am_mul Q e o u a b) (bc : am_mul Q e o u b c) :
      am_mul Q e o d a c := by
    obtain ⟨i,ai⟩ := p.1.1 a
    obtain ⟨j,ij⟩ := p.1.1 i
    have jc := single (step ij) (hs_exact_input (single ab (step ai)) bc)
    exact hs_exact_alias (fun _ => Iff.rfl) jc (dbl ai ij)
  have once := hs_exact_roundtrip reflect zero live unit square x z
  constructor
  · rintro ⟨_,_,_,a,b,c,h⟩
    exact once.mp ⟨_,double a b,double c h⟩
  intro xz
  obtain ⟨i,xi⟩ := p.1.1 x
  obtain ⟨j,ij⟩ := p.1.1 i
  obtain ⟨k,jk⟩ := p.1.1 j
  obtain ⟨l,kl⟩ := p.1.1 k
  have xl := (hs_exact_roundtrip reflect zero live unit square x l).mp ⟨j,dbl xi ij,dbl jk kl⟩
  exact ⟨i,j,k,step xi,step ij,step jk,
    hs_exact_alias (fun _ => Iff.rfl) (fun a => (xl a).symm.trans (xz a)) (step kl)⟩

#print axioms hs_exact_live_image
#print axioms hs_exact_same_column
#print axioms hs_exact_single
#print axioms hs_exact_roots
#print axioms hs_exact_kernel_roots
#print axioms hs_exact_quarter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
