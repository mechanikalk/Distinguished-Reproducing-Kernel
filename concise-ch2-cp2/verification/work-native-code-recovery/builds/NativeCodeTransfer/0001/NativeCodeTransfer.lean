import NativeProfileSolution

/-! Transfer the local constraints pointwise. The identity on points
preserves the witnesses and the code streams, without turning an iff
into equality of propositions or of incidence predicates. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate AddPoint)
variable {X : Type} {Q R : X → X → Prop} {e f i : X}

namespace Transfer
variable (s : ∀ x y, Q x y ↔ R x y)
include s

private def label (s : ∀ x y, Q x y ↔ R x y) : Relabel Q R :=
  ⟨id,fun h => h,fun x => ⟨x,rfl⟩,s⟩

private theorem across (a b c d : X) :
    Across Q e f a b c d ↔ Across R e f a b c d :=
  exists_congr fun x => exists_congr fun y => exists_congr fun k =>
    and_congr ((label s).grid e f a b x) (and_congr ((label s).grid e f c d y)
      (and_congr ((label s).corner e f k) ((label s).same k x y)))

private theorem pair (a b c d : X) :
    RayPair Q e f a b c d ↔ RayPair R e f a b c d :=
  exists_congr fun x => exists_congr fun y =>
    and_congr ((label s).grid e f a b x) (and_congr ((label s).grid e f c d y)
      ((label s).radial x y))

private theorem scale (a x y : X) :
    Scale Q e f a x y ↔ Scale R e f a x y :=
  and_congr ((label s).radial e a) (exists_congr fun p => exists_congr fun q =>
    exists_congr fun u => exists_congr fun v =>
    and_congr ((label s).grid e f p q x) (and_congr ((label s).times e f a p u)
      (and_congr ((label s).times e f a q v) ((label s).grid e f u v y))))

private theorem add (x y z : X) :
    AddPoint Q e f x y z ↔ AddPoint R e f x y z :=
  exists_congr fun a => exists_congr fun b => exists_congr fun c => exists_congr fun d =>
    exists_congr fun u => exists_congr fun v =>
    and_congr ((label s).grid e f a b x) (and_congr ((label s).grid e f c d y)
      (and_congr ((label s).plus e f a c u) (and_congr ((label s).plus e f b d v)
        ((label s).grid e f u v z))))

private theorem pencils (p : LeanPencils Q e f) : LeanPencils R e f := by
  let g := label s
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨a,b,h⟩ := p.cover x
    exact ⟨a,b,(g.grid e f a b x).mp h⟩
  · intro a o x ho h
    exact p.strip a o x ((g.origin o).mpr ho) ((g.grid e f a o x).mpr h)
  · intro x a ha h
    exact (s a x).mp (p.reverse x a ((g.radial e a).mpr ha) ((s x a).mpr h))
  · intro a b c d x y u v h k j l o t
    exact (s u v).mp (p.swap a b c d x y u v
      ((g.grid e f a b x).mpr h) ((g.grid e f c d y).mpr k)
      ((g.grid e f b a u).mpr j) ((g.grid e f d c v).mpr l)
      ((or_congr (g.origin b) (or_congr (g.origin c) (g.origin d))).mpr o)
      ((s x y).mpr t))
  · intro y x z w u v a h j k l m n
    exact (s v y).mp (p.lines y x z w u v a
      ((or_congr (g.radial e x) (g.radial e z)).mpr h)
      ((s x y).mpr j) ((s z y).mpr k)
      ((add s x w z).mpr l) ((scale s a w u).mpr m) ((add s x u v).mpr n))

private theorem moves (p : PencilMoves Q e f) : PencilMoves R e f := by
  let g := label s
  refine ⟨pencils s p.grid,⟨?_,?_⟩,?_,?_⟩
  · intro a b c ha hb hc
    obtain ⟨d,hd⟩ := p.diagonal.cross a b c ((g.radial e a).mpr ha)
      ((g.radial e b).mpr hb) ((g.radial e c).mpr hc)
    exact ⟨d,fun t => (across s a b c t).symm.trans (hd t)⟩
  · intro a b c d h
    exact (across s a b d c).mp (p.diagonal.flip a b c d ((across s a b c d).mpr h))
  · obtain ⟨U,o,t,u⟩ := p.rise
    refine ⟨U,fun x hx => o x ((g.origin x).mpr hx),
      fun x hx => t x ((g.radial e x).mpr hx),?_⟩
    intro a b c d x y h j k
    exact (across s a x c y).mp (u a b c d x y ((across s a b c d).mpr h) j k)
  · intro o b c d u v ho h j k
    exact (pair s e u c v).mp (p.shear o b c d u v ((g.origin o).mpr ho)
      ((across s e b o u).mpr h) ((across s c d o v).mpr j) ((pair s e b c d).mpr k))

private theorem reflection (r : Reflection Q e f i) : Reflection R e f i := by
  obtain ⟨m,u,v,k,t⟩ := r
  let g := label s
  let j : Relabel R R := ⟨m.send,m.inj,m.onto,
    fun x y => (s x y).symm.trans ((m.respects x y).trans (s _ _))⟩
  refine ⟨j,u,v,(g.opposite e f i (m.send i)).mp k,?_⟩
  intro x w hx hw
  exact (s w x).symm.trans ((t x w ((g.radial e x).mpr hx) ((g.radial e w).mpr hw)).trans
    (exists_congr fun c => and_congr (g.times e f w (m.send x) c) (g.opposite e f e c)))

private theorem projection (p : Projection Q e f) : Projection R e f := by
  let g := label s
  intro a b z t hz h ht
  obtain ⟨u,y,k,l,n⟩ := p a b z t ((g.grid e f a b z).mpr hz)
    (fun o => h ((and_congr (g.origin a) (g.radial f z)).mp o)) ((g.radial e t).mpr ht)
  refine ⟨u,y,(g.grid e f t y u).mp k,(g.radial u z).mp l,?_⟩
  intro x v w i j m
  exact n x v w ((g.grid e f a b x).mpr i) ((g.grid e f t v w).mpr j) ((g.radial w x).mpr m)

private theorem no_box (h : ¬ Box Q) : ¬ Box R := by
  rintro ⟨x,y,z,w,a,b,c,d,u,v⟩
  exact h ⟨x,y,z,w,a,b,(s x z).mpr c,(s y z).mpr d,(s x w).mpr u,(s y w).mpr v⟩

private theorem integer (t : IntegerTerm) (x : X) :
    IntegerTerm.Draw Q e f t x ↔ IntegerTerm.Draw R e f t x := by
  let g := label s
  induction t generalizing x with
  | nat n => exact g.numeral e f n x
  | one => exact Iff.rfl
  | lit j =>
    cases j with
    | ofNat n => exact g.numeral e f n x
    | negSucc n =>
      exact exists_congr fun y => and_congr (g.numeral e f n.succ y) (g.opposite e f y x)
  | neg _ ih => exact exists_congr fun y => and_congr (ih y) (g.opposite e f y x)
  | add _ _ ih jh =>
    exact exists_congr fun y => and_congr (ih y)
      (exists_congr fun z => and_congr (jh z) (g.plus e f y z x))
  | sub _ _ ih jh =>
    exact exists_congr fun y => and_congr (ih y)
      (exists_congr fun z => and_congr (jh z) (g.difference e f y z x))
  | mul _ _ ih jh =>
    exact exists_congr fun y => and_congr (ih y)
      (exists_congr fun z => and_congr (jh z) (g.times e f y z x))

private theorem lt (x y : X) : PointLT Q e f x y ↔ PointLT R e f x y :=
  exists_congr fun n => exists_congr fun z =>
    and_congr ((label s).numeral e f n.succ z) ((label s).plus e f x z y)

private theorem int_equal (u v : IntegerTerm) :
    IntegerTerm.Equal Q e f u v ↔ IntegerTerm.Equal R e f u v :=
  exists_congr fun x => and_congr (integer s u x) (integer s v x)

private theorem int_less (u v : IntegerTerm) :
    IntegerTerm.Less Q e f u v ↔ IntegerTerm.Less R e f u v :=
  exists_congr fun x => and_congr (integer s u x)
    (exists_congr fun y => and_congr (integer s v y) (lt s x y))

private theorem nat_le (n m : Nat) : PointNatLE Q e f n m ↔ PointNatLE R e f n m :=
  exists_congr fun x => and_congr ((label s).numeral e f n x)
    (exists_congr fun y => and_congr ((label s).numeral e f m y) (or_congr Iff.rfl (lt s x y)))

private theorem code_test (z : GaussianCode) (m n r : IntegerTerm) :
    PointCode.Test Q e f z m n r ↔ PointCode.Test R e f z m n r :=
  and_congr (int_equal s _ _) (int_equal s _ _)

private theorem eval (t : GaussianTerm) (z : GaussianCode) :
    PointEval Q e f t z ↔ PointEval R e f t z := by
  induction t generalizing z with
  | zero => exact code_test s z _ _ _
  | one => exact code_test s z _ _ _
  | imag => exact code_test s z _ _ _
  | neg _ ih => exact exists_congr fun u => and_congr (ih u) (code_test s z _ _ _)
  | add _ _ ih jh =>
    exact exists_congr fun u => exists_congr fun v =>
      and_congr (ih u) (and_congr (jh v) (code_test s z _ _ _))
  | mul _ _ ih jh =>
    exact exists_congr fun u => exists_congr fun v =>
      and_congr (ih u) (and_congr (jh v) (code_test s z _ _ _))
  | inv _ ih =>
    exact exists_congr fun u => and_congr (ih u)
      (and_congr (not_congr (code_test s u _ _ _)) (code_test s ⟨1,0,0⟩ _ _ _))

private theorem positive (z : GaussianCode) : PointPositive Q e f z ↔ PointPositive R e f z :=
  and_congr (int_less s _ _) (int_equal s _ _)

private theorem near (z w : GaussianCode) (n : Nat) :
    PointNear Q e f z w n ↔ PointNear R e f z w n :=
  int_less s _ _

private theorem encoded (z : GaussianCode) (x : X) :
    PointEncoded Q e f i z x ↔ PointEncoded R e f i z x :=
  exists_congr fun t => and_congr (eval s t z) (term_map (label s) e f i t x)

private theorem within (x y : X) (z : GaussianCode) :
    PointWithin Q e f i x y z ↔ PointWithin R e f i x y z := by
  let g := label s
  have norm (u v : X) : NormGraph Q e f u v ↔ NormGraph R e f u v :=
    exists_congr fun w => and_congr (g.conjugate e f u w) (g.times e f w u v)
  exact exists_congr fun d => exists_congr fun a => exists_congr fun w =>
    exists_congr fun b => exists_congr fun r =>
    and_congr (g.difference e f x y d) (and_congr (norm d a)
      (and_congr (norm w b) (and_congr (g.plus e f a b r) (encoded s z r))))

private theorem rapid (u : Nat → X) :
    PointRapid Q e f i u ↔ PointRapid R e f i u :=
  exists_congr fun c => and_congr (forall_congr' fun n => encoded s (c n) (u n))
    (forall_congr' fun n => forall_congr' fun r => forall_congr' fun t =>
      imp_congr (nat_le s n r) (imp_congr (nat_le s n t) (near s (c r) (c t) n)))

private theorem tends (u : Nat → X) (x : X) :
    PointTends Q e f i u x ↔ PointTends R e f i u x :=
  forall_congr' fun c => imp_congr (positive s c) (exists_congr fun m =>
    forall_congr' fun n => imp_congr (nat_le s m n) (or_congr Iff.rfl (within s (u n) x c)))

private theorem rapid_to (u : Nat → X) (x : X) :
    PointRapidTo Q e f i u x ↔ PointRapidTo R e f i u x :=
  and_congr (rapid s u) (tends s u x)

private theorem reached (x : X) : PointReached Q e f i x ↔ PointReached R e f i x :=
  exists_congr fun u => rapid_to s u x

private theorem graph {T U : X → X → X → Prop} (t : PointGraph Q e f i T)
    (op : ∀ a b c, T a b c ↔ U a b c) : PointGraph R e f i U :=
  fun a b c k => (op _ _ _).mp (t ((rapid_to s _ _).mpr a) ((rapid_to s _ _).mpr b)
    ((rapid_to s _ _).mpr c) (fun n => (op _ _ _).mpr (k n)))

private theorem tests (t : PointTests Q e f i) : PointTests R e f i := by
  let g := label s
  refine ⟨?_,graph s t.plus (g.plus e f),graph s t.times (g.times e f),?_,?_⟩
  · intro u hu
    obtain ⟨x,hx⟩ := t.finish ((rapid s u).mpr hu)
    exact ⟨x,(tends s u x).mp hx⟩
  · intro u v x y a b k
    exact (g.conjugate e f x y).mp (t.conjugate ((rapid_to s u x).mpr a)
      ((rapid_to s v y).mpr b) (fun n => (g.conjugate e f (u n) (v n)).mpr (k n)))
  · intro x y hx hy h
    exact (or_congr (reached s x) (reached s y)).mp
      (t.hit x y ((g.radial e x).mpr hx) ((g.radial e y).mpr hy) ((s x y).mpr h))

end Transfer

theorem transfer_three (h : Three Q e f i) (same : ∀ x y, Q x y ↔ R x y) : Three R e f i := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  have m := Transfer.moves same p
  exact pressure_iff.mp ⟨fun _ => m.grid,fun _ =>
    ⟨Transfer.no_box same h.no_box,Transfer.tests same h.point.limits⟩,
    fun _ => ⟨m,Transfer.reflection same r,Transfer.projection same t⟩⟩

#print axioms transfer_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile
