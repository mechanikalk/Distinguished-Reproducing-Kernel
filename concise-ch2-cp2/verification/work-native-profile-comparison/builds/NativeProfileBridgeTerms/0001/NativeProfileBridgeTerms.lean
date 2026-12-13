import NativeProfileGrid

/-! An incidence correspondence carries a finite drawing by matching
its intermediate radial witnesses one at a time. The same construction
carries a window, including the two witnesses of its norm equation. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open PencilMoves (product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}
  {e f i x y : X} {a b c p : Y}

theorem Bridge.term (d : Bridge Q R G) (h : Three Q e f i) (k : Three R a b c)
    (ge : G e a) (gf : G f b) (gi : G i c) (gx : Axial Q e R a G x p)
    (t : GaussianTerm) (draw : t.Draw Q e f i x) : t.Draw R a b c p := by
  have unit : Axial Q e R a G e a := ⟨ge,.inl rfl,.inl rfl⟩
  induction t generalizing x p with
  | zero => exact (d.origin gx.1).mp draw
  | one =>
    change x=e at draw
    subst x
    exact d.single k gx unit
  | imag =>
    change x=i at draw
    subst x
    exact d.single k gx ⟨gi,gx.2.1,term_axis k (t:=.imag) rfl⟩
  | neg _ ih =>
    obtain ⟨_,u,op⟩ := draw
    obtain ⟨_,gu⟩ := d.ray ge (term_axis h u)
    exact ⟨_,ih gu u,d.opposite ge gf gu gx op⟩
  | inv _ ih =>
    obtain ⟨_,u,inv⟩ := draw
    obtain ⟨_,gu⟩ := d.ray ge (term_axis h u)
    exact ⟨_,ih gu u,d.times ge gf gu gx unit inv⟩
  | add _ _ ih jh =>
    obtain ⟨_,u,_,v,add⟩ := draw
    obtain ⟨_,gu⟩ := d.ray ge (term_axis h u)
    obtain ⟨_,gv⟩ := d.ray ge (term_axis h v)
    exact ⟨_,ih gu u,_,jh gv v,d.plus ge gf gu gv gx add⟩
  | mul _ _ ih jh =>
    obtain ⟨_,u,_,v,mul⟩ := draw
    obtain ⟨_,gu⟩ := d.ray ge (term_axis h u)
    obtain ⟨_,gv⟩ := d.ray ge (term_axis h v)
    exact ⟨_,ih gu u,_,jh gv v,d.times ge gf gu gv gx mul⟩

private theorem Bridge.lift_norm (d : Bridge Q R G) (ge : G e a) (gf : G f b)
    (n : NormGraph Q e f x y) :
    ∃ p q, Axial Q e R a G x p ∧ Axial Q e R a G y q ∧ NormGraph R a b p q := by
  obtain ⟨_,star,mul⟩ := n
  obtain ⟨_,gx⟩ := d.ray ge star.1
  obtain ⟨_,gt⟩ := d.ray ge star.2.1
  obtain ⟨_,gy⟩ := d.ray ge (product_axis mul)
  exact ⟨_,_,gx,gy,_,d.conjugate ge gf gx gt star,d.times ge gf gt gx gy mul⟩

theorem Bridge.window (d : Bridge Q R G) (h : Three Q e f i) (k : Three R a b c)
    (ge : G e a) (gf : G f b) (gi : G i c) (gx : Axial Q e R a G x p)
    (t s : GaussianTerm) (test : Window Q e f i x t s) : Window R a b c p t s := by
  obtain ⟨u,draw,eq|⟨_,_,_,_,_,sub,n,m,add,v⟩⟩ := test
  · subst u
    exact ⟨p,d.term h k ge gf gi gx t draw,.inl rfl⟩
  obtain ⟨_,gu⟩ := d.ray ge (term_axis h draw)
  obtain ⟨_,_,gd,ga,n'⟩ := d.lift_norm ge gf n
  obtain ⟨_,_,_,gb,m'⟩ := d.lift_norm ge gf m
  obtain ⟨_,gr⟩ := d.ray ge add.1
  exact ⟨_,d.term h k ge gf gi gu t draw,.inr ⟨_,_,_,_,_,d.plus ge gf gx gd gu sub,
    n',m',d.plus ge gf ga gb gr add,d.term h k ge gf gi gr s v⟩⟩

#print axioms Bridge.term
#print axioms Bridge.window
end Concise.NativeIncidenceDiagram.LocalBook.Profile
