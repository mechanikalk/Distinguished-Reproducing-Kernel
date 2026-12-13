import NativeAxisEquations
import NativeAxisTests

/-! A return of the successor drawing creates a two-cell loop between
the origin and the unit. On tables that can continue indefinitely,
the lookup equation then supports an extra row outside the radial.
Execution ignores this row because an instruction cell is radial. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis.Machine
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y t k a w : X}

/-- A tail can always be followed inside the witnessing collection. -/
def Endless (Q : X → X → Prop) (e f t : X) :=
  ∃ P : X → Prop, P t ∧ ∀ u, P u → ∃ b c, Cell Q e f b c u ∧ P c

theorem endless_iff :
    Endless Q e f t ↔ ∃ b c, Cell Q e f b c t ∧ Endless Q e f c := by
  constructor
  · rintro ⟨P,pt,step⟩
    obtain ⟨_,_,cell,pc⟩ := step t pt
    exact ⟨_,_,cell,P,pc,step⟩
  · rintro ⟨b,c,cell,P,pc,step⟩
    refine ⟨fun u => u=t ∨ P u,.inl rfl,?_⟩
    rintro u (rfl|pu)
    · exact ⟨_,_,cell,.inr pc⟩
    · obtain ⟨_,_,d,pv⟩ := step u pu
      exact ⟨_,_,d,.inr pv⟩

theorem no_endless (h : Frame Q e f i) (t : X) : ¬ Endless Q e f t := by
  intro et
  obtain ⟨_,_,c,_⟩ := endless_iff.mp et
  refine (c.mark h).strong h (fun u => ¬ Endless Q e f u) ?_ et
  intro u _ ih eu
  obtain ⟨_,_,d,ev⟩ := endless_iff.mp eu
  exact ih _ d.2.1 (d.increases h).2 ev

theorem return_cycle (p : PencilMoves Q e f) (mx : Mark Q e f x)
    (inc : Plus Q e f x e o) (ho : Origin Q o) : Cell Q e f x e o ∧ Cell Q e f o o e := by
  have mo : Mark Q e f o := Mark.zero ho
  have oe := p.commute ho (p.plus_zero (.inl rfl) ho)
  have oo := p.plus_zero mo.radial ho
  have square : Times Q e f o o o :=
    ⟨_,_,p.on_axis mo.radial ho,p.on_axis (.inl rfl) ho,mo.radial⟩
  exact ⟨⟨mx,mo.step oe,o,o,x,inc,square,p.commute ho (p.plus_zero mx.radial ho),inc⟩,
    ⟨mo,mo,o,o,o,oo,square,oo,oe⟩⟩

theorem return_endless (p : PencilMoves Q e f) (mx : Mark Q e f x)
    (inc : Plus Q e f x e o) (ho : Origin Q o) : Endless Q e f o := by
  obtain ⟨a,b⟩ := return_cycle p mx inc ho
  refine ⟨fun u => u=o ∨ u=e,.inl rfl,?_⟩
  rintro u (rfl|rfl)
  · exact ⟨_,_,a,.inr rfl⟩
  · exact ⟨_,_,b,.inl rfl⟩

theorem return_predecessor (p : PencilMoves Q e f) (mx : Mark Q e f x)
    (inc : Plus Q e f x e o) (ho : Origin Q o) (mk : Mark Q e f k) :
    ∃ j, Mark Q e f j ∧ Plus Q e f j e k := by
  rcases mk.cases with hz|prev
  · exact ⟨_,mx,p.zero_unique ho hz ▸ inc⟩
  · exact prev

theorem outside_axis (p : PencilMoves Q e f) (r : Reflection Q e f i) : ∃ w, ¬ Radial Q e w := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨w,g⟩ := p.make e e (.inl rfl) (.inl rfl)
  refine ⟨w,fun rw => ?_⟩
  have eq := (p.point_labels r g (p.on_axis rw ho)).2
  exact p.unit_from_reflection r (eq.symm ▸ ho)

theorem located_radial (g : Locate Q e f t k a) : Radial Q e a :=
  g (fun _ _ => Radial Q e a) (fun _ _ _ c _ => c.1.radial)
    (fun _ _ _ _ _ _ _ prev => prev)

private theorem cell_radial (c : Cell Q e f x y t) : Radial Q e t := by
  obtain ⟨_,_,_,_,_,_,_,_,step⟩ := c
  exact step.1

def rival (Q : X → X → Prop) (e f w : X) : Machine X :=
  { canonical Q e f with
    locate := fun t k a => Locate Q e f t k a ∨ (Endless Q e f t ∧ Mark Q e f k ∧ a=w) }

theorem rival_system (p : PencilMoves Q e f) (mx : Mark Q e f x)
    (inc : Plus Q e f x e o) (ho : Origin Q o) (nw : ¬ Radial Q e w) :
    System Q e f (rival Q e f w) := by
  have old := canonical_system Q e f
  refine ⟨old.hit,old.ready,?_,?_,old.accept⟩
  · intro t k a
    constructor
    · rintro (g|⟨endless,mk,eq⟩)
      · rcases (old.locate t k a).mp g with base|⟨_,_,_,c,s,prev⟩
        · exact .inl base
        · exact .inr ⟨_,_,_,c,s,.inl prev⟩
      · obtain ⟨_,_,c,tail⟩ := endless_iff.mp endless
        obtain ⟨_,mj,s⟩ := return_predecessor p mx inc ho mk
        exact .inr ⟨_,_,_,c,s,.inr ⟨tail,mj,eq⟩⟩
    · rintro (base|⟨_,_,_,c,s,prev|⟨tail,mj,eq⟩⟩)
      · exact .inl ((old.locate t k a).mpr (.inl base))
      · exact .inl ((old.locate t k a).mpr (.inr ⟨_,_,_,c,s,prev⟩))
      · exact .inr ⟨endless_iff.mpr ⟨_,_,c,tail⟩,mj.step s,eq⟩
  · intro t a s b
    apply (old.run t a s b).trans
    constructor
    · rintro (base|⟨_,_,_,_,_,_,c,loc,row,ready,out,rest⟩)
      · exact .inl base
      · exact .inr ⟨_,_,_,_,_,_,c,.inl loc,row,ready,out,rest⟩
    · rintro (base|⟨_,_,_,_,_,_,c,loc,row,ready,out,rest⟩)
      · exact .inl base
      · rcases loc with ordinary | ⟨_,_,eq⟩
        · exact .inr ⟨_,_,_,_,_,_,c,ordinary,row,ready,out,rest⟩
        · exact False.elim (nw (eq ▸ cell_radial row))

theorem rival_disagrees (p : PencilMoves Q e f) (mx : Mark Q e f x)
    (inc : Plus Q e f x e o) (ho : Origin Q o) (nw : ¬ Radial Q e w) :
    ¬ Agrees (rival Q e f w) (canonical Q e f) := by
  intro agree
  have extra : (rival Q e f w).locate o o w :=
    .inr ⟨return_endless p mx inc ho,Mark.zero ho,rfl⟩
  exact nw (located_radial ((agree.locate o o w).mp extra))

theorem uniqueness_iff (p : PencilMoves Q e f) (r : Reflection Q e f i)
    (pr : Projection Q e f) (hb : ¬ Box Q) :
    (∀ M N, System Q e f M → System Q e f N → Agrees M N) ↔ NoReturn Q e f := by
  constructor
  · intro agree x o mx inc ho
    obtain ⟨_,nw⟩ := outside_axis p r
    exact rival_disagrees p mx inc ho nw
      (agree _ _ (rival_system p mx inc ho nw) (canonical_system Q e f))
  · intro nr _ _ u v
    exact unique (i:=i) ⟨hb,p,r,pr,nr⟩ u v

theorem termination_iff (p : PencilMoves Q e f) (r : Reflection Q e f i)
    (pr : Projection Q e f) (hb : ¬ Box Q) :
    (∀ t, ¬ Endless Q e f t) ↔ NoReturn Q e f :=
  ⟨fun no _ _ mx inc ho => no _ (return_endless p mx inc ho),
    fun nr => no_endless (i:=i) ⟨hb,p,r,pr,nr⟩⟩

#print axioms Endless
#print axioms endless_iff
#print axioms no_endless
#print axioms return_cycle
#print axioms return_endless
#print axioms return_predecessor
#print axioms outside_axis
#print axioms located_radial
#print axioms cell_radial
#print axioms rival
#print axioms rival_system
#print axioms rival_disagrees
#print axioms uniqueness_iff
#print axioms termination_iff
end Concise.NativeIncidenceDiagram.LocalBook.Axis.Machine
