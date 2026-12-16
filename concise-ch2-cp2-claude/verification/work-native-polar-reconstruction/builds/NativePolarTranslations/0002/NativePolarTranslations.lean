import NativePolarAddition

/-! The incidence relation fixes the point group independently of a frame.
Its regular action has genuine two-sided inverses. Incidence relabelings
carry the action to the corresponding action on the target. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeSelection (Vec vec vec_ext zeroVec)
open NativeIncidencePlane (ChartMap AddPoint Origin origin_iff)
open NativeRelationSelection (orthogonal)
open NativeJointOperatorScalarsCore (PointGroup)
open NativeShear (add)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}

def PolarGroup (Q : X → X → Prop) (G : PointGroup X) :=
  (∀ x, Origin Q x ↔ x=G.zero) ∧ ∀ x y z, Translate Q x y z ↔ z=G.add x y

theorem Relabel.group_transport (r : Relabel Q R) {G : PointGroup X} {H : PointGroup Y}
    (g : PolarGroup Q G) (h : PolarGroup R H) :
    r.send G.zero=H.zero ∧
    (∀ x y, r.send (G.add x y)=H.add (r.send x) (r.send y)) ∧
    ∀ x, r.send (G.neg x)=H.neg (r.send x) := by
  have hz := (h.1 _).mp ((r.origin _).mp ((g.1 _).mpr rfl))
  have ha (x y : X) :=
    (h.2 _ _ _).mp ((r.translate _ _ _).mp ((g.2 x y _).mpr rfl))
  refine ⟨hz,ha,fun x => ?_⟩
  apply H.add_right_cancel (a:=r.send x)
  rw [← ha,G.neg_add,hz,H.neg_add]

theorem PolarGroup.unique {G H : PointGroup X} (g : PolarGroup Q G) (h : PolarGroup Q H) :
    G=H := by
  obtain ⟨hz,ha,hn⟩ := (identityRelabel Q).group_transport g h
  have a : G.add=H.add := funext fun x => funext (ha x)
  have n : G.neg=H.neg := funext hn
  change G.zero=H.zero at hz
  cases G
  cases H
  dsimp only at hz a n
  cases hz
  cases a
  cases n
  rfl

theorem polar_group (l : Relabel (@orthogonal 2) Q) :
    ∃ G, PolarGroup Q G ∧ ∀ H, PolarGroup Q H → H=G := by
  let p := fun x => Classical.choose (l.onto x)
  have back (x : X) : l.send (p x)=x := Classical.choose_spec (l.onto x)
  have get (x : Vec 2) : p (l.send x)=x := l.inj (back _)
  let a := fun x y => l.send (add (p x) (p y))
  let n := fun x => l.send (fun i => -(p x i))
  let G : PointGroup X := {
    zero := l.send (zeroVec 2)
    add := a
    neg := n
    add_assoc := by
      intro x y z
      unfold a
      rw [get,get]
      apply congrArg l.send
      funext i
      unfold add
      grind only
    add_comm := by
      intro x y
      apply congrArg l.send
      funext i
      unfold add
      grind only
    zero_add := by
      intro x
      unfold a
      rw [get]
      refine Eq.trans (congrArg l.send ?_) (back x)
      funext i
      unfold add zeroVec
      grind only
    neg_add := by
      intro x
      unfold a n
      rw [get]
      apply congrArg l.send
      funext i
      unfold add zeroVec
      grind only }
  have g : PolarGroup Q G := by
    constructor
    · intro x
      obtain ⟨u,rfl⟩ := l.onto x
      rw [← l.origin,origin_iff,show vec 0 0=zeroVec 2 from vec_ext _ _ rfl rfl]
      exact ⟨congrArg l.send,l.inj⟩
    · intro x y z
      obtain ⟨u,rfl⟩ := l.onto x
      obtain ⟨v,rfl⟩ := l.onto y
      obtain ⟨w,rfl⟩ := l.onto z
      rw [← l.translate,translate_iff]
      change _ ↔ l.send w=l.send (add (p (l.send u)) (p (l.send v)))
      rw [get,get]
      exact ⟨congrArg l.send,l.inj⟩
  exact ⟨G,g,fun _ h => h.unique g⟩

namespace PolarGroup
variable {G : PointGroup X} (g : PolarGroup Q G)
include g

theorem grid (C : ChartMap Q) (x y z : X) : AddPoint Q C.E C.F x y z ↔ z=G.add x y :=
  (chart_translate C x y z).symm.trans (g.2 x y z)

theorem regular (x y : X) :
    ∃ t, Translate Q t x y ∧ ∀ u, Translate Q u x y → u=t := by
  have he : y=G.add (G.add y (G.neg x)) x := by rw [G.add_assoc,G.neg_add,G.add_zero]
  exact ⟨_,(g.2 _ _ _).mpr he,fun u hu => G.add_right_cancel (((g.2 _ _ _).mp hu).symm.trans he)⟩

theorem compose (s t x z : X) :
    (∃ y, Translate Q t x y ∧ Translate Q s y z) ↔ Translate Q (G.add s t) x z := by
  constructor
  · rintro ⟨y,hy,hz⟩
    have ey := (g.2 _ _ _).mp hy
    have ez := (g.2 _ _ _).mp hz
    exact (g.2 _ _ _).mpr (ez.trans ((congrArg (G.add s) ey).trans (G.add_assoc s t x).symm))
  · intro hz
    exact ⟨_,(g.2 t x _).mpr rfl,(g.2 s _ _).mpr (((g.2 _ _ _).mp hz).trans (G.add_assoc _ _ _))⟩

theorem inverse (t x y : X) :
    Translate Q t x y ↔ Translate Q (G.neg t) y x := by
  constructor
  · intro h
    apply (g.2 _ _ _).mpr
    rw [(g.2 _ _ _).mp h,← G.add_assoc,G.neg_add,G.zero_add]
  · intro h
    apply (g.2 _ _ _).mpr
    rw [(g.2 _ _ _).mp h,← G.add_assoc,G.add_neg,G.zero_add]

theorem two_sided (t x : X) :
    (∃ y, Translate Q t x y ∧ Translate Q (G.neg t) y x) ∧
    (∃ y, Translate Q (G.neg t) x y ∧ Translate Q t y x) := by
  exact ⟨(g.compose _ _ _ _).mpr ((g.2 _ _ _).mpr (by rw [G.neg_add,G.zero_add])),
    (g.compose _ _ _ _).mpr ((g.2 _ _ _).mpr (by rw [G.add_neg,G.zero_add]))⟩

end PolarGroup

theorem framed_regular (l : Relabel (@orthogonal 2) Q) {e f : X} (h : Frame Q e f)
    (x y : X) : ∃ t, AddPoint Q e f t x y ∧ ∀ u, AddPoint Q e f u x y → u=t := by
  obtain ⟨_,g,_⟩ := polar_group l
  obtain ⟨t,ht,hu⟩ := g.regular x y
  exact ⟨t,(framed_translate l h _ _ _).mp ht,
    fun u he => hu u ((framed_translate l h _ _ _).mpr he)⟩

#print axioms PolarGroup
#print axioms Relabel.group_transport
#print axioms polar_group
#print axioms PolarGroup.regular
#print axioms PolarGroup.compose
#print axioms PolarGroup.inverse
#print axioms PolarGroup.two_sided
#print axioms framed_regular
end Concise.NativeIncidenceDiagram
