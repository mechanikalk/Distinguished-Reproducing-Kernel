import NativePointState

/-! Determinacy and exact period of point dynamics. Equality of functions
is tested at each argument. All reasoning in this file is independent of
the chart used to establish existence of the rotation and readout. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
variable {X I : Type} {Q : X → X → Prop} {sign : Bool}
  {s t : PointState X I} {r : Relabel Q Q} {k : X → X → X}

def SameState (s t : PointState X I) :=
  s.e=t.e ∧ s.f=t.f ∧ ∀ i x, s.cell i x=t.cell i x

def advance (r : Relabel Q Q) (s : PointState X I) : PointState X I :=
  ⟨r.send s.e,r.send s.f,fun i x => r.send (s.cell i (r.send (r.send (r.send x))))⟩

theorem advance_rotation (h : Rotation Q s.e s.f r) :
    Rotation Q (advance r s).e (advance r s).f r := by
  refine ⟨(r.presents (g:=r.send) (k:=r.send) (fun _ => rfl) _ _).mp h.1,h.2.1,?_⟩
  exact fun he => h.2.2 (r.inj he)

theorem determine (h : Rotation Q s.e s.f r) (hk : Readout Q s.e s.f sign k)
    (j : X → X → X) (u : PointState X I) :
    Step Q sign s j u ↔ (∀ x y, j x y=k x y) ∧ SameState u (advance r s) := by
  constructor
  · rintro ⟨_,hv,he,hf,hc⟩
    refine ⟨fun x y => (hk.1 _ _ _).mp (hv x y),
      (h.1.2 _ _).mp he,(h.1.2 _ _).mp hf,?_⟩
    intro i y
    exact (h.1.2 _ _).mp (hc i _ y ((h.1.2 _ _).mpr (h.2.1 y).symm))
  · rintro ⟨hj,he,hf,hc⟩
    refine ⟨h.1.1,fun x y => (hk.1 _ _ _).mpr (hj x y),
      (h.1.2 _ _).mpr he,(h.1.2 _ _).mpr hf,?_⟩
    intro i x y hxy
    obtain rfl := (h.1.2 _ _).mp hxy
    apply (h.1.2 _ _).mpr
    exact (hc i _).trans (congrArg (fun z => r.send (s.cell i z)) (h.2.1 x))

theorem generated (h : Rotation Q s.e s.f r) (hk : Readout Q s.e s.f sign k) :
    Step Q sign s k (advance r s) :=
  (determine h hk _ _).mpr ⟨fun _ _ => rfl,rfl,rfl,fun _ _ => rfl⟩

theorem carries_rotation (h : Rotation Q s.e s.f r) (hs : Step Q sign s k t) :
    Rotation Q t.e t.f r := by
  have ha := advance_rotation h
  have he := (h.1.2 _ _).mp hs.2.2.1
  have hf := (h.1.2 _ _).mp hs.2.2.2.1
  rw [he,hf]
  exact ha

theorem fourth (h : Rotation Q s.e s.f r) :
    SameState (advance r (advance r (advance r (advance r s)))) s := by
  refine ⟨h.2.1 _,h.2.1 _,?_⟩
  intro i x
  unfold advance
  dsimp only
  rw [h.2.1,h.2.1,h.2.1,h.2.1]

theorem nontrivial (h : Rotation Q s.e s.f r) :
    ¬ SameState (advance r s) s ∧ ¬ SameState (advance r (advance r s)) s ∧
      ¬ SameState (advance r (advance r (advance r s))) s := by
  have hn : r.send s.e≠s.e := fun he => h.2.2 ((congrArg r.send he).trans he)
  exact ⟨fun he => hn he.1,fun he => h.2.2 he.1,fun he =>
    hn ((congrArg r.send he.1).symm.trans (h.2.1 s.e))⟩

theorem fourth_of_steps {a b c d : PointState X I} {ka kb kc kd : X → X → X}
    (h : Rotation Q s.e s.f r) (ha : Step Q sign s ka a) (hb : Step Q sign a kb b)
    (hc : Step Q sign b kc c) (hd : Step Q sign c kd d) : SameState d s := by
  have ra := carries_rotation h ha
  have rb := carries_rotation ra hb
  have rc := carries_rotation rb hc
  have he {p q : PointState X I} {j : X → X → X}
      (hp : Rotation Q p.e p.f r) (hs : Step Q sign p j q) :
      q.e=r.send p.e ∧ q.f=r.send p.f ∧ ∀ i x, q.cell i (r.send x)=r.send (p.cell i x) :=
    ⟨(hp.1.2 _ _).mp hs.2.2.1,(hp.1.2 _ _).mp hs.2.2.2.1,
      fun i x => (hp.1.2 _ _).mp (hs.2.2.2.2 i x _ ((hp.1.2 x _).mpr rfl))⟩
  obtain ⟨ae,af,ac⟩ := he h ha
  obtain ⟨be,bf,bc⟩ := he ra hb
  obtain ⟨ce,cf',cc⟩ := he rb hc
  obtain ⟨de,df,dc⟩ := he rc hd
  refine ⟨by rw [de,ce,be,ae,h.2.1],by rw [df,cf',bf,af,h.2.1],?_⟩
  intro i x
  have hh := dc i (r.send (r.send (r.send x)))
  rw [cc,bc,ac,h.2.1,h.2.1] at hh
  exact hh

#print axioms determine
#print axioms fourth
#print axioms fourth_of_steps
#print axioms nontrivial
end Concise.NativeIncidenceDiagram
