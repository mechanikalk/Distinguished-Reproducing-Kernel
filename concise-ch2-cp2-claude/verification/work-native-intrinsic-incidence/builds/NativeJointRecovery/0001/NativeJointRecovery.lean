import NativeBlindRecovery

/-! Vary the dimension, incidence, fixed report, frame and both signs
together. A single test on two outputs, without content registers or
a supplied frame, suffices inside the class of realizable charts. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
open NativeIncidenceClaims (fullBits)
open NativeDirectUpdate (Fixed)
variable {X I : Type} {k j : X → X → X} {Q : X → X → Prop}

/-- The test asks for simultaneous agreement with the two area graphs.
Its only parameters are the observed point operations. -/
def Consistent (k j : X → X → X) :=
  let P := Incidence k
  (∃ b, Fixed b ∧ ReadsShape P b) ∧
    ∃ e f a g sign face, Frame P e f ∧ Turn P e f e a ∧ Turn P e f f g ∧
      (∀ x y, SignedVolume P e f sign x y (k x y)) ∧
      (∀ x y, SignedVolume P a g face x y (j x y))

/-- Realizability in some finite complex chart remains a separate condition. -/
def Realizable (Q : X → X → Prop) := ∃ m, Nonempty (Relabel (@orthogonal m) Q)

structure Description (X : Type) where
  dimension : Nat
  relation : X → X → Prop
  report : Nat → Bool
  e : X
  f : X
  firstSign : Bool
  nextSign : Bool

def Fits (k j : X → X → X) (cells : I → X → X) (d : Description X) :=
  Nonempty (Relabel (@orthogonal d.dimension) d.relation) ∧
  Report d.relation d.report ∧
  ∃ t u, Step d.relation d.firstSign ⟨d.e,d.f,cells⟩ k t ∧
    Step d.relation d.nextSign t j u

variable {cells : I → X → X} {d : Description X}

theorem Fits.decoded (h : Fits k j cells d) :
    d.dimension=2 ∧ d.relation=Incidence k ∧ d.report=fullBits ∧
    (∀ a, Axis k a ↔ a=d.e) ∧ (∀ f, Partner k j f ↔ f=d.f) ∧
    (Negative k ↔ d.firstSign=false) ∧ (Negative j ↔ d.nextSign=false) := by
  obtain ⟨⟨r⟩,hr,t,u,hs,ht⟩ := h
  obtain ⟨hm,hb⟩ := (realization r).mp hr
  have l : Relabel (@orthogonal 2) d.relation := hm ▸ r
  obtain ⟨hn,hj,hQ,_,he,hf,_⟩ := blind_pair l hs ht
  exact ⟨hm,hQ.symm,funext hb,he,hf,hn,hj⟩

theorem Fits.checks (h : Fits k j cells d) : Realizable (Incidence k) ∧ Consistent k j := by
  have eq := h.decoded.2.1
  obtain ⟨r,hr,t,u,hs,ht⟩ := h
  unfold Consistent
  rw [← eq]
  exact ⟨⟨_,r⟩,⟨_,hr.1,hr.2.1⟩,d.e,d.f,t.e,t.f,d.firstSign,d.nextSign,
    hs.1,hs.2.2.1,hs.2.2.2.1,hs.2.1,ht.2.1⟩

private theorem same_sign {a b : Bool} (h : a=false ↔ b=false) : a=b := by
  cases a <;> cases b <;> simp_all

/-- Even the type and initial values of the register bank may differ. -/
theorem Fits.unique {J : Type} {other : J → X → X} {c : Description X}
    (h : Fits k j cells d) (g : Fits k j other c) : d=c := by
  obtain ⟨hm,hq,hb,he,hf,hn,ht⟩ := h.decoded
  obtain ⟨gm,gq,gb,ge,gf,gn,gt⟩ := g.decoded
  have em := hm.trans gm.symm
  have eq := hq.trans gq.symm
  have eb := hb.trans gb.symm
  have ee := (ge _).mp ((he _).mpr rfl)
  have ef := (gf _).mp ((hf _).mpr rfl)
  have en := same_sign (hn.symm.trans gn)
  have et := same_sign (ht.symm.trans gt)
  cases d
  cases c
  dsimp only at em eq eb ee ef en et
  cases em
  cases eq
  cases eb
  cases ee
  cases ef
  cases en
  cases et
  rfl

private theorem step_from_values {s : PointState X I} {r : Relabel Q Q} {sign : Bool}
    (l : Relabel (@orthogonal 2) Q) (hr : Rotation Q s.e s.f r)
    (hv : ∀ x y, SignedVolume Q s.e s.f sign x y (k x y)) :
    Step Q sign s k (advance r s) := by
  obtain ⟨p,hp⟩ := readout_of_frame l hr.1.1 sign
  exact (determine hr hp _ _).mpr
    ⟨fun x y => (hp.1 _ _ _).mp (hv x y),rfl,rfl,fun _ _ => rfl⟩

theorem joint_recovery (k j : X → X → X) (cells : I → X → X) :
    (Realizable (Incidence k) ∧ Consistent k j) ↔
    ∃ d, Fits k j cells d ∧ ∀ c, Fits k j cells c → c=d := by
  constructor
  · rintro ⟨⟨m,⟨l⟩⟩,hb,e,f,a,g,sign,face,h,ha,hg,hk,hj⟩
    have hm := (size_of_shape l).mp hb
    subst m
    let s : PointState X I := ⟨e,f,cells⟩
    obtain ⟨r,hr⟩ := rotation_of_frame l h
    have hs : Step (Incidence k) sign s k (advance r s) :=
      step_from_values l hr hk
    have he : a=(advance r s).e := (hr.1.2 _ _).mp ha
    have hf : g=(advance r s).f := (hr.1.2 _ _).mp hg
    rw [he,hf] at hj
    have ht : Step (Incidence k) face (advance r s) j (advance r (advance r s)) :=
      step_from_values l (advance_rotation hr) hj
    let d : Description X := ⟨2,Incidence k,fullBits,e,f,sign,face⟩
    have hd : Fits k j cells d :=
      ⟨⟨l⟩,(realization l).mpr ⟨rfl,fun _ => rfl⟩,_,_,hs,ht⟩
    exact ⟨d,hd,fun _ h' => h'.unique hd⟩
  · rintro ⟨_,h,_⟩
    exact h.checks

/-- Every adjacent pair along every signed history passes the test. -/
theorem observed_pair (l : Relabel (@orthogonal 2) Q)
    {s t u : PointState X I} {a b : Bool}
    (hs : Step Q a s k t) (ht : Step Q b t j u) :
    Realizable (Incidence k) ∧ Consistent k j := by
  have hd : Fits k j s.cell ⟨2,Q,fullBits,s.e,s.f,a,b⟩ :=
    ⟨⟨l⟩,(realization l).mpr ⟨rfl,fun _ => rfl⟩,_,_,hs,ht⟩
  exact hd.checks

#print axioms Consistent
#print axioms Fits.unique
#print axioms joint_recovery
#print axioms observed_pair
end Concise.NativeIncidenceDiagram
