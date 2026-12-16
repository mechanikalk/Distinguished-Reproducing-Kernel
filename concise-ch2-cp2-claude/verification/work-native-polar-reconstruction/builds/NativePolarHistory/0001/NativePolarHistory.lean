import NativePolarRecognition

/-! A history is specified with points, the simultaneous report and
finite or sequential incidence tests. The relation and signs need not
be fixed in advance. The registers have arbitrary initial contents. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
open NativeIncidenceClaims (fullBits)
variable {X I : Type}

def Runs (k j : X → X → X) (cells : I → X → X) (Q : X → X → Prop)
    (b : Nat → Bool) (s t : Bool) (p : Nat → PointState X I) :=
  Report Q b ∧ (∃ i, Calibrates Q (p 0).e (p 0).f i) ∧ (∀ a x, (p 0).cell a x=cells a x) ∧
  Step Q s (p 0) k (p 1) ∧ Step Q t (p 1) j (p 2) ∧
  ∀ n, ∃ g w, Step Q g (p n) w (p (n+1))

variable {Q R : X → X → Prop} {b c : Nat → Bool} {s t s' t' : Bool}
  {p q : Nat → PointState X I} {k j : X → X → X} {cells : I → X → X}

theorem state_eq_of_same {u v : PointState X I} (h : SameState u v) : u=v := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨d,e,f⟩ := v
  have ha : a=d := h.1
  have hb : b=e := h.2.1
  have hc : c=f := funext fun i => funext (h.2.2 i)
  rw [ha,hb,hc]

theorem Runs.compatible (h : Runs k j cells Q b s t p) : Compatible Q :=
  ⟨⟨_,h.1.1,h.1.2.1⟩,_,_,h.2.1⟩

theorem Runs.fits (h : Runs k j cells Q b s t p) :
    Fits k j cells ⟨2,Q,b,(p 0).e,(p 0).f,s,t⟩ := by
  have he : (⟨(p 0).e,(p 0).f,cells⟩ : PointState X I)=p 0 :=
    (state_eq_of_same (u:=p 0) (v:=⟨(p 0).e,(p 0).f,cells⟩) ⟨rfl,rfl,h.2.2.1⟩).symm
  refine ⟨(compatible_iff _).mp h.compatible,h.1,p 1,p 2,?_,h.2.2.2.2.1⟩
  change Step Q s ⟨(p 0).e,(p 0).f,cells⟩ k (p 1)
  rw [he]
  exact h.2.2.2.1

theorem Runs.unique (h : Runs k j cells Q b s t p) (g : Runs k j cells R c s' t' q) :
    Q=R ∧ b=c ∧ s=s' ∧ t=t' ∧ p=q := by
  have he := h.fits.unique g.fits
  have hQ : Q=R := congrArg Description.relation he
  subst R
  obtain ⟨l⟩ := (compatible_iff _).mp h.compatible
  have hr : Ready Q (p 0) := h.2.2.2.1.1
  have start : SameState (q 0) (p 0) :=
    ⟨(congrArg Description.e he).symm,(congrArg Description.f he).symm,
      fun a x => (g.2.2.1 a x).trans (h.2.2.1 a x).symm⟩
  refine ⟨rfl,congrArg Description.report he,congrArg Description.firstSign he,
    congrArg Description.nextSign he,funext fun n => ?_⟩
  exact (state_eq_of_same (history_unique l _ hr p ⟨rfl,rfl,fun _ _ => rfl⟩ h.2.2.2.2.2 n)).trans
    (state_eq_of_same (history_unique l _ hr q start g.2.2.2.2.2 n)).symm

theorem run_of_fits {d : Description X} (hd : Fits k j cells d) :
    ∃ p, Runs k j cells d.relation d.report d.firstSign d.nextSign p := by
  have hm := hd.decoded.1
  obtain ⟨⟨r⟩,hb,u,v,hk,hj⟩ := hd
  have l : Relabel (@orthogonal 2) d.relation := hm ▸ r
  let a : PointState X I := ⟨d.e,d.f,cells⟩
  have ha : Ready d.relation a := hk.1
  have hs := (step_at_orbit l a ha 0 a ⟨rfl,rfl,fun _ _ => rfl⟩ _ _ _).mp hk
  have ht := (step_at_orbit l a ha 1 u hs.2 _ _ _).mp hj
  refine ⟨orbit l a ha,hb,(calibrates_iff l).mpr ha,fun _ _ => rfl,
    generated (orbit_rotation l a ha 0) hs.1,generated (orbit_rotation l a ha 1) ht.1,?_⟩
  intro n
  obtain ⟨w,hw,_⟩ := orbit_step l a ha n true
  exact ⟨true,w,hw⟩

theorem recognition_solution (k j : X → X → X) (cells : I → X → X) :
    Recognizes k j ↔
    ∃ s t p, Runs k j cells (Incidence k) fullBits s t p ∧
      ∀ Q b a g q, Runs k j cells Q b a g q →
        Q=Incidence k ∧ b=fullBits ∧ a=s ∧ g=t ∧ q=p := by
  constructor
  · intro h
    obtain ⟨d,hd,_⟩ := (joint_recovery k j cells).mp ((recognizes_iff _ _).mp h)
    obtain ⟨p,hp⟩ := run_of_fits hd
    rw [hd.decoded.2.1,hd.decoded.2.2.1] at hp
    exact ⟨_,_,p,hp,fun _ _ _ _ _ hq => hq.unique hp⟩
  · rintro ⟨_,_,_,h,_⟩
    exact (recognizes_iff _ _).mpr h.fits.checks

#print axioms Runs
#print axioms Runs.unique
#print axioms recognition_solution
end Concise.NativeIncidenceDiagram
