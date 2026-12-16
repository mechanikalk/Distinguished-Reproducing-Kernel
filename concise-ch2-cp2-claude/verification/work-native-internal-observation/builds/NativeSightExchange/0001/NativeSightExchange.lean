import NativePencilBook

/-! A probe swap of the two marks fixes the corner rays up to equality of rows.
Saturation of the relation then supplies the full axis exchange. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial Same Corner)
variable {X : Type} {Q T : X → X → Prop} {e f o k j x u : X}

def SwapAccess (Q : X → X → Prop) (e f : X) :=
  (∃ D, ProbeSymmetry Q D ∧ D e f ∧ D f e) ∧
    ∀ k x, Corner Q e f k → Radial Q k x → ∃ T, Dilation Q T ∧ T k x

theorem dilation_reach (d : Dilation Q T) (h : T k j) (row : SameRow Q j x)
    (r : Radial Q k x) : ∃ M, Dilation Q M ∧ M k x := by
  let M := fun a b => Radial Q a b ∧ SaturateRows Q T a b
  refine ⟨M,⟨?_,fun w => w.1,?_⟩,r,j,h,row⟩
  · intro a
    obtain ⟨b,g⟩ := d.total a
    exact ⟨b,d.ray g,b,g,fun _ => Iff.rfl⟩
  rintro a _ _ _ _ n s ⟨_,_,g,l⟩ ⟨_,_,b,v⟩ t rt
  exact (l t).symm.trans (((d.compatible n s g b) t rt).trans (v t))

theorem swap_access (p : Spine Q e f o) : SwapAccess Q e f := by
  refine ⟨probe_exchange p,?_⟩
  intro k x ck r
  obtain ⟨_,_,_,_,d,_,t,row⟩ := radial_scale p (p.incidence.nonzero ck) r
  exact dilation_reach d t row r

theorem probe_hit_row (sy : ∀ {x y}, Q x y → Q y x) (d : Dilation Q T) (t : T k x)
    (row : SameRow Q k j) : ProbeHit Q T u j ↔ Q x u := by
  have read {v} (g : T j v) (n : ¬ Origin Q u) : Q x u ↔ Q v u :=
    d.compatible n (fun w _ => row w) t g u (.inl rfl)
  constructor
  · rintro ⟨_,g,h⟩
    exact (read g (fun z => z _ h)).mpr (sy h)
  intro h
  obtain ⟨v,g⟩ := d.total j
  exact ⟨v,g,sy ((read g (fun z => z _ (sy h))).mp h)⟩

theorem access_exchange (sy : ∀ {x y}, Q x y → Q y x)
    (joint : ∀ x y, Same Q e x y → Same Q f x y → SameRow Q x y)
    (a : SwapAccess Q e f) : ExchangeAxes Q e f := by
  obtain ⟨⟨D,d,ef,fe⟩,reach⟩ := a
  have b := probe_bridge d
  refine ⟨SaturateRows Q D,saturate_bridge sy b,⟨_,ef,fun _ => Iff.rfl⟩,
    ⟨_,fe,fun _ => Iff.rfl⟩,?_⟩
  intro k x ck rx
  obtain ⟨j,kj⟩ := b.left k
  have cj := b.corner ef fe kj ck
  have row := joint k j (link (flip ck.1) cj.2) (link (flip ck.2) cj.1)
  obtain ⟨T,m,t⟩ := reach k x ck rx
  obtain ⟨y,xy⟩ := b.left x
  refine ⟨y,xy,fun u => ?_⟩
  obtain ⟨v,vu⟩ := b.right u
  exact (b.edge xy vu).symm.trans
    ((probe_hit_row sy m t (j:=k) (fun _ => Iff.rfl)).symm.trans
      ((d.2.2 vu kj T m).trans (probe_hit_row sy m t row)))

#print axioms SwapAccess
#print axioms dilation_reach
#print axioms swap_access
#print axioms probe_hit_row
#print axioms access_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
