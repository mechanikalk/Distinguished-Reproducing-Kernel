import NativeIncidenceHeightRows
import NativeIncidenceHeightThin

/-! Two strict row cuts leave at most one distinguishable point. The anchor and its transverse image exhibit a chain of maximum length. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

open NativeIncidenceDiagram (Box)

theorem no_four_rows (n : ¬ Box Q) :
    ¬ ∃ V, Narrow Q (Narrow Q (Narrow Q (Narrow Q (fun U => ∀ x, U x)))) V := by
  rintro ⟨_,U,⟨V,⟨W,⟨_,_,a,_,_,_,i⟩,b,u,wu,bu,j⟩,c,v,vv,cv,k⟩,_,w,uw,_⟩
  obtain ⟨wv,bv⟩ := (j v).mp vv
  obtain ⟨vw,cw⟩ := (k w).mp uw
  obtain ⟨ww,bw⟩ := (j w).mp vw
  have au := ((i u).mp wu).2
  exact n ⟨a,b,v,w,fun eq => bu (eq ▸ au),fun eq => cv (eq.symm ▸ cw),
    ((i v).mp wv).2,bv,((i w).mp ww).2,bw⟩

theorem incidence_rectangle (p : Spine Q e f o) : ¬ Box Q := by
  rintro ⟨x,y,z,w,ne,nw,xz,yz,xw,yw⟩
  obtain ⟨_,m,mo⟩ := p.move x
  obtain ⟨t,mt⟩ := m.total y
  have nz : ¬ Origin Q z := fun h => h _ (p.symmetric xz)
  have nw' : ¬ Origin Q w := fun h => h _ (p.symmetric xw)
  have nt : ¬ Origin Q t := by
    intro ht
    obtain rfl := p.pin ht
    apply p.thin _ ne
    exact p.separate ((m.compare p.unit mo mt).mpr ident) ((m.compare p.upright mo mt).mpr ident)
  have hz := p.reciprocal_probe nz nt ((m.compare nz mo mt).mp (p.incidence.chord xz yz))
  have hw := p.reciprocal_probe nw' nt ((m.compare nw' mo mt).mp (p.incidence.chord xw yw))
  obtain ⟨a,r,s⟩ := p.common_silent nt nz hz hw
  obtain rfl := r.resolve_right (fun no => no ⟨x,p.symmetric xz,(s x).mpr (p.symmetric xw)⟩)
  exact p.thin s nw

theorem height_from_corner (p : Spine Q e f o) (anc : Anchor Q e) :
    let F := fun U : X → Prop => ∀ x, U x
    let G := Narrow Q F
    let H := Narrow Q G
    let J := Narrow Q H
    (∃ V, G V) ∧ (∃ V, H V) ∧ (∃ V, J V) ∧ ¬ ∃ V, Narrow Q J V := by
  obtain ⟨_,a,_,ra,_,ae⟩ := anc
  obtain ⟨_,d,ef,_⟩ := p.exchange
  obtain ⟨k,ek,fk⟩ := p.corner
  obtain ⟨c,ac,_,rc⟩ := d.ray ef ra
  have rb : Radial Q f c := rc
  have no : ¬ Q c e := fun h => p.origin c (((p.low e).mp (.inl rfl) c rb).mpr (p.symmetric h))
  have ak := p.symmetric ((ek _ ra).mp (p.symmetric ae))
  have bk := p.symmetric ((fk _ rb).mp (p.symmetric ((d.edge ac ef).mp ae)))
  let A := fun x => True ∧ Q a x
  let B := fun x => A x ∧ Q c x
  have one : Narrow Q (fun U => ∀ x, U x) A :=
    narrow_cut (U:=fun _ => True) (fun _ => True.intro) (b:=o) True.intro (fun h => p.origin a (p.symmetric h))
  have two : Narrow Q (Narrow Q (fun U => ∀ x, U x)) B := narrow_cut one ⟨True.intro,ae⟩ no
  exact ⟨⟨A,one⟩,⟨B,two⟩,⟨_,narrow_cut two ⟨⟨True.intro,ak⟩,bk⟩ (p.origin k)⟩,
    no_four_rows (incidence_rectangle p)⟩

theorem at_height_iff (p : Spine Q e f o) (anc : Anchor Q e) (M : X → X → Prop) (z : X) :
    (∃ F, RowStages Q M e F z ∧ ¬ ∃ V, Narrow Q F V) ↔ ∃ x y, M e x ∧ M x y ∧ M y z := by
  obtain ⟨l,r,s,done⟩ := height_from_corner p anc
  constructor
  · rintro ⟨F,h,stop⟩
    let initial := fun U : X → Prop => ∀ x, U x
    let levels (G : (X → Prop) → Prop) (u : X) :=
      (G=initial ∧ u=e) ∨ (G=Narrow Q initial ∧ M e u) ∨
      (G=Narrow Q (Narrow Q initial) ∧ ∃ a, M e a ∧ M a u) ∨
      (G=Narrow Q (Narrow Q (Narrow Q initial)) ∧ ∃ a b, M e a ∧ M a b ∧ M b u)
    have seen : levels F z := by
      apply h levels (.inl ⟨rfl,rfl⟩)
      rintro G a b (⟨rfl,rfl⟩|⟨rfl,i⟩|⟨rfl,_,i,j⟩|⟨rfl,_⟩) n k
      · exact .inr (.inl ⟨rfl,k⟩)
      · exact .inr (.inr (.inl ⟨rfl,_,i,k⟩))
      · exact .inr (.inr (.inr ⟨rfl,_,_,i,j,k⟩))
      · exact (done n).elim
    rcases seen with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨_,p⟩
    · exact (stop l).elim
    · exact (stop r).elim
    · exact (stop s).elim
    · exact p
  rintro ⟨x,y,i,j,k⟩
  exact ⟨_,(((RowStages.seed Q M e).more l i).more r j).more s k,done⟩

#print axioms no_four_rows
#print axioms incidence_rectangle
#print axioms height_from_corner
#print axioms at_height_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
