import SignedExactGraph
import SignedExactRoots
import SignedExactMate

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

local notation "SmallPt" => Option (Bool × Bool)

/-- A finite consistency check. The second factor acts, and the
    actual table after its action differs at the old constant row.
    Every paired movement preserves the kernel and the recovered
    multiplication returns. The reconstructed opposite face has
    two distinct answers at the unit. The placements also fail. -/
theorem hs_exact_example :
    ∃ (F : SmallPt → SmallPt → SmallPt) (o e d : SmallPt),
      let K := fun x y z => F x y = z
      let Q := Links K
      o ≠ e ∧ d ≠ o ∧ d ≠ e ∧ (∀ y, F o y = e) ∧ (∀ x, F x o = e) ∧ F e e = o ∧
      (∀ c, (∀ x y z, hs_rescale Q e o c K x y z ↔ K x y z) ↔ c = e) ∧
      am_mul Q e o d e d ∧ (∀ y, hs_rescale Q e o d K o y d ∧ ¬ K o y d) ∧
      (¬ ∀ t, Aligned Q e t) ∧
      (∀ H, pmv_pair Q H Eq → ∀ x y, H x y → SameRow Q x y) ∧
      (∀ x y z, hs_scale_table Q e o e K x y z ↔ K x y z) ∧
      (∀ x y, SameRow Q x y → x = y) ∧
      (∀ H J, pmv_pair Q H J → ∀ x y a b, H x a → J y b → F a b = F x y) ∧
      (∀ i j k, hs_scale_table Q e o e (am_mul Q e o) i j k ↔ am_mul Q e o i j k) ∧
      (∀ R i j k, hs_scale_table Q e o e (hs_scale_table Q e o e R) i j k ↔
        hs_scale_table Q e o e R i j k) ∧
      (∀ x t, (∃ y, am_mul Q e o d x y ∧ am_mul Q e o d y t) ↔ x = t) ∧
      (∀ x, ¬ Origin Q x → hs_mate K x e o ∧ hs_mate K x e e) ∧
      hs_mate K e e o ∧ hs_mate K e e e ∧
      (¬ ∃ u, am_mul Q e o u u d) ∧ ¬ hs_rectangle Q e := by
  let o : SmallPt := none
  let e : SmallPt := some (false,false)
  let d : SmallPt := some (false,true)
  let f : SmallPt := some (true,false)
  let g : SmallPt := some (true,true)
  let F (x y : SmallPt) : SmallPt :=
    x.elim e (fun a => y.elim e (fun b =>
      bif Bool.xor (Bool.xor a.2 b.2) (a.1 && b.1) then e else o))
  let K := fun x y z => F x y = z
  let Q := Links K
  let flip (x : SmallPt) := x.map (fun a => (a.1,!a.2))
  have ne : o ≠ e := fun h =>
    Bool.noConfusion (show true = false from congrArg Option.isNone h)
  have live : d ≠ o := fun h =>
    Bool.noConfusion (show false = true from congrArg Option.isNone h)
  have diff : d ≠ e := fun h =>
    Bool.noConfusion (show true = false from congrArg (fun x => (x.getD (false,false)).2) h)
  have left : ∀ y, F o y = e := by intro y; cases y <;> rfl
  have right : ∀ x, F x o = e := by intro x; cases x <;> rfl
  have diag : F e e = o := rfl
  have sym : ∀ x y, F x y = F y x := by
    rintro (_|⟨i,p⟩) (_|⟨j,q⟩) <;> first | rfl | cases i <;> cases p <;> cases j <;> cases q <;> rfl
  have two : ∀ x y, F x y = o ∨ F x y = e := by
    rintro (_|⟨i,p⟩) (_|⟨j,q⟩) <;> first
      | exact .inr rfl
      | cases i <;> cases p <;> cases j <;> cases q <;> first | exact .inl rfl | exact .inr rfl
  have read : ∀ x y, Q x y ↔ F x y = o := hs_exact_binary F left right diag ne sym two
  have zero : Origin Q o := hs_exact_blank F left right (fun h => ne (diag.symm.trans h))
  have loop : Q e e := (read e e).mpr diag
  have twice : ∀ x, flip (flip x) = x := by
    rintro (_|⟨i,p⟩)
    · rfl
    cases p <;> rfl
  have row : ∀ i j, SameRow Q i j → i = j := by
    intro i j h
    have eq (t : SmallPt) : F i t = F j t := by
      have law := (read i t).symm.trans ((h t).trans (read j t))
      rcases two i t with r|r
      · exact r.trans (law.mp r).symm
      rcases two j t with s|s
      · exact (ne ((law.mpr s).symm.trans r)).elim
      exact r.trans s.symm
    let readBack (r s t : SmallPt) : SmallPt :=
      bif r.isNone then (bif s.isNone then e else f)
      else bif s.isNone then g else bif t.isNone then d else o
    have back : ∀ a, readBack (F a e) (F a f) (F a d) = a := by
      rintro (_|⟨r,s⟩)
      · rfl
      cases r <;> cases s <;> rfl
    exact (back i).symm.trans ((congrArg (fun r => readBack r (F i f) (F i d)) (eq e)).trans
      ((congrArg (fun s => readBack (F j e) s (F i d)) (eq f)).trans
        ((congrArg (readBack (F j e) (F j f)) (eq d)).trans (back j))))
  have common (x y t : SmallPt) (al : Aligned Q x y) (xt : Q x t) (yt : Q y t) : x = y := by
    obtain ⟨a,rfl|none,ay⟩ := al
    · exact row _ _ ay
    exact (none ⟨t,xt,(ay t).mpr yt⟩).elim
  have ef : ¬ Aligned Q e f := fun al => by
    have h := common e f e al loop ((read _ _).mpr rfl)
    exact Bool.noConfusion (show false = true from congrArg (fun x => (x.getD (false,false)).1) h)
  have eg : ¬ Aligned Q e g := fun al => by
    have h := common e g f al ((read _ _).mpr rfl) ((read _ _).mpr rfl)
    exact Bool.noConfusion (show false = true from congrArg (fun x => (x.getD (false,false)).1) h)
  have df : ¬ Aligned Q d f := fun al => by
    have h := common d f g al ((read _ _).mpr rfl) ((read _ _).mpr rfl)
    exact Bool.noConfusion (show false = true from congrArg (fun x => (x.getD (false,false)).1) h)
  have dg : ¬ Aligned Q d g := fun al => by
    have h := common d g d al ((read _ _).mpr rfl) ((read _ _).mpr rfl)
    exact Bool.noConfusion (show false = true from congrArg (fun x => (x.getD (false,false)).1) h)
  have blank : ∀ z, (∀ k, Aligned Q k z) → z = o := by
    rintro (_|⟨i,p⟩) all
    · rfl
    cases i <;> cases p
    · exact (ef (hs_exact_flip (all f))).elim
    · exact (df (hs_exact_flip (all f))).elim
    · exact (ef (all e)).elim
    exact (eg (all e)).elim
  have along (x : SmallPt) : Aligned Q x (flip x) := by
    refine ⟨flip x,.inr ?_,fun _ => Iff.rfl⟩
    rintro ⟨t,xt,yt⟩
    have a := (read _ _).mp xt
    have b := (read _ _).mp yt
    rcases x with _|⟨i,p⟩ <;> rcases t with _|⟨j,q⟩ <;> try cases i
    all_goals try cases p
    all_goals try cases j
    all_goals try cases q
    all_goals first | exact ne a.symm | exact ne b.symm
  have casesAll (x : SmallPt) : x = o ∨ x = e ∨ x = d ∨ x = f ∨ x = g := by
    rcases x with _|⟨i,p⟩
    · exact .inl rfl
    cases i <;> cases p
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    exact .inr (.inr (.inr (.inr rfl)))
  have slide (x k : SmallPt) (al : Aligned Q k x) : Aligned Q k (flip x) := by
    rcases casesAll k with h|h|h|h|h
    · cases h
      exact ⟨_,.inr (fun ⟨t,ot,_⟩ => zero t ot),fun _ => Iff.rfl⟩
    all_goals cases h
    all_goals rcases casesAll x with r|r|r|r|r <;> cases r
    all_goals first
      | exact al
      | exact along _
      | exact ⟨_,.inl rfl,fun _ => Iff.rfl⟩
      | exact (ef al).elim | exact (df al).elim | exact (eg al).elim | exact (dg al).elim
      | exact (ef (hs_exact_flip al)).elim | exact (df (hs_exact_flip al)).elim
      | exact (eg (hs_exact_flip al)).elim | exact (dg (hs_exact_flip al)).elim
  let T := fun i j => flip i = j
  have motion : LineMotion Q T := by
    refine ⟨fun x => ⟨_,rfl⟩,fun y => ⟨_,twice y⟩,?_⟩
    rintro x y rfl k
    exact ⟨slide x k,fun h => twice x ▸ slide (flip x) k h⟩
  have preserve : ∀ x y, F (flip x) (flip y) = F x y := by
    rintro (_|⟨i,p⟩) (_|⟨j,q⟩) <;> first | rfl | cases i <;> cases p <;> cases j <;> cases q <;> rfl
  have pair : pmv_pair Q T T := by
    refine ⟨motion,motion,?_⟩
    rintro x y _ _ rfl rfl xy
    exact (read _ _).mpr ((preserve x y).trans ((read x y).mp xy))
  have symQ (a b) (ab : Q a b) : Q b a := ab.elim Or.inr Or.inl
  have compare (S : SmallPt → SmallPt) (so : S o = o)
      (good : pmv_pair Q (fun i j => S i = j) (fun i j => S i = j))
      {H J : SmallPt → SmallPt → Prop} (p : pmv_pair Q H J) (he : H e (S e)) :
      ∀ x y, H x y ∨ J x y → S x = y := by
    have alongS (x y) (h : H x y ∨ J x y) : Aligned Q (S x) y := by
      have a := (good.1.2.2 (x := x) (y := S x) rfl (S x)).mpr
        ⟨_,.inl rfl,fun _ => Iff.rfl⟩
      exact h.elim (fun r => (p.1.2.2 r _).mp a) (fun r => (p.2.1.2.2 r _).mp a)
    have step {x t} (xt : Q x t) (ht : H t (S t)) (jt : J t (S t)) :
        H x (S x) ∧ J x (S x) ∧ ∀ y, H x y ∨ J x y → S x = y := by
      have edge : Q (S x) (S t) := good.2.2 rfl rfl xt
      have fix (y) (h : H x y ∨ J x y) : S x = y :=
        common _ _ _ (alongS _ _ h) edge (h.elim
          (fun r => p.2.2 r jt xt) (fun r => symQ _ _ (p.2.2 ht r (symQ _ _ xt))))
      obtain ⟨a,ha⟩ := p.1.1 x
      obtain ⟨b,jb⟩ := p.2.1.1 x
      exact ⟨(fix a (.inl ha)).symm ▸ ha,(fix b (.inr jb)).symm ▸ jb,fix⟩
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have sv : S e = v := common _ _ _ (alongS _ _ (.inr ev))
      (good.2.2 rfl rfl loop) (symQ _ _ (p.2.2 he ev loop))
    have je : J e (S e) := sv.symm ▸ ev
    obtain ⟨hf,jf,fixF⟩ := step (x := f) ((read _ _).mpr rfl) he je
    obtain ⟨hg,jg,fixG⟩ := step (x := g) ((read _ _).mpr rfl) hf jf
    intro x y h
    rcases casesAll x with r|r|r|r|r <;> cases r
    · apply so.trans
      exact (blank y (fun k => h.elim
        (fun r => (p.1.2.2 r k).mp ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ => Iff.rfl⟩)
        (fun r => (p.2.1.2.2 r k).mp ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ => Iff.rfl⟩))).symm
    · exact (step loop he je).2.2 y h
    · exact (step (x := d) ((read _ _).mpr rfl) hg jg).2.2 y h
    · exact fixF y h
    exact fixG y h
  have classify {H J : SmallPt → SmallPt → Prop} (p : pmv_pair Q H J) :
      (∀ x y, H x y ∨ J x y → x = y) ∨ (∀ x y, H x y ∨ J x y → flip x = y) := by
    obtain ⟨v,ev⟩ := p.1.1 e
    have a := (p.1.2.2 ev e).mp ⟨_,.inl rfl,fun _ => Iff.rfl⟩
    rcases casesAll v with r|r|r|r|r <;> cases r
    · obtain ⟨j,ej⟩ := p.2.1.1 e
      exact (zero _ (p.2.2 ev ej loop)).elim
    · exact .inl (compare (fun i => i) rfl (hs_exact_id Q) p ev)
    · exact .inr (compare flip rfl pair p ev)
    · exact (ef a).elim
    exact (eg a).elim
  have unitMove (i j) (m : am_mul Q e o e i j) : i = j := by
    rcases m with ⟨r,_⟩|⟨H,J,p,ee,ij⟩
    · exact (ne (row _ _ r).symm).elim
    exact compare (fun i => i) rfl (hs_exact_id Q) p ee _ _ (.inl ij)
  have whole : ∀ x y z, hs_scale_table Q e o e K x y z ↔ K x y z := by
    intro x y z
    constructor
    · rintro ⟨a,b,t,h,ax,by',tz⟩
      have i := unitMove _ _ ax
      have j := unitMove _ _ by'
      have k := unitMove _ _ tz
      cases i; cases j; cases k
      exact h
    have idm (t) : am_mul Q e o e t t := hs_exact_name (fun _ => Iff.rfl)
    exact fun h => ⟨x,y,z,h,idm _,idm _,idm _⟩
  have sign (x y) : am_mul Q e o d x y ↔ flip x = y := by
    constructor
    · rintro (⟨r,_⟩|⟨_,_,p,ed,xy⟩)
      · exact (live (row _ _ r)).elim
      exact compare flip rfl pair p ed _ _ (.inl xy)
    exact fun h => .inr ⟨T,T,pair,rfl,h⟩
  have inverse (x t) : (∃ y, am_mul Q e o d x y ∧ am_mul Q e o d y t) ↔ x = t := by
    constructor
    · rintro ⟨y,xy,yt⟩
      exact (twice x).symm.trans ((congrArg flip ((sign _ _).mp xy)).trans ((sign _ _).mp yt))
    rintro rfl
    exact ⟨_,(sign _ _).mpr rfl,(sign _ _).mpr (twice _)⟩
  have noRoot : ¬ ∃ u, am_mul Q e o u u d := by
    rintro ⟨u,⟨_,r⟩|⟨_,_,h,eu,ud⟩⟩
    · exact live (row _ _ r)
    rcases classify h with i|i
    · exact diff ((i _ _ (.inl eu)).trans (i _ _ (.inl ud))).symm
    exact diff ((i _ _ (.inl ud)).symm.trans
      ((congrArg flip (i _ _ (.inl eu)).symm).trans (twice e)))
  have act : am_mul Q e o d e d := .inr ⟨T,T,pair,rfl,rfl⟩
  have same := hs_exact_binary_return F two zero loop blank (fun z h => (row _ _ h).symm)
  have law := hs_exact_graph (e := e) (o := o) F left right diag ne ⟨e,same⟩
  have atD : Q d d := (read _ _).mpr rfl
  have split (x) : Origin Q x ∨ ¬ Origin Q x := by
    rcases casesAll x with r|r|r|r|r <;> cases r
    · exact .inl zero
    · exact .inr (fun h => h e loop)
    · exact .inr (fun h => h d atD)
    · exact .inr (fun h => h e ((read f e).mpr rfl))
    exact .inr (fun h => h d ((read g d).mpr rfl))
  have radial (k) : Radial Q k (flip k) := by
    obtain ⟨a,r,t⟩ := along k
    exact (row a (flip k) t) ▸ r
  have detect (k) (active : ¬ Origin Q k) (x) (quiet : sx_quiet Q k x) : Origin Q x := by
    have miss := quiet k (.inl rfl)
    have other := quiet (flip k) (radial k)
    rcases casesAll k with r|r|r|r|r <;> cases r
    · exact (active zero).elim
    all_goals rcases casesAll x with s|s|s|s|s <;> cases s
    all_goals first
      | exact zero
      | exact (miss ((read _ _).mpr rfl)).elim
      | exact (other ((read _ _).mpr rfl)).elim
  have conflict := hs_exact_ambiguous (K := K) (e := e) (a := e) (b := d) (t := e)
    left split detect (fun h => h e loop) (fun h => h d atD) diag rfl
  have intact (H J) (p : pmv_pair Q H J) (x y a b) (h : H x a) (j : J y b) :
      F a b = F x y := by
    rcases classify p with i|i
    · exact (congrArg (fun t => F t b) (i _ _ (.inl h)).symm).trans
        (congrArg (F x) (i _ _ (.inr j)).symm)
    exact (congrArg (fun t => F t b) (i _ _ (.inl h)).symm).trans
      ((congrArg (F (flip x)) (i _ _ (.inr j)).symm).trans (preserve x y))
  have fail : ¬ hs_rectangle Q e := by
    intro joint
    have roots := (hs_exact_kernel_roots F F o e left right (fun h => ne (h o)) rfl whole intact).mp joint
    rcases roots d d (along e) (along e) with b|b|⟨u,_,_,_,_,square,_⟩
    · exact b d atD
    · exact b d atD
    exact noRoot ⟨u,square⟩
  obtain ⟨_,_,back,again⟩ := hs_exact_recover F F o e left right (fun h => ne (h o)) rfl whole
  exact ⟨F,o,e,d,ne,live,diff,left,right,diag,law.1,act,
    fun y => ⟨⟨e,left y,act⟩,fun h => diff (h.symm.trans (left y))⟩,law.2.2.2.1,law.2.2.2.2,whole,row,intact,back,again,inverse,conflict,
    (conflict e (fun h => h e loop)).1,(conflict e (fun h => h e loop)).2,noRoot,fail⟩

#print axioms hs_exact_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
