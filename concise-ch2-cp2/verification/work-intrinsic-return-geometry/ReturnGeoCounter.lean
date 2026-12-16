import ReturnRigidEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


/-- A 25-point test of omitting displacement. Directions are three bits.
    Labels are residues modulo three, with none as zero. -/
def ge_counter_sum (a b : Option Bool) : Option Bool := by
  cases a with
  | none => exact b
  | some u =>
    cases b with
    | none => exact some u
    | some v =>
      cases u <;> cases v
      · exact some true
      · exact none
      · exact none
      exact some false

local notation "GCL" => Option Bool
local notation "GCDir" => Bool × Bool × Bool
local notation "GCPt" => Option (GCDir × GCL)
local infixl:65 " ⊞ᶜ " => ge_counter_sum
local notation "GCZ" => ((false,false,false) : GCDir)
local notation "GCA" => ((false,false,true) : GCDir)

def ge_counter_neg (a : GCL) : GCL := a ⊞ᶜ a

theorem ge_counter_comm (a b : GCL) : a ⊞ᶜ b = b ⊞ᶜ a := by
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> rfl

theorem ge_counter_assoc (a b c : GCL) : (a ⊞ᶜ b) ⊞ᶜ c = a ⊞ᶜ (b ⊞ᶜ c) := by
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> rcases c with _|(_|_) <;> rfl

theorem ge_counter_zero (a : GCL) : a ⊞ᶜ none = a := by cases a <;> rfl

theorem ge_counter_double (a : GCL) : ge_counter_neg a ⊞ᶜ ge_counter_neg a = a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

theorem ge_counter_inv (a b : GCL) : a ⊞ᶜ (ge_counter_neg a ⊞ᶜ b) = b := by
  rw [← ge_counter_assoc]
  cases a with
  | none => rfl
  | some c => cases c <;> rfl

theorem ge_counter_exchange (a b c : GCL) :
    (a ⊞ᶜ b) ⊞ᶜ (ge_counter_neg a ⊞ᶜ c) = b ⊞ᶜ c := by
  rw [ge_counter_comm a b,ge_counter_assoc,ge_counter_inv]

theorem ge_counter_cancel {a b c : GCL} (eq : a ⊞ᶜ c = b ⊞ᶜ c) : a=b := by
  have left (x : GCL) : ge_counter_neg c ⊞ᶜ (x ⊞ᶜ c) = x := by
    rw [ge_counter_comm x c,← ge_counter_assoc,ge_counter_comm _ c,ge_counter_assoc,ge_counter_inv]
  exact (left a).symm.trans ((congrArg (ge_counter_sum (ge_counter_neg c)) eq).trans (left b))

def ge_counter_xor (a b : GCDir) : GCDir :=
  (a.1 ^^ b.1,a.2.1 ^^ b.2.1,a.2.2 ^^ b.2.2)

local infixl:65 " ⊕ᶜ " => ge_counter_xor

theorem ge_counter_swap (a b : GCDir) : a ⊕ᶜ b = b ⊕ᶜ a :=
  by exact Prod.ext (Bool.xor_comm _ _) (Prod.ext (Bool.xor_comm _ _) (Bool.xor_comm _ _))

theorem ge_counter_group (a b c : GCDir) : (a ⊕ᶜ b) ⊕ᶜ c = a ⊕ᶜ (b ⊕ᶜ c) :=
  by exact Prod.ext (Bool.xor_assoc _ _ _) (Prod.ext (Bool.xor_assoc _ _ _) (Bool.xor_assoc _ _ _))

theorem ge_counter_self (a : GCDir) : a ⊕ᶜ a = GCZ :=
  by exact Prod.ext (Bool.xor_self _) (Prod.ext (Bool.xor_self _) (Bool.xor_self _))

theorem ge_counter_id (a : GCDir) : GCZ ⊕ᶜ a = a :=
  by exact Prod.ext (Bool.false_xor _) (Prod.ext (Bool.false_xor _) (Bool.false_xor _))

theorem ge_counter_back (a b : GCDir) : a ⊕ᶜ (a ⊕ᶜ b) = b := by
  rw [← ge_counter_group,ge_counter_self,ge_counter_id]

theorem ge_counter_displace (a b c : GCDir) :
    (a ⊕ᶜ b) ⊕ᶜ (a ⊕ᶜ c) = b ⊕ᶜ c := by
  rw [ge_counter_swap a b,ge_counter_group,ge_counter_back]

def ge_counter_weight (d : GCDir) : GCL :=
  cond d.1 none (cond d.2.1 (some (!d.2.2)) none)

local notation "GCW" => ge_counter_weight

/-- Every nonzero direction difference realizes all three label differences. -/
theorem ge_counter_range (d : GCDir) (nz : d≠GCZ) (a : GCL) :
    ∃ k, k≠GCA ∧ d ⊕ᶜ k ≠ GCA ∧ a ⊞ᶜ GCW (d ⊕ᶜ k) = GCW k := by
  obtain ⟨p,q,r⟩ := d
  cases p <;> cases q <;> cases r
  · exact (nz rfl).elim
  · cases a with
    | none =>
      exact ⟨(true,false,false),by decide,by decide,rfl⟩
    | some b =>
      cases b
      · exact ⟨(false,true,false),by decide,by decide,rfl⟩
      · exact ⟨(false,true,true),by decide,by decide,rfl⟩
  · cases a with
    | none =>
      exact ⟨(true,false,false),by decide,by decide,rfl⟩
    | some b =>
      cases b
      · exact ⟨(false,false,false),by decide,by decide,rfl⟩
      · exact ⟨(false,true,false),by decide,by decide,rfl⟩
  · cases a with
    | none =>
      exact ⟨(true,false,false),by decide,by decide,rfl⟩
    | some b =>
      cases b
      · exact ⟨(false,true,true),by decide,by decide,rfl⟩
      · exact ⟨(false,false,false),by decide,by decide,rfl⟩
  · cases a with
    | none =>
      exact ⟨(false,false,false),by decide,by decide,rfl⟩
    | some b =>
      cases b
      · exact ⟨(false,true,true),by decide,by decide,rfl⟩
      · exact ⟨(false,true,false),by decide,by decide,rfl⟩
  · cases a with
    | none =>
      exact ⟨(false,false,false),by decide,by decide,rfl⟩
    | some b =>
      cases b
      · exact ⟨(false,true,true),by decide,by decide,rfl⟩
      · exact ⟨(false,true,false),by decide,by decide,rfl⟩
  · cases a with
    | none =>
      exact ⟨(false,false,false),by decide,by decide,rfl⟩
    | some b =>
      cases b
      · exact ⟨(false,true,true),by decide,by decide,rfl⟩
      · exact ⟨(false,true,false),by decide,by decide,rfl⟩
  · cases a with
    | none =>
      exact ⟨(false,false,false),by decide,by decide,rfl⟩
    | some b =>
      cases b
      · exact ⟨(false,true,true),by decide,by decide,rfl⟩
      · exact ⟨(false,true,false),by decide,by decide,rfl⟩

def ge_counter_edge (x y : GCPt) : Prop :=
  ∃ i a j b, x=some (i,a) ∧ y=some (j,b) ∧ i ⊕ᶜ j ≠ GCA ∧ a ⊞ᶜ b = GCW (i ⊕ᶜ j)

local notation "GCQ" => ge_counter_edge
local notation "GCE" => (some (GCZ,(none : GCL)) : GCPt)

theorem ge_counter_sym (x y : GCPt) (h : GCQ x y) : GCQ y x := by
  obtain ⟨i,a,j,b,rfl,rfl,l,q⟩ := h
  refine ⟨j,b,i,a,rfl,rfl,?_,?_⟩
  · rwa [ge_counter_swap]
  rw [ge_counter_swap,ge_counter_comm,q]

theorem ge_counter_links {i j : GCDir} {a b : GCL} :
    GCQ (some (i,a)) (some (j,b)) ↔
      i ⊕ᶜ j ≠ GCA ∧ a ⊞ᶜ b = GCW (i ⊕ᶜ j) := by
  constructor
  · rintro ⟨u,v,w,z,h,k,l,q⟩
    cases h
    cases k
    exact ⟨l,q⟩
  exact fun h => ⟨_,_,_,_,rfl,rfl,h⟩

theorem ge_counter_empty : Origin GCQ none := by
  rintro _ ⟨_,_,_,_,eq,_⟩
  nomatch eq

theorem ge_counter_mate (i j : GCDir) (a : GCL) (ok : i ⊕ᶜ j ≠ GCA) :
    ∃ b : GCL, GCQ (some (i,a)) (some (j,b)) :=
  ⟨_,ge_counter_links.mpr ⟨ok,ge_counter_inv a _⟩⟩

theorem ge_counter_live (i : GCDir) (a : GCL) : ¬ Origin GCQ (some (i,a)) := by
  obtain ⟨b,h⟩ := ge_counter_mate i i a (by rw [ge_counter_self]; decide)
  exact fun z => z _ h

theorem ge_counter_distinct {i j : GCDir} (ne : i≠j) (a b : GCL) :
    ∃ z, GCQ (some (i,a)) z ∧ GCQ (some (j,b)) z := by
  have nz : j ⊕ᶜ i ≠ GCZ := by
    intro eq
    apply ne
    exact (ge_counter_back j i).symm.trans
      ((congrArg (ge_counter_xor j) eq).trans
        ((ge_counter_swap _ _).trans (ge_counter_id _)))
  obtain ⟨k,l,r,hk⟩ := ge_counter_range _ nz (a ⊞ᶜ ge_counter_neg b)
  refine ⟨some (i ⊕ᶜ k,ge_counter_neg b ⊞ᶜ GCW ((j ⊕ᶜ i) ⊕ᶜ k)),
    ge_counter_links.mpr ?_,ge_counter_links.mpr ?_⟩
  · rw [ge_counter_back,← ge_counter_assoc]
    exact ⟨l,hk⟩
  rw [← ge_counter_group,ge_counter_inv]
  exact ⟨r,rfl⟩

theorem ge_counter_share {i : GCDir} {a b : GCL} {z : GCPt}
    (xz : GCQ (some (i,a)) z) (yz : GCQ (some (i,b)) z) : a=b := by
  rcases z with _|⟨j,c⟩
  · exact (ge_counter_empty _ (ge_counter_sym _ _ xz)).elim
  exact ge_counter_cancel ((ge_counter_links.mp xz).2.trans (ge_counter_links.mp yz).2.symm)

theorem ge_counter_rad {i j : GCDir} {a b : GCL} :
    Radial GCQ (some (i,a)) (some (j,b)) ↔ i=j := by
  constructor
  · rintro (v|miss)
    · cases v; rfl
    exact Decidable.byContradiction fun ne => miss (ge_counter_distinct ne a b)
  rintro rfl
  exact Decidable.byCases (p:=a=b) (fun eq => .inl (eq ▸ rfl))
    fun ne => .inr fun ⟨_,xz,yz⟩ => ne (ge_counter_share xz yz)

theorem ge_counter_null (x : GCPt) : Radial GCQ x none :=
  .inr fun ⟨_,_,h⟩ => ge_counter_empty _ h

theorem ge_counter_line {i j : GCDir} {a b : GCL} :
    Aligned GCQ (some (i,a)) (some (j,b)) ↔ i=j := by
  constructor
  · rintro ⟨u,r,row⟩
    rcases u with _|⟨k,c⟩
    · exact (ge_counter_live _ _ (fun t h => ge_counter_empty _ ((row t).mpr h))).elim
    obtain rfl := ge_counter_rad.mp r
    have ok : i ⊕ᶜ (i ⊕ᶜ GCA) = GCA := ge_counter_back _ _
    apply Decidable.byContradiction
    intro ne
    have w : j ⊕ᶜ (i ⊕ᶜ GCA) ≠ GCA := by
      intro eq
      rw [← ge_counter_group,ge_counter_swap _ GCA] at eq
      have ij := (ge_counter_back GCA (j ⊕ᶜ i)).symm.trans
        ((congrArg (ge_counter_xor GCA) eq).trans (ge_counter_self GCA))
      exact ne ((ge_counter_back j i).symm.trans
        ((congrArg (ge_counter_xor j) ij).trans
          ((ge_counter_swap _ _).trans (ge_counter_id _))))
    obtain ⟨d,ed⟩ := ge_counter_mate j _ b w
    exact (ge_counter_links.mp ((row _).mpr ed)).1 ok
  intro eq
  exact ⟨_,ge_counter_rad.mpr eq,fun _ => Iff.rfl⟩

theorem ge_counter_quiet {i j : GCDir} {a b : GCL} :
    sx_quiet GCQ (some (i,a)) (some (j,b)) ↔ i ⊕ᶜ j = GCA := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro ne
    obtain ⟨c,p⟩ := ge_counter_mate j i b (by rwa [ge_counter_swap])
    exact h _ (ge_counter_rad.mpr rfl) p
  intro eq z r hit
  rcases z with _|⟨k,c⟩
  · exact ge_counter_empty _ (ge_counter_sym _ _ hit)
  obtain rfl := ge_counter_rad.mp r
  exact (ge_counter_links.mp hit).1 ((ge_counter_swap _ _).trans eq)

theorem ge_counter_layer (x : GCPt) :
    sx_next GCQ (sx_quiet GCQ GCE) x ↔ Radial GCQ GCE x := by
  constructor
  · rintro ⟨y,live,q,p⟩
    rcases y with _|⟨j,b⟩
    · exact (live ge_counter_empty).elim
    rcases x with _|⟨k,c⟩
    · exact ge_counter_null _
    have eq : j=GCA := (ge_counter_id _).symm.trans (ge_counter_quiet.mp q)
    subst j
    exact ge_counter_rad.mpr ((ge_counter_self GCA).symm.trans
      ((congrArg (ge_counter_xor GCA) (ge_counter_quiet.mp p).symm).trans
        (ge_counter_back _ _)))
  intro r
  refine ⟨some (GCA,(none : GCL)),ge_counter_live _ _,ge_counter_quiet.mpr rfl,?_⟩
  rcases x with _|⟨j,b⟩
  · exact fun _ _ => ge_counter_empty _
  have hj := ge_counter_rad.mp r
  subst j
  exact ge_counter_quiet.mpr rfl

theorem ge_counter_fixed {M N : GCPt → GCPt → Prop} (p : sc_pair GCQ M N)
    {i : GCDir} {a : GCL} {z : GCPt} (h : M (some (i,a)) z) :
    ∃ b, z=some (i,b) := by
  rcases z with _|⟨j,b⟩
  · exact (ge_counter_live _ _ ((sc_origin p h).mpr ge_counter_empty)).elim
  have eq := ge_counter_line.mp ((p.1.2.2 h _).mp
    ((ge_counter_line (a:=a)).mpr rfl))
  subst j
  exact ⟨b,rfl⟩

/-- A shared incident point forces two equal labels to have equal
    images under every first component of a paired motion. -/
theorem ge_counter_common {M N : GCPt → GCPt → Prop} (p : sc_pair GCQ M N)
    {i j : GCDir} {a b c : GCL} (ne : i≠j)
    (x : M (some (i,a)) (some (i,b))) (y : M (some (j,a)) (some (j,c))) :
    b=c := by
  obtain ⟨z,xz,yz⟩ := ge_counter_distinct ne a a
  rcases z with _|⟨k,l⟩
  · exact (ge_counter_empty _ (ge_counter_sym _ _ xz)).elim
  obtain ⟨u,zu⟩ := p.2.1.1 (some (k,l))
  obtain ⟨d,rfl⟩ := ge_counter_fixed (sc_swap ge_counter_sym p) zu
  have eq := (ge_counter_links.mp xz).2.symm.trans (ge_counter_links.mp yz).2
  exact ge_counter_cancel ((ge_counter_links.mp ((p.2.2 x zu).mp xz)).2.trans
    (eq.trans (ge_counter_links.mp ((p.2.2 y zu).mp yz)).2.symm))

def ge_counter_rotate (d : GCDir) (x : GCPt) : GCPt :=
  by cases x with
     | none => exact none
     | some p => exact some (d ⊕ᶜ p.1,p.2)

theorem ge_counter_turn (d : GCDir) :
    rb_turn GCQ (fun x y => ge_counter_rotate d x=y) := by
  refine ⟨fun x => ⟨_,rfl⟩,fun x => ⟨ge_counter_rotate d x,?_⟩,?_,?_⟩
  · rcases x with _|⟨i,a⟩
    · rfl
    change some (d ⊕ᶜ (d ⊕ᶜ i),a) = some (i,a)
    rw [ge_counter_back]
  · rintro x y _ _ rfl rfl
    rcases x with _|⟨i,a⟩
    · exact ⟨fun h => (ge_counter_empty _ h).elim,fun h => (ge_counter_empty _ h).elim⟩
    rcases y with _|⟨j,b⟩
    · exact ⟨fun h => (ge_counter_empty _ (ge_counter_sym _ _ h)).elim,
        fun h => (ge_counter_empty _ (ge_counter_sym _ _ h)).elim⟩
    apply ge_counter_links.trans
    apply Iff.trans _ ge_counter_links.symm
    change _ ↔ ((d ⊕ᶜ i) ⊕ᶜ (d ⊕ᶜ j) ≠ GCA ∧ a ⊞ᶜ b = GCW ((d ⊕ᶜ i) ⊕ᶜ (d ⊕ᶜ j)))
    rw [ge_counter_displace]
  rintro M N p y _ rfl
  obtain ⟨z,yz⟩ := p.1.1 y
  rcases y with _|⟨i,a⟩
  · have oz := (sc_origin p yz).mp ge_counter_empty
    rcases z with _|⟨_,_⟩
    · exact ⟨none,none,yz,yz,rfl⟩
    exact (ge_counter_live _ _ oz).elim
  obtain ⟨b,rfl⟩ := ge_counter_fixed p yz
  refine ⟨_,_,yz,?_,rfl⟩
  change M (some (d ⊕ᶜ i,a)) (some (d ⊕ᶜ i,b))
  apply Decidable.byCases (p:=i=d ⊕ᶜ i)
  · intro eq
    rw [← eq]
    exact yz
  intro ne
  obtain ⟨w,m⟩ := p.1.1 (some (d ⊕ᶜ i,a))
  obtain ⟨c,rfl⟩ := ge_counter_fixed p m
  have eq := ge_counter_common p ne yz m
  subst c
  exact m

theorem ge_counter_address (i : GCDir) :
    ∃ a, Radial GCQ GCE a ∧ Same GCQ GCE (some (i,none)) a := by
  apply Decidable.byCases (p:=i=GCA)
  · rintro rfl
    refine ⟨none,ge_counter_null _,?_⟩
    intro y r
    have no : ¬ GCQ (some (GCA,none)) y := by
      intro hit
      rcases y with _|⟨j,b⟩
      · exact ge_counter_empty _ (ge_counter_sym _ _ hit)
      have eq := ge_counter_rad.mp r
      subst j
      exact (ge_counter_links.mp hit).1 rfl
    exact ⟨fun h => (no h).elim,fun h => (ge_counter_empty _ h).elim⟩
  intro ne
  refine ⟨some (GCZ,ge_counter_neg (GCW i)),ge_counter_rad.mpr rfl,?_⟩
  intro y r
  rcases y with _|⟨j,b⟩
  · exact ⟨fun h => (ge_counter_empty _ (ge_counter_sym _ _ h)).elim,
      fun h => (ge_counter_empty _ (ge_counter_sym _ _ h)).elim⟩
  have eq := ge_counter_rad.mp r
  subst j
  apply ge_counter_links.trans
  apply Iff.trans _ ge_counter_links.symm
  rw [ge_counter_swap i GCZ,ge_counter_id]
  change (i≠GCA ∧ b=GCW i) ↔ (GCZ≠GCA ∧ ge_counter_neg (GCW i) ⊞ᶜ b = none)
  constructor
  · rintro ⟨_,rfl⟩
    exact ⟨by decide,by rw [ge_counter_comm,← ge_counter_zero (ge_counter_neg (GCW i)),ge_counter_inv]⟩
  rintro ⟨_,k⟩
  exact ⟨ne,(ge_counter_inv (GCW i) b).symm.trans ((congrArg (ge_counter_sum (GCW i)) k).trans
    (ge_counter_zero _))⟩

theorem ge_counter_supply (x : GCPt) :
    ∃ y D, rb_turn GCQ D ∧ D x y ∧ Aligned GCQ GCE y ∧
      ∃ u a, D u GCE ∧ Radial GCQ GCE a ∧ Same GCQ GCE u a := by
  rcases x with _|⟨i,b⟩
  · exact ⟨_,_,ge_counter_turn GCZ,rfl,⟨none,ge_counter_null _,fun _ => Iff.rfl⟩,
      GCE,GCE,rfl,.inl rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨a,r,s⟩ := ge_counter_address i
  refine ⟨some (GCZ,b),_,ge_counter_turn i,?_,ge_counter_line.mpr rfl,some (i,none),a,?_,r,s⟩
  · change some (i ⊕ᶜ i,b)=some (GCZ,b)
    rw [ge_counter_self]
  change some (i ⊕ᶜ i,(none : GCL))=GCE
  rw [ge_counter_self]

def ge_counter_add (c : GCL) (x : GCPt) : GCPt := by
  cases x with
  | none => exact none
  | some p => exact some (p.1,c ⊞ᶜ p.2)

local notation "GCM" => ge_counter_add

theorem ge_counter_motion (c : GCL) : LineMotion GCQ (fun x y => GCM c x=y) := by
  refine ⟨fun x => ⟨_,rfl⟩,fun x => ⟨GCM (ge_counter_neg c) x,?_⟩,?_⟩
  · rcases x with _|⟨i,a⟩
    · rfl
    change some (i,c ⊞ᶜ (ge_counter_neg c ⊞ᶜ a))=some (i,a)
    rw [ge_counter_inv]
  rintro x _ rfl y
  rcases x with _|⟨i,a⟩
  · exact Iff.rfl
  rcases y with _|⟨j,b⟩
  · have all (x : GCPt) : Aligned GCQ none x :=
      ⟨x,.inr fun ⟨_,a,_⟩ => ge_counter_empty _ a,fun _ => Iff.rfl⟩
    exact ⟨fun _ => all _,fun _ => all _⟩
  exact ge_counter_line.trans ge_counter_line.symm

theorem ge_counter_pair (c : GCL) :
    sc_pair GCQ (fun x y => GCM c x=y) (fun x y => GCM (ge_counter_neg c) x=y) := by
  refine ⟨ge_counter_motion c,ge_counter_motion _,?_⟩
  rintro x y _ _ rfl rfl
  rcases x with _|⟨i,a⟩
  · exact ⟨fun h => (ge_counter_empty _ h).elim,fun h => (ge_counter_empty _ h).elim⟩
  rcases y with _|⟨j,b⟩
  · exact ⟨fun h => (ge_counter_empty _ (ge_counter_sym _ _ h)).elim,
      fun h => (ge_counter_empty _ (ge_counter_sym _ _ h)).elim⟩
  change _ ↔ GCQ (some (i,c ⊞ᶜ a)) (some (j,ge_counter_neg c ⊞ᶜ b))
  apply ge_counter_links.trans
  apply Iff.trans _ ge_counter_links.symm
  rw [ge_counter_exchange]

theorem ge_counter_local : rb_local GCQ GCE none := by
  intro x y rx ry
  rcases x with _|⟨i,a⟩
  · exact .inl rfl
  rcases y with _|⟨j,b⟩
  · exact .inr (.inl rfl)
  have ei := ge_counter_rad.mp rx
  have ej := ge_counter_rad.mp ry
  subst i
  subst j
  refine .inr (.inr ⟨_,_,_,_,sx_next GCQ (sx_quiet GCQ GCE),some (GCZ,b ⊞ᶜ a),
    ge_counter_pair (ge_counter_neg a),ge_counter_pair b,?_,rfl,?_,
    (ge_counter_layer _).mpr rx,?_⟩)
  · change some (GCZ,b ⊞ᶜ none)=some (GCZ,b)
    rw [ge_counter_zero]
  · intro P first step
    refine step _ _ _ _ _ (first _ _ rfl rfl) ?_ ?_
    · change some (GCZ,ge_counter_neg a ⊞ᶜ (ge_counter_neg a ⊞ᶜ none))=some (GCZ,a)
      rw [ge_counter_zero,ge_counter_double]
    change some (GCZ,ge_counter_neg a ⊞ᶜ (ge_counter_neg a ⊞ᶜ b))=some (GCZ,b ⊞ᶜ a)
    rw [← ge_counter_assoc,ge_counter_double,ge_counter_comm]
  intro z hz
  rcases z with _|⟨k,v⟩
  · exact ge_counter_null _
  exact ge_counter_rad.mpr (ge_counter_rad.mp ((ge_counter_layer _).mp hz))

theorem ge_counter_moves : ¬ rb_still GCQ GCE := by
  intro fixed
  have row := fixed _ _ (ge_counter_pair (some true)) _ rfl
  have loop : GCQ GCE GCE := ge_counter_links.mpr ⟨by decide,rfl⟩
  have wrong := (ge_counter_links.mp ((row _).mp loop)).2
  nomatch wrong

/-- Even sending the origin to e by a parallel relation fails.
    Two distinct live rows touch both e and y. Their preimages would
    both be quiet at both directions and hence would both be the origin. -/
theorem ge_counter_no_parallel :
    ¬ ∃ P, Generation.Parallel GCQ P ∧ P none GCE := by
  rintro ⟨P,p,oe⟩
  let j : GCDir := (true,false,false)
  let y : GCPt := some (j,none)
  have ee : GCQ GCE GCE := ge_counter_links.mpr ⟨by decide,rfl⟩
  have ye : GCQ y GCE := ge_counter_links.mpr ⟨by decide,rfl⟩
  have yy : GCQ y y := ge_counter_links.mpr ⟨by decide,rfl⟩
  obtain ⟨z,zy⟩ := p.onto y
  have silent (k : GCPt) (ek : GCQ GCE k) (yk : GCQ y k) : sx_quiet GCQ k z := by
    have ne : ¬ Origin GCQ k := fun q => q _ (ge_counter_sym _ _ ek)
    have eq := (p.compare ne oe zy).mpr (rb_shift_meet ge_counter_sym ek yk)
    exact fun a ra hit => ge_counter_empty _ ((eq a ra).mpr hit)
  rcases z with _|⟨i,b⟩
  · have row := dc_parallel_row ge_counter_sym p oe zy (fun _ => Iff.rfl)
    exact Bool.noConfusion (congrArg Prod.fst
      (ge_counter_line.mp (show Aligned GCQ GCE (some (j,none)) from ⟨GCE,.inl rfl,row⟩)))
  have eq := (ge_counter_quiet.mp (silent GCE ee ye)).trans
    (ge_counter_quiet.mp (silent y (ge_counter_sym _ _ ye) yy)).symm
  have pin (u : GCDir) : i ⊕ᶜ (u ⊕ᶜ i) = u := by rw [ge_counter_swap u i,ge_counter_back]
  exact Bool.noConfusion (congrArg Prod.fst
    ((pin GCZ).symm.trans ((congrArg (ge_counter_xor i) eq).trans (pin j))))

/-- Symmetry, the addressed turns and the joint local walks coexist
    with a unique isolated point, distinct marks, moving rows and a
    genuine two-step angular return, even when no displacement exists. -/
theorem ge_counter_independent :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      (∀ x y, Q x y → Q y x) ∧ rb_local Q e o ∧
      (∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y ∧
        ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a) ∧
      e≠o ∧ (∀ x, Origin Q x ↔ x=o) ∧ Q e e ∧ ¬ Q o e ∧ ¬ rb_still Q e ∧
      ¬ sx_quiet Q e e ∧ (∀ x, sx_next Q (sx_quiet Q e) x ↔ Radial Q e x) ∧
      (¬ ∃ P, Generation.Parallel Q P ∧ P o e) ∧ ¬ rb_shift Q e o ∧ ¬ rr_datum Q := by
  have ee : GCQ GCE GCE := ge_counter_links.mpr ⟨by decide,rfl⟩
  refine ⟨GCPt,GCQ,GCE,none,ge_counter_sym,ge_counter_local,ge_counter_supply,
    (fun eq => nomatch eq),?_,ee,ge_counter_empty _,ge_counter_moves,
    (fun quiet => quiet _ (.inl rfl) ee),ge_counter_layer,ge_counter_no_parallel,?_,?_⟩
  · intro x
    constructor
    · intro z
      rcases x with _|⟨i,a⟩
      · rfl
      exact (ge_counter_live i a z).elim
    rintro rfl
    exact ge_counter_empty
  · rintro ⟨P,_,p,_,_,oe,_⟩
    exact ge_counter_no_parallel ⟨P,p,oe⟩
  rintro ⟨proper,e,o,h⟩
  exact (rr_tests h).2.2.1.mp proper GCE ee

#print axioms ge_counter_sum
#print axioms ge_counter_neg
#print axioms ge_counter_comm
#print axioms ge_counter_assoc
#print axioms ge_counter_zero
#print axioms ge_counter_double
#print axioms ge_counter_inv
#print axioms ge_counter_exchange
#print axioms ge_counter_cancel
#print axioms ge_counter_xor
#print axioms ge_counter_swap
#print axioms ge_counter_group
#print axioms ge_counter_self
#print axioms ge_counter_id
#print axioms ge_counter_back
#print axioms ge_counter_displace
#print axioms ge_counter_weight
#print axioms ge_counter_range
#print axioms ge_counter_edge
#print axioms ge_counter_sym
#print axioms ge_counter_links
#print axioms ge_counter_empty
#print axioms ge_counter_mate
#print axioms ge_counter_live
#print axioms ge_counter_distinct
#print axioms ge_counter_share
#print axioms ge_counter_rad
#print axioms ge_counter_null
#print axioms ge_counter_line
#print axioms ge_counter_quiet
#print axioms ge_counter_layer
#print axioms ge_counter_fixed
#print axioms ge_counter_common
#print axioms ge_counter_rotate
#print axioms ge_counter_turn
#print axioms ge_counter_address
#print axioms ge_counter_supply
#print axioms ge_counter_add
#print axioms ge_counter_motion
#print axioms ge_counter_pair
#print axioms ge_counter_local
#print axioms ge_counter_moves
#print axioms ge_counter_no_parallel
#print axioms ge_counter_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
