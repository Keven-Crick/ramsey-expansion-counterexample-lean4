module
public import Init
/-! Two oppositely read binary trees. All indices are zero-based. -/
@[expose] public section
namespace TwoTrees
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section

structure Obj where
  V : Type
  all : List V
  cover : ∀ v, v ∈ all
  red : V → Bool
  R : V → V → V → V → Prop

variable {A B C : Obj} {m n N : Nat}
def Pair (A : Obj) (x y : A.V) := x ≠ y ∧ A.red x = A.red y
def Before (r : Bool) (x y : Nat) := if r then x < y else y < x
def Fork (A : Obj) (x y z : A.V) :=
  A.R x y x z ∧ A.R x z x y ∧
  (if A.red x then ¬ A.R y z x y else ¬ A.R x y y z)
/-- Valid arguments, symmetry, totality, transitivity and the two tree laws. -/
def Rule (A : Obj) (a b c d e f : A.V) :=
  (A.R a b c d → Pair A a b ∧ Pair A c d) ∧
  (Pair A a b → A.R a b b a) ∧
  (Pair A a b → Pair A c d → A.R a b c d ∨ A.R c d a b) ∧
  (A.R a b c d → A.R c d e f → A.R a b e f) ∧
  (Pair A a b → Pair A a c → b ≠ c → Fork A a b c ∨ Fork A b a c ∨ Fork A c a b)
def Good (A : Obj) (s : List A.V) :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, ∀ e ∈ s, ∀ f ∈ s, Rule A a b c d e f
def K (A : Obj) := ∀ a b c d e f, Rule A a b c d e f
def Minimal (A : Obj) (s : List A.V) :=
  ¬ Good A s ∧ ∀ t : List A.V, t ⊆ s → t.length < s.length → Good A t
structure Emb (A B : Obj) where
  toFun : A.V → B.V
  inj : ∀ ⦃a b⦄, toFun a = toFun b → a = b
  col : ∀ a, B.red (toFun a) = A.red a
  rel : ∀ a b c d, B.R (toFun a) (toFun b) (toFun c) (toFun d) ↔ A.R a b c d
instance : CoeFun (Emb A B) (fun _ => A.V → B.V) := ⟨Emb.toFun⟩
def comp (g : Emb B C) (f : Emb A B) : Emb A C :=
  ⟨fun x => g (f x), fun _ _ h => f.inj (g.inj h),
   fun x => (g.col _).trans (f.col x), fun a b c d => (g.rel ..).trans (f.rel ..)⟩
abbrev Word (n : Nat) := Fin n → Bool
def Split (r : Bool) (x y : Word n) (i : Fin n) :=
  x i ≠ y i ∧ ∀ j : Fin n, Before r j.val i.val → x j = y j
def cons (b : Bool) (x : Word n) : Word (n+1) := Fin.cases b x
def words : (n : Nat) → List (Word n)
  | 0 => [fun _ => false]
  | k+1 => (words k).map (cons false) ++ (words k).map (cons true)
theorem memWords (x : Word n) : x ∈ words n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ k ih =>
    have e : cons (x 0) (fun j => x j.succ) = x := by
      funext i; cases i using Fin.cases <;> simp [cons]
    have f := List.mem_map.mpr ⟨_, ih _, e⟩
    rw [words,List.mem_append]
    cases h : x 0 <;> rw [h] at f
    · exact .inl f
    · exact .inr f
theorem leafCover (n : Nat) (p : Bool × Word n) : p ∈
    (words n).map (Prod.mk true) ++ (words n).map (Prod.mk false) := by
  rcases p with ⟨b,x⟩; cases b <;> simp [memWords]
def T (n : Nat) : Obj where
  V := Bool × Word n
  all := (words n).map (Prod.mk true) ++ (words n).map (Prod.mk false)
  cover := leafCover n
  red := Prod.fst
  R a b c d := a.1 = b.1 ∧ c.1 = d.1 ∧ ∃ i j,
    Split a.1 a.2 b.2 i ∧ Split c.1 c.2 d.2 j ∧ i.val ≤ j.val
def Labels (A : Obj) (n : Nat) (L : A.V → A.V → Nat) :=
  (∀ x y, Pair A x y → L x y < n) ∧
  ∀ x y z w, A.R x y z w ↔ Pair A x y ∧ Pair A z w ∧ L x y ≤ L z w
def Fits (A : Obj) (L : A.V → A.V → Nat) (f : A.V → Word n) (s : A.V → Prop) :=
  ∀ x y, s x → s y → Pair A x y → ∃ i, i.val = L x y ∧ Split (A.red x) (f x) (f y) i
def Strong : Prop := ∀ {A B C : Obj}, K A → K B → K C → ∀ (f : Emb A B) (g : Emb A C),
  ∃ (D : Obj) (_ : K D) (u : Emb B D) (v : Emb C D),
    (∀ a, u (f a) = v (g a)) ∧ ∀ b c, u b = v c → ∃ a, f a = b ∧ g a = c
def score (x y : Word n) := ((List.finRange n).map fun i => (x i && y i).toNat).sum
def colour (m : Nat) (x y : Word n) := score x y % m
/-- Some fixed red leaf sees every residue against the blue leaves in this copy. -/
def RowFull (m : Nat) (f : Emb (T n) (T N)) :=
  ∃ x : Word n, ∀ t : Nat, t < m → ∃ y : Word n,
    colour m (f (true,x)).2 (f (false,y)).2 = t
def DegreeInfinite := ∀ m ≥ 2, ∀ C : Obj, K C →
  ∃ χ : Emb (T 0) C → Fin m, ∀ f : Emb (T (2*m-3)) C,
    ∀ t, ∃ e : Emb (T 0) (T (2*m-3)), χ (comp f e) = t

private theorem shortBad (A : Obj) (s : List A.V) (h : ¬Good A s) :
    ∃ t : List A.V, t ⊆ s ∧ t.length ≤ 6 ∧ ¬Good A t := by
  apply Classical.byContradiction; intro hn
  apply h
  intro a ha b hb c hc d hd e he f hf
  have sub : [a,b,c,d,e,f] ⊆ s := by
    intro v hv; simp at hv; rcases hv with h|h|h|h|h|h <;> subst v <;> assumption
  exact Classical.byContradiction fun fail => hn ⟨_,sub,by simp,fun ok =>
    fail (ok a (by simp) b (by simp) c (by simp) d (by simp) e (by simp) f (by simp))⟩
theorem observation2 (A : Obj) : K A ↔ ∀ s : List A.V, s.length ≤ 6 → Good A s := by
  constructor
  · exact fun k _ _ a _ b _ c _ d _ e _ f _ => k a b c d e f
  · intro k a b c d e f
    exact k [a,b,c,d,e,f] (by simp) a (by simp) b (by simp) c (by simp) d (by simp) e (by simp) f (by simp)
private theorem shrink (A : Obj) (s : List A.V) (bad : ¬Good A s) :
    ∃ t : List A.V, t ⊆ s ∧ t.length ≤ s.length ∧ Minimal A t := by
  by_cases h : ∀ t : List A.V, t ⊆ s → t.length < s.length → Good A t
  · exact ⟨s,fun _ x => x, Nat.le_refl _,bad,h⟩
  · simp only [Classical.not_forall] at h
    obtain ⟨t,ss,lt,b⟩ := h
    obtain ⟨r,sr,lr,mr⟩ := shrink A t b
    exact ⟨r,fun _ h => ss (sr h), by omega,mr⟩
termination_by s.length
theorem exactBasis (A : Obj) (s : List A.V) :
    (¬Good A s ↔ ∃ t : List A.V, t ⊆ s ∧ t.length ≤ 6 ∧ Minimal A t) ∧
    (Minimal A s → s.length ≤ 6 ∧ s.Nodup) := by
  constructor
  · constructor
    · intro h
      obtain ⟨t,st,l,b⟩ := shortBad A s h
      obtain ⟨r,sr,lr,mr⟩ := shrink A t b
      exact ⟨r,fun _ h => st (sr h),by omega,mr⟩
    · rintro ⟨t,ht,_,b,_⟩ g
      exact b fun a ha b hb c hc d hd e he f hf =>
        g a (ht ha) b (ht hb) c (ht hc) d (ht hd) e (ht he) f (ht hf)
  · rintro ⟨b,mn⟩
    obtain ⟨t,st,l,h⟩ := shortBad A s b
    have le : s.length ≤ t.length := Nat.le_of_not_lt fun u => h (mn t st u)
    refine ⟨by omega,?_⟩
    suffices aux : ∀ l : List A.V, ¬l.Nodup → ∃ r : List A.V, r ⊆ l ∧ l ⊆ r ∧ r.length < l.length by
      apply Classical.byContradiction; intro hn
      obtain ⟨r,rs,sr,lt⟩ := aux s hn
      have g := mn r rs lt
      exact b fun a ha b hb c hc d hd e he f hf =>
        g a (sr ha) b (sr hb) c (sr hc) d (sr hd) e (sr he) f (sr hf)
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hn
      by_cases ha : a ∈ l
      · exact ⟨l,fun _ h => .tail _ h,by
          intro x hx; rcases List.mem_cons.mp hx with rfl|h; exact ha; exact h,by simp⟩
      · obtain ⟨r,rs,sr,lt⟩ := ih (fun h => hn (List.nodup_cons.mpr ⟨ha,h⟩))
        exact ⟨a::r,List.cons_subset_cons _ rs,List.cons_subset_cons _ sr,by simpa⟩

/-- The exact obstruction test on a finite vertex list, using one deletion per vertex. -/
theorem deletionTest (A : Obj) [DecidableEq A.V] (s : List A.V) :
    Minimal A s ↔ s.Nodup ∧ s.length ≤ 6 ∧ ¬Good A s ∧ ∀ x ∈ s, Good A (s.erase x) := by
  constructor
  · intro h
    obtain ⟨l,d⟩ := (exactBasis A s).2 h
    refine ⟨d,l,h.1,fun x hx => h.2 _ List.erase_subset ?_⟩
    rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
  · rintro ⟨nd,_,bad,g⟩
    refine ⟨bad,fun t ts lt => ?_⟩
    have miss : ∃ x ∈ s, x ∉ t := by
      apply Classical.byContradiction; intro h
      exact Nat.not_le.mpr lt (nd.length_le_of_subset fun x hx =>
        Classical.byContradiction fun e => h ⟨x,hx,e⟩)
    obtain ⟨x,hx,out⟩ := miss
    have sub : t ⊆ s.erase x := fun y hy =>
      (List.mem_erase_of_ne (show y ≠ x from fun h => out (h ▸ hy))).mpr (ts hy)
    exact fun a ha b hb c hc d hd e he f hf =>
      g x hx a (sub ha) b (sub hb) c (sub hc) d (sub hd) e (sub he) f (sub hf)

/- Three cherries in cyclic order above two ordinary branching levels. -/
theorem twoBound (x : Fin 6) : 2+x.val/2 < 5 := by omega
def lev (x y : Fin 6) : Fin 5 :=
  if x.val/2 = y.val/2 then ⟨2+x.val/2,twoBound x⟩ else if x.val < 2 ∨ y.val < 2 then 0 else 1
def cyc (a b : Fin 5) := (a ≤ b ∧ ¬(a = 2 ∧ b = 4)) ∨ (a = 4 ∧ b = 2)
abbrev six : Obj := ⟨Fin 6, List.finRange 6, List.mem_finRange, fun _ => true,
  fun a b c d => a ≠ b ∧ c ≠ d ∧ cyc (lev a b) (lev c d)⟩
private theorem twin (a b : Fin 6) (v : Fin 6) (h : a ≠ b) (f : lev a b = ⟨2+v.val/2,by omega⟩) :
    v = a ∨ v = b := by
  have t := congrArg Fin.val f
  unfold lev at t; split at t
  · simp only [Fin.ext_iff] at *; omega
  · split at t <;> simp at t <;> omega
private def sixFork (x y z : Fin 6) :=
  let q := fun (u v w t : Fin 6) => u ≠ v ∧ w ≠ t ∧ cyc (lev u v) (lev w t)
  q x y x z ∧ q x z x y ∧ ¬q y z x y
private instance (x y z : Fin 6) : Decidable (sixFork x y z) := by unfold sixFork; dsimp only; unfold cyc; infer_instance
theorem sixMinimal : Minimal six six.all := by
  constructor
  · intro h
    have r := (h 0 (List.mem_finRange _) 1 (List.mem_finRange _) 2 (List.mem_finRange _)
      3 (List.mem_finRange _) 4 (List.mem_finRange _) 5 (List.mem_finRange _)).2.2.2.1
    have nh : ¬ six.R 0 1 4 5 := by unfold six; dsimp only; unfold cyc; decide
    exact nh (r (by unfold six; dsimp only; unfold cyc; decide) (by unfold six; dsimp only; unfold cyc; decide))
  · intro s sub lt
    change List (Fin 6) at s
    intro a ha b hb c hc d hd e he f hf
    change Fin 6 at a b c d e f
    have sw : ∀ x y : Fin 6, lev x y = lev y x := by decide
    have tot : ∀ x y : Fin 5, cyc x y ∨ cyc y x := by unfold cyc; decide
    refine ⟨fun h => ⟨⟨h.1,rfl⟩,h.2.1,rfl⟩, fun h => ⟨h.1,Ne.symm h.1,?_⟩,?_,?_,?_⟩
    · rw [sw b a]; exact (tot _ _).elim id id
    · intro p q
      exact (tot (lev a b) (lev c d)).imp (fun h => ⟨p.1,q.1,h⟩) (fun h => ⟨q.1,p.1,h⟩)
    · intro p q
      refine ⟨p.1,q.2.1,?_⟩
      have tr : ∀ x y z : Fin 5, cyc x y → cyc y z → ¬cyc x z →
          ∀ u : Fin 5, u.val ≥ 2 → x = u ∨ y = u ∨ z = u := by unfold cyc; decide
      apply Classical.byContradiction; intro fail
      have incl : List.finRange 6 ⊆ s := by
        intro v _
        rcases tr _ _ _ p.2.2 q.2.2 fail ⟨2+v.val/2,by omega⟩ (by simp) with t|t|t
        · rcases twin a b v p.1 t with rfl|rfl <;> assumption
        · rcases twin c d v q.1 t with rfl|rfl <;> assumption
        · rcases twin e f v q.2.1 t with rfl|rfl <;> assumption
      exact False.elim ((Nat.not_le_of_lt lt) ((List.nodup_finRange _).length_le_of_subset incl))
    · have tri : ∀ x y z : Fin 6, Pair six x y → Pair six x z → y ≠ z →
          Fork six x y z ∨ Fork six y x z ∨ Fork six z x y := by
        simp only [Pair,six,and_true]
        change ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → sixFork x y z ∨ sixFork y x z ∨ sixFork z x y
        decide
      exact tri a b c

open Classical
private def count {α : Type} (l : List α) (P : α → Prop) :=
  (l.filter fun x => decide (P x)).length
private theorem count_le {α : Type} (l : List α) (P : α → Prop) : count l P ≤ l.length :=
  List.length_filter_le .. 
private theorem cmono {α : Type} {P Q : α → Prop} (l : List α)
    (h : ∀ x, P x → Q x) : count l P ≤ count l Q := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    unfold count at *
    by_cases p : P a
    · simpa [p,h a p] using ih
    · by_cases q : Q a <;> simp [p,q] <;> omega
private theorem cstrict {α : Type} {P Q : α → Prop} (l : List α)
    (h : ∀ x, P x → Q x) {a} (ha : a ∈ l) (p : ¬P a) (q : Q a) : count l P < count l Q := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    have w := cmono l h
    rcases List.mem_cons.mp ha with e|e
    · subst b; simpa [count,p,q] using (Nat.lt_succ_of_le w)
    · have t := ih e
      unfold count at *
      by_cases u : P b
      · simpa [u,h b u] using t
      · by_cases v : Q b <;> simp [u,v] <;> omega

variable {r : Bool} {x y z : Word n} {i j : Fin n}
private theorem pick {α : Type} (l : List α) (P : α → Prop) (F : α → Nat) (r : Bool)
    (h : ∃ x ∈ l, P x) : ∃ x, P x ∧ ∀ y ∈ l, P y → ¬Before r (F y) (F x) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases w : ∃ x ∈ l, P x
    · obtain ⟨x,hx,k⟩ := ih w
      by_cases g : P a ∧ Before r (F a) (F x)
      · refine ⟨a,g.1,fun y hy py => ?_⟩
        rcases List.mem_cons.mp hy with e|e
        · subst y; simp [Before]
        · have t := k y e py; have u := g.2
          cases r <;> simp [Before] at * <;> omega
      · refine ⟨x,hx,fun y hy py => ?_⟩
        rcases List.mem_cons.mp hy with e|e
        · subst y; exact fun p => g ⟨py,p⟩
        · exact k _ e py
    · obtain ⟨x,hx,p⟩ := h
      have e : x = a := (List.mem_cons.mp hx).resolve_right fun m => w ⟨_,m,p⟩
      subst x; refine ⟨a,p,fun y hy py => ?_⟩
      have e := (List.mem_cons.mp hy).resolve_right fun m => w ⟨_,m,py⟩
      subst y; simp [Before]
private theorem diff (r : Bool) (ne : x ≠ y) : ∃ i, Split r x y i := by
  have d : ∃ j ∈ List.finRange n, x j ≠ y j := by
    apply byContradiction; intro h; exact ne (funext fun j =>
      byContradiction fun u => h ⟨_,List.mem_finRange j,u⟩)
  obtain ⟨i,h,p⟩ := pick _ _ Fin.val r d
  exact ⟨i,h,fun j g => byContradiction fun k => p _ (List.mem_finRange _) k g⟩
private theorem symS (h : Split r x y i) : Split r y x i :=
  ⟨Ne.symm h.1, fun k p => (h.2 k p).symm⟩
private theorem uniq (h : Split r x y i) (g : Split r x y j) : i = j := by
  have a : ¬Before r i.val j.val := fun p => h.1 (g.2 _ p)
  have b : ¬Before r j.val i.val := fun p => g.1 (h.2 _ p)
  cases r <;> simp [Before] at a b <;> omega
private theorem chain (h : Split r x y i) (g : Split r y z j)
    (p : Before r i.val j.val) : Split r x z i := by
  refine ⟨fun e => h.1 (e.trans (g.2 _ p).symm), fun k t => (h.2 k t).trans (g.2 k ?_)⟩
  cases r <;> simp [Before] at * <;> omega
private theorem relT {a b c d : (T n).V} (h : a.1 = b.1) (k : c.1 = d.1)
    (u : Split a.1 a.2 b.2 i) (v : Split c.1 c.2 d.2 j) :
    (T n).R a b c d ↔ i.val ≤ j.val := by
  refine ⟨?_, fun p => ⟨h,k,i,j,u,v,p⟩⟩
  rintro ⟨_,_,s,t,p,q,e⟩
  rw [uniq u p,uniq v q]; exact e
private theorem tdiff {a b : (T n).V} (p : Pair (T n) a b) : ∃ i, Split a.1 a.2 b.2 i :=
  diff _ fun h => p.1 (Prod.ext p.2 h)
private theorem tpair {a b : (T n).V} (h : a.1 = b.1) (u : Split a.1 a.2 b.2 i) :
    Pair (T n) a b := ⟨fun e => u.1 (by rw [e]),h⟩
private theorem tFork {a b c : (T n).V} (h : a.1 = b.1) (k : a.1 = c.1)
    (u : Split a.1 a.2 b.2 i) (v : Split a.1 a.2 c.2 i)
    (w : Split a.1 b.2 c.2 j) : Fork (T n) a b c := by
  have ne : i ≠ j := by
    rintro rfl
    have e := u.1; have f := v.1; have g := w.1
    exact (show ∀ l m n : Bool, l ≠ m → l ≠ n → m ≠ n → False by decide) _ _ _ e f g
  have lt : Before a.1 i.val j.val := by
    have t : ¬Before a.1 j.val i.val := fun l => w.1 ((u.2 _ l).symm.trans (v.2 _ l))
    cases e : a.1 <;> simp [Before,e] at * <;> omega
  have w' : Split b.1 b.2 c.2 j := h ▸ w
  refine ⟨(relT h k u v).2 (Nat.le_refl _),(relT k h v u).2 (Nat.le_refl _),?_⟩
  change if a.1 then ¬(T n).R b c a b else ¬(T n).R a b b c
  rw [relT (h.symm.trans k) h w' u,relT h (h.symm.trans k) u w']
  split <;> simp_all [Before]
theorem treeK (n : Nat) : K (T n) := by
  intro a b c d e f
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨h,k,i,j,p,q,_⟩; exact ⟨tpair h p,tpair k q⟩
  · intro p; obtain ⟨i,u⟩ := tdiff p
    have h : a.1 = b.1 := p.2
    exact ⟨h,h.symm,i,i,u,by rw [← h]; exact symS u,Nat.le_refl _⟩
  · intro p q; obtain ⟨i,u⟩ := tdiff p; obtain ⟨j,v⟩ := tdiff q
    exact (Nat.le_total i.val j.val).imp (relT p.2 q.2 u v).2 (relT q.2 p.2 v u).2
  · rintro ⟨h,k,i,j,u,v,l⟩ ⟨_,w,t,s,v',g,o⟩
    exact ⟨h,w,i,s,u,g,Nat.le_trans l ((uniq v v') ▸ o)⟩
  · intro p q ne
    have h : a.1 = b.1 := p.2; have k : a.1 = c.1 := q.2
    obtain ⟨i,u⟩ := tdiff p; obtain ⟨j,v⟩ := tdiff q
    obtain ⟨t,w⟩ := diff a.1 (show b.2 ≠ c.2 from fun eq => ne (Prod.ext (h.symm.trans k) eq))
    by_cases ij : i = j
    · subst j; exact .inl (tFork h k u v w)
    by_cases lt : Before a.1 i.val j.val
    · have r1 := symS u; have r2 := chain r1 v lt
      rw [h] at r1 r2 v
      exact .inr (.inl (tFork h.symm (h.symm.trans k) r1 r2 v))
    · have gt : Before a.1 j.val i.val := by cases s : a.1 <;> simp [Before,s] at * <;> omega
      have r1 := symS v; have r2 := chain r1 u gt
      rw [k] at r1 r2 u
      exact .inr (.inr (tFork k.symm (k.symm.trans h) r1 r2 u))

private theorem ps {a b : A.V} (p : Pair A a b) : Pair A b a := ⟨Ne.symm p.1,p.2.symm⟩
private theorem swap {L : A.V → A.V → Nat} (k : K A) (l : Labels A n L)
    {a b} (p : Pair A a b) : L a b = L b a :=
  Nat.le_antisymm (((l.2 ..).mp ((k a b a b a b).2.1 p)).2.2)
    (((l.2 ..).mp ((k b a a b a b).2.1 (ps p))).2.2)
private theorem forkNum {L : A.V → A.V → Nat} (l : Labels A n L)
    {a b c} (hr : A.red a = r) (ne : b ≠ c) (f : Fork A a b c) :
    L a b = L a c ∧ Before r (L a b) (L b c) := by
  have h := (l.2 ..).mp f.1; have g := (l.2 ..).mp f.2.1
  have p : Pair A b c := ⟨ne, h.1.2.symm.trans h.2.1.2⟩
  have t := f.2.2
  refine ⟨Nat.le_antisymm h.2.2 g.2.2,?_⟩
  rw [hr] at t
  cases r <;> simp [Before,l.2,p,h.1] at * <;> omega
private def flip (x : Word n) (i : Fin n) : Word n := fun j => if j = i then !x j else x j
private theorem flipped (x : Word n) (r : Bool) (i : Fin n) : Split r (flip x i) x i := by
  refine ⟨by simp [flip],fun j p => ?_⟩
  have ne : j ≠ i := by rintro rfl; simp [Before] at p
  simp [flip,ne]
private theorem newWord (k : K A) {L : A.V → A.V → Nat} (l : Labels A n L)
    {s : A.V → Prop} {f : A.V → Word n} (fit : Fits A L f s) (v : A.V) :
    ∃ w : Word n, ∀ b, s b → Pair A v b → ∃ i : Fin n,
      i.val = L v b ∧ Split (A.red v) w (f b) i := by
  by_cases ex : ∃ a ∈ A.all, s a ∧ Pair A v a
  · obtain ⟨a,⟨sa,pa⟩,best⟩ := pick _ _ (L v) (!A.red v) ex
    let i : Fin n := ⟨L v a,l.1 v a pa⟩
    have u := flipped (f a) (A.red v) i
    refine ⟨flip (f a) i,fun b sb pb => ?_⟩
    by_cases e : a = b
    · subst b; exact ⟨i,rfl,u⟩
    have ab : Pair A a b := ⟨e,pa.2.symm.trans pb.2⟩
    obtain ⟨j,hj,w⟩ := fit a b sa sb ab
    rw [← pa.2] at w
    have top := best b (A.cover b) ⟨sb,pb⟩
    have hi : i.val = L v a := rfl
    rcases (k v a b v v v).2.2.2.2 pa pb e with t|t|t
    · have g := forkNum l rfl e t
      exact ⟨i,hi.trans g.1,chain u w (by rw [hi,hj]; exact g.2)⟩
    · have g := forkNum l pa.2.symm pb.1 t
      rw [swap k l (ps pa)] at g
      cases c : A.red v <;> simp [c,Before] at top g <;> omega
    · have g := forkNum l pb.2.symm pa.1 t
      rw [swap k l (ps pb),swap k l (ps ab)] at g
      exact ⟨j,hj.trans g.1.symm,symS (chain (symS w) (symS u) (by rw [hi,hj,← g.1]; exact g.2))⟩
  · exact ⟨fun _ => false,fun b sb p => (ex ⟨b,A.cover b,sb,p⟩).elim⟩

private theorem grow (k : K A) {L : A.V → A.V → Nat} (l : Labels A n L) (ls : List A.V)
    {s : A.V → Prop} {f : A.V → Word n} (fit : Fits A L f s) :
    ∃ g : A.V → Word n, Fits A L g (fun a => s a ∨ a ∈ ls) ∧ ∀ a, s a → g a = f a := by
  induction ls with
  | nil => exact ⟨f,by simpa using fit,fun _ _ => rfl⟩
  | cons v ls ih =>
    obtain ⟨g,h,e⟩ := ih
    by_cases p : s v ∨ v ∈ ls
    · refine ⟨g,?_,e⟩
      have t : ∀ a, (s a ∨ a ∈ v::ls) → (s a ∨ a ∈ ls) := by
        intro a u; simp at u; rcases u with t|rfl|t; exact .inl t; exact p; exact .inr t
      exact fun a b u w => h a b (t _ u) (t _ w)
    obtain ⟨w,hw⟩ := newWord k l h v
    refine ⟨fun a => if a = v then w else g a,?_,fun a ha =>
      (ite_eq_right (show a ≠ v by rintro rfl; exact p (.inl ha))).trans (e a ha)⟩
    have old : ∀ a, (s a ∨ a ∈ v::ls) → a ≠ v → s a ∨ a ∈ ls := by
      intro a ha na; simpa [na] using ha
    intro a b sa sb ab
    by_cases av : a = v
    · subst a; simpa [Ne.symm ab.1] using hw b (old _ sb (Ne.symm ab.1)) ab
    by_cases bv : b = v
    · subst b
      obtain ⟨i,t,u⟩ := hw a (old _ sa av) (ps ab)
      rw [swap k l (ps ab)] at t
      rw [← ab.2] at u
      exact ⟨i,t,by simpa [av] using symS u⟩
    simpa [av,bv] using h a b (old _ sa av) (old _ sb bv) ab
private theorem realize {L : A.V → A.V → Nat} (l : Labels A n L)
    {f : A.V → Word n} (h : Fits A L f (fun _ => True)) :
    ∃ e : Emb A (T n), ∀ x, e x = (A.red x, f x) := by
  let u : A.V → (T n).V := fun a => (A.red a,f a)
  have inj : ∀ ⦃a b⦄, u a = u b → a = b := by
    intro a b e; apply byContradiction; intro ne
    obtain ⟨i,_,w⟩ := h a b trivial trivial ⟨ne,congrArg Prod.fst e⟩
    exact w.1 (congrFun (congrArg Prod.snd e) i)
  refine ⟨⟨u,inj,fun a => rfl,?_⟩,fun a => rfl⟩
  intro a b c d
  rw [l.2]
  constructor
  · rintro ⟨ca,cb,i,j,x,y,lt⟩
    have p : Pair A a b := ⟨fun t => x.1 (by rw [t]),ca⟩
    have q : Pair A c d := ⟨fun t => y.1 (by rw [t]),cb⟩
    obtain ⟨s,es,v⟩ := h a b trivial trivial p
    obtain ⟨t,et,w⟩ := h c d trivial trivial q
    rw [uniq x v,uniq y w,es,et] at lt
    exact ⟨p,q,lt⟩
  · rintro ⟨p,q,lt⟩
    obtain ⟨i,ei,x⟩ := h a b trivial trivial p
    obtain ⟨j,ej,y⟩ := h c d trivial trivial q
    exact ⟨p.2,q.2,i,j,x,y,by omega⟩
theorem lemma3 (k : K A) {L : A.V → A.V → Nat} (l : Labels A n L)
    {s : A.V → Prop} {f : A.V → Word n} (h : Fits A L f s) :
    ∃ e : Emb A (T n), (∀ x, s x → (e x).2 = f x) ∧
      Fits A L (fun a => (e a).2) (fun _ => True) := by
  obtain ⟨g,t,w⟩ := grow k l A.all h
  have u : Fits A L g (fun _ => True) := fun a b _ _ => t a b (.inr (A.cover _)) (.inr (A.cover _))
  obtain ⟨e,p⟩ := realize l u
  exact ⟨e,fun a h => by rw [p]; exact w a h,by simpa only [p] using u⟩

private def pairs (A : Obj) := A.all.flatMap (fun a => A.all.map (Prod.mk a))
private def down (A : Obj) (x y : A.V) (p : A.V × A.V) := A.R p.1 p.2 x y
private def extra (f : Emb A B) (g : Emb A C) (x y : B.V) (p : C.V × C.V) :=
  ∃ a b, B.R (f a) (f b) x y ∧ C.R p.1 p.2 (g a) (g b)
private def merge (f : Emb A B) (g : Emb A C) (x y : B.V) :=
  count (pairs B) (down B x y) + count (pairs C) (extra f g x y)
private theorem mergeLabels (k : K B) (f : Emb A B) (g : Emb A C)
    (hn : (pairs B).length + (pairs C).length < n) : Labels B n (merge f g) := by
  refine ⟨fun x y _ => Nat.lt_of_le_of_lt (Nat.add_le_add (count_le ..) (count_le ..)) hn,?_⟩
  have mono : ∀ {a b c d}, B.R a b c d → ∀ p, down B a b p → down B c d p :=
    fun {_ _ _ _} h _ v => (k ..).2.2.2.1 v h
  have more : ∀ {a b c d}, B.R a b c d → ∀ p, extra f g a b p → extra f g c d p := by
    rintro a b c d h p ⟨x,y,t,w⟩; exact ⟨x,y,(k ..).2.2.2.1 t h,w⟩
  intro x y z w
  constructor
  · intro h
    have t := (k x y z w x y).1 h
    exact ⟨t.1,t.2,Nat.add_le_add (cmono _ (mono h)) (cmono _ (more h))⟩
  · rintro ⟨p,q,h⟩
    apply byContradiction; intro u
    have v := ((k x y z w x y).2.2.1 p q).resolve_left u
    have hxy : (x,y) ∈ pairs B := List.mem_flatMap.mpr
      ⟨x,B.cover x,List.mem_map.mpr ⟨y,B.cover y,rfl⟩⟩
    have refl := ((k x y x y x y).2.2.1 p p).elim id id
    have lt := cstrict _ (mono v) hxy u refl
    have le := cmono (pairs C) (more v)
    unfold merge at h; omega
private theorem same (b : K B) (c : K C) (f : Emb A B) (g : Emb A C)
    (x y : A.V) (p : Pair A x y) : merge f g (f x) (f y) = merge g f (g x) (g y) := by
  have eq : ∀ {D E : Obj}, K E → (u : Emb A D) → (v : Emb A E) →
      extra u v (u x) (u y) = down E (v x) (v y) := by
    intro D E k u v
    funext z; apply propext; constructor
    · rintro ⟨a,b,t,w⟩
      exact (k ..).2.2.2.1 w ((v.rel ..).mpr ((u.rel ..).mp t))
    · intro w
      have h := ((k z.1 z.2 (v x) (v y) z.1 z.1).1 w).2
      have r := ((k (v x) (v y) (v x) (v y) (v x) (v y)).2.2.1 h h).elim id id
      exact ⟨x,y,(u.rel ..).mpr ((v.rel ..).mp r),w⟩
  unfold merge; rw [eq c,eq b,Nat.add_comm]
private theorem embed (k : K A) : ∃ n, Nonempty (Emb A (T n)) := by
  let d : Emb A A := ⟨id,fun _ _ h => h,fun _ => rfl,fun _ _ _ _ => Iff.rfl⟩
  have l := mergeLabels k d d (Nat.lt_succ_self _)
  obtain ⟨e,_⟩ := lemma3 k l (s := fun _ => False) (f := fun _ _ => false)
    (fun _ _ h => h.elim)
  exact ⟨_,⟨e⟩⟩
private def pad (r mark : Bool) (x : Word n) : Word (n+2) :=
  fun i => if h : 0 < i.val ∧ i.val ≤ n then x ⟨i.val-1,by omega⟩
    else if r then mark && decide (i.val = n+1) else mark && decide (i.val = 0)
private theorem padSplit (u : Split r x y i) (a b : Bool) :
    Split r (pad r a x) (pad r b y) (⟨i.val+1,by omega⟩ : Fin (n+2)) := by
  constructor
  · simpa [pad,show i.val+1 ≤ n by omega] using u.1
  · intro j h
    simp only [pad]; split
    · apply u.2; cases r <;> simp [Before] at * <;> omega
    · cases r <;> simp [Before] at h
      · have t : j.val ≠ 0 := by omega
        simp [t]
      · have t : j.val ≠ n+1 := by omega
        simp [t]
private theorem tagged {L : A.V → A.V → Nat} (l : Labels A n L)
    (e : Emb A (T n)) (fit : Fits A L (fun a => (e a).2) (fun _ => True)) (p : A.V → Bool) :
    ∃ u : Emb A (T (n+2)), ∀ a, u a = (A.red a,pad (A.red a) (p a) (e a).2) := by
  have l' : Labels A (n+2) (fun x y => L x y + 1) :=
    ⟨fun x y h => by have := l.1 x y h; dsimp; omega,fun x y z w => by simp [l.2]⟩
  apply realize l'
  intro x y _ _ h
  obtain ⟨i,hi,t⟩ := fit x y trivial trivial h
  exact ⟨⟨i.val+1,by omega⟩,by simpa using hi,by dsimp only; rw [← h.2]; exact padSplit t _ _⟩
theorem proposition4 : Strong := by
  intro A B C a b c f g
  have lb := mergeLabels b f g (Nat.lt_succ_self _)
  have lc := mergeLabels c g f (Nat.lt_succ_of_le (Nat.le_of_eq (Nat.add_comm ..)))
  obtain ⟨e,_,fit⟩ := lemma3 b lb (s := fun _ => False) (f := fun _ _ => false) (fun _ _ h => h.elim)
  let S := fun y => ∃ x, g x = y
  let w := fun y => if h : S y then (e (f h.choose)).2 else fun _ => false
  have ew : ∀ x, w (g x) = (e (f x)).2 := by
    intro x; have h : S (g x) := ⟨x,rfl⟩
    unfold w; simp only [h, dite_true]; rw [g.inj h.choose_spec]
  have init : Fits C (merge g f) w S := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ p
    have q : Pair A x y := ⟨fun h => p.1 (congrArg g.toFun h),by simpa [g.col] using p.2⟩
    have r : Pair B (f x) (f y) := ⟨fun h => q.1 (f.inj h),by rw [f.col,f.col,q.2]⟩
    rw [← same b c f g x y q,ew,ew,g.col,← f.col]
    exact fit _ _ trivial trivial r
  obtain ⟨e',he',fit'⟩ := lemma3 c lc init
  obtain ⟨u,hu⟩ := tagged lb e fit (fun _ => false)
  obtain ⟨v,hv⟩ := tagged lc e' fit' (fun x => decide (¬S x))
  have agree : ∀ x, u (f x) = v (g x) := by
    intro x; have h : S (g x) := ⟨x,rfl⟩
    rw [hu,hv,he' _ h,ew,f.col,g.col]; simp [h]; rfl
  refine ⟨_,treeK _,u,v,agree,?_⟩
  intro x y eq
  by_cases h : S y
  · obtain ⟨z,rfl⟩ := h; exact ⟨z,u.inj ((agree z).trans eq.symm),rfl⟩
  rw [hu,hv] at eq
  have col := congrArg Prod.fst eq
  change B.red x = C.red y at col
  have t := congrArg Prod.snd eq
  let d := (pairs B).length + (pairs C).length + 1
  cases p : C.red y
  · have := congrFun t (⟨0,by omega⟩ : Fin (d+2))
    simp [pad,col,p,h] at this
  · have := congrFun t (⟨d+1,by omega⟩ : Fin (d+2))
    simp [pad,col,p,h,d,Nat.not_succ_le_self] at this

/- The single-coordinate rectangle identity. -/
private def Tail (k : Nat) (x y : Word n) := ∀ j : Fin n, k ≤ j.val → x j = y j
private def Hit (m : Nat) (f : Emb (T n) (T N)) (k : Nat) (x : Word n) (t : Nat) :=
  ∃ y, Tail k x y ∧ colour m (f (true,x)).2 (f (false,y)).2 = t
private def size (m : Nat) (f : Emb (T n) (T N)) (k : Nat) (x : Word n) :=
  count (List.range m) (Hit m f k x)
private theorem rect {u w v z : Word N} {s : Fin N} (a : Split true u w s) (b : Split false v z s) :
    (if u s = z s then score u z + score w v = score u v + score w z + 1
     else score u v + score w z = score u z + score w v + 1) := by
  let d := fun (x y : Word N) (i : Fin N) => (x i && y i).toNat
  have sum : ∀ (x y p q : Word N), score x y + score p q =
      ((List.finRange N).map (fun i => d x y i + d p q i)).sum := by
    intro x y p q; unfold score
    generalize List.finRange N = l; induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.sum_cons]; unfold d at *; omega
  have one : ∀ (l : List (Fin N)), l.Nodup →
      (l.map (fun i => if i = s then 1 else 0)).sum = if s ∈ l then 1 else 0 := by
    intro l; induction l with
    | nil => simp
    | cons i l ih =>
      intro nd; obtain ⟨p,q⟩ := List.nodup_cons.mp nd
      by_cases e : i = s
      · subst i; simp [ih q,p]
      · simp [ih q,e,Ne.symm e]
  have add : ∀ (p : Fin N → Nat), ((List.finRange N).map (fun i => p i + if i = s then 1 else 0)).sum =
      ((List.finRange N).map p).sum + 1 := by
    intro p
    have h := one _ (List.nodup_finRange N)
    rw [ite_eq_left (List.mem_finRange _)] at h
    generalize List.finRange N = l at *
    suffices ∀ k : List (Fin N), (k.map (fun i => p i + if i = s then 1 else 0)).sum =
        (k.map p).sum + (k.map (fun i => if i = s then 1 else 0)).sum by rw [this,h]
    intro k; induction k <;> simp_all only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] <;> omega
  have atS : if u s = z s then d u z s + d w v s = d u v s + d w z s + 1
      else d u v s + d w z s = d u z s + d w v s + 1 := by
    exact (show ∀ i j k l : Bool, i ≠ j → k ≠ l →
      if i = l then (i && l).toNat + (j && k).toNat = (i && k).toNat + (j && l).toNat + 1
      else (i && k).toNat + (j && l).toNat = (i && l).toNat + (j && k).toNat + 1 by decide)
        _ _ _ _ a.1 b.1
  have off : ∀ i, i ≠ s → d u z i + d w v i = d u v i + d w z i := by
    intro i h; unfold d
    by_cases e : i.val < s.val
    · rw [a.2 i e,Nat.add_comm]
    · rw [b.2 i (show s.val < i.val by omega)]
  split <;> rename_i h <;> simp only [h,↓reduceIte] at atS <;>
    rw [sum,sum,← add] <;> apply congrArg List.sum <;> apply List.map_congr_left <;>
    intro i _ <;> by_cases e : i = s
  · simpa [e] using atS
  · simpa [e] using off i e
  · simpa [e] using atS
  · simpa [e] using (off i e).symm
private theorem cyclic (hm : m ≥ 2) (P : Nat → Prop)
    (h : ∀ x, x < m → P x → P ((x+1)%m)) (a b : Nat) (ha : a < m) (pa : P a) (hb : b < m) : P b := by
  have aux : ∀ t, P ((a+t)%m) := by
    intro t; induction t with
    | zero => simpa [Nat.mod_eq_of_lt ha]
    | succ t ih =>
      have u := h _ (Nat.mod_lt _ (by omega)) ih
      rw [Nat.mod_add_mod] at u; exact u
  have u := aux (m-a+b)
  rw [show a+(m-a+b) = b+1*m by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb] at u
  exact u
private theorem transfer {a b c d : Nat} (eq : c%m = d%m) (h : a + d = b + c + 1) :
    a%m = (b%m+1)%m := by
  have aux : (a + d)%m = (b + 1 + d)%m := by
    rw [h,show b+c+1 = b+1+c by omega,Nat.add_mod (b+1) c,eq,← Nat.add_mod]
  by_cases zero : m = 0
  · subst m; simp at eq ⊢; omega
  have cancel : ((a+d)%m + (m-d%m))%m = a%m := by
    have u := Nat.mod_lt d (show 0 < m by omega)
    rw [Nat.add_mod a d,Nat.mod_add_mod,show a%m+d%m+(m-d%m) = a%m+1*m by omega,
        Nat.add_mul_mod_self_right,Nat.mod_mod]
  have t := cancel.symm
  have p := Nat.mod_lt d (show 0 < m by omega)
  rw [aux,Nat.add_mod (b+1) d,Nat.mod_add_mod,show (b+1)%m+d%m+(m-d%m) = (b+1)%m+1*m by omega,
    Nat.add_mul_mod_self_right,Nat.mod_mod] at t
  rwa [Nat.mod_add_mod]

private theorem moreHit {f : Emb (T n) (T N)} {k t : Nat} (h : Hit m f k x t) :
    Hit m f (k+1) x t := by
  obtain ⟨y,p,q⟩ := h
  exact ⟨y,fun j l => p j (by omega),q⟩
private theorem stay (f : Emb (T n) (T N)) (hm : m ≥ 2) (x : Word n) (k : Nat)
    (h : ¬size m f k x < size m f (k+1) x) {t : Nat} (ht : Hit m f (k+1) x t) : Hit m f k x t := by
  apply byContradiction; intro hn
  have lt : t < m := by
    obtain ⟨y,_,rfl⟩ := ht; exact Nat.mod_lt _ (by omega)
  exact h (cstrict _ (fun _ => moreHit) (List.mem_range.mpr lt) hn ht)
private theorem pairGain (f : Emb (T n) (T N)) (hm : m ≥ 2) (x w : Word n) (i : Fin n)
    (red : Split true x w i) (blue : Split false x w i)
    (miss : ∃ t, t < m ∧ ¬Hit m f i.val x t) :
    size m f i.val x < size m f (i.val+1) x ∨ size m f i.val w < size m f (i.val+1) w := by
  let u := (f (true,x)).2
  let v := (f (true,w)).2
  let b := fun y => (f (false,y)).2
  have rv : Pair (T N) (f (true,x)) (f (true,w)) :=
    ⟨fun e => red.1 (congrFun (congrArg Prod.snd (f.inj e)) i),
      (f.col (true,x)).trans (f.col (true,w)).symm⟩
  obtain ⟨s,sp⟩ := tdiff rv
  have r : Split true u v s := by
    have c : (f (true,x)).1 = true := f.col _
    rwa [c] at sp
  have both : ∀ y z, Tail i.val x y → Tail i.val w z → Split false (b y) (b z) s := by
    intro y z hy hz
    have t : Split false y z i := by
      refine ⟨by rw [← hy i (Nat.le_refl _),← hz i (Nat.le_refl _)]; exact blue.1,?_⟩
      intro j l; change i.val < j.val at l
      rw [← hy j (by omega),← hz j (by omega)]; exact blue.2 j l
    have h : (T n).R (true,x) (true,w) (false,y) (false,z) :=
      ⟨rfl,rfl,i,i,red,t,Nat.le_refl _⟩
    have h' : (T n).R (false,y) (false,z) (true,x) (true,w) :=
      ⟨rfl,rfl,i,i,t,red,Nat.le_refl _⟩
    obtain ⟨_,_,l,k,p,q,le⟩ := (f.rel ..).mpr h
    obtain ⟨_,_,j,o,p',q',le'⟩ := (f.rel ..).mpr h'
    have eq : k = s := by have := uniq p sp; have := uniq q p'; have := uniq q' sp; omega
    have c : (f (false,y)).1 = false := f.col _
    rw [c,eq] at q; exact q
  have cross : ∀ a b, Tail i.val a b → ∀ c : Word n, Split false c a i → Tail (i.val+1) c b :=
    fun a b h c p j e => (p.2 j (show i.val < j.val by omega)).trans (h j (by omega))
  apply byContradiction; intro hn
  obtain ⟨t,lt,ht⟩ := miss
  let P := Hit m f i.val x
  have base : P (colour m u (b x)) := ⟨x,fun _ _ => rfl,rfl⟩
  have bound : colour m u (b x) < m := Nat.mod_lt _ (by omega)
  have step : ∀ a, P a → ∃ d, d < m ∧ P d ∧
      (if u s = b w s then d = (a+1)%m else a = (d+1)%m) := by
    rintro _ ⟨y,hy,rfl⟩
    have w1 : Hit m f (i.val+1) w (colour m v (b y)) :=
      ⟨y,cross _ _ hy w (symS blue),rfl⟩
    obtain ⟨z,hz,eq⟩ := stay f hm w _ (fun h => hn (.inr h)) w1
    have x1 : Hit m f (i.val+1) x (colour m u (b z)) :=
      ⟨z,cross _ _ hz x blue,rfl⟩
    refine ⟨_,Nat.mod_lt _ (by omega),stay f hm x _ (fun h => hn (.inl h)) x1,?_⟩
    have e := both y z hy hz
    have ew := both y w hy (fun _ _ => rfl)
    have wze : b w s = b z s :=
      (show ∀ i j k : Bool, i ≠ j → i ≠ k → k = j by decide) _ _ _ e.1 ew.1
    have a := rect r e
    rw [wze]; split <;> rename_i p <;> simp only [p,↓reduceIte] at a
    · exact transfer eq a
    · exact transfer eq.symm a
  by_cases p : u s = b w s
  · apply ht; apply cyclic hm P _ _ _ bound base lt
    intro a _ ha; obtain ⟨d,_,hd,eq⟩ := step a ha
    rw [ite_eq_left p] at eq; exact eq ▸ hd
  · have aux : ∀ a, a < m → ¬P a → ¬P ((a+1)%m) := by
      intro a ha no yes
      obtain ⟨d,hd,pd,eq⟩ := step _ yes
      rw [ite_eq_right p] at eq
      have ed : a = d := by
        by_cases a1 : a+1 < m <;> by_cases d1 : d+1 < m
        all_goals
          try rw [Nat.mod_eq_of_lt a1] at eq
          try rw [Nat.mod_eq_of_lt d1] at eq
          try rw [show a+1=m by omega,Nat.mod_self] at eq
          try rw [show d+1=m by omega,Nat.mod_self] at eq
          omega
      exact no (ed ▸ pd)
    exact cyclic hm (fun a => ¬P a) aux t _ lt ht bound base

private def total (F : Word n → Nat) := ((words n).map F).sum
private theorem invFlip (F : Word n → Nat) (i : Fin n) :
    total (fun x => F (flip x i)) = total F := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have step (G : Word (n+1) → Nat) :
        total G = total (fun x => G (cons false x)) + total (fun x => G (cons true x)) := by
      simp [total,words,List.sum_append,Function.comp_def]
    rw [step,step F]
    cases i using Fin.cases with
    | zero =>
      have e (b : Bool) (x : Word n) : flip (cons b x) 0 = cons (!b) x := by
        funext j; cases j using Fin.cases <;> simp [flip,cons,Fin.ext_iff]
      simp only [e]; exact Nat.add_comm _ _
    | succ i =>
      have e (b : Bool) (x : Word n) : flip (cons b x) i.succ = cons b (flip x i) := by
        funext j; cases j using Fin.cases <;> simp [flip,cons,Fin.ext_iff]
      simp only [e]
      exact congr (congrArg Nat.add (ih (fun x => F (cons false x)) i)) (ih (fun x => F (cons true x)) i)
private theorem totalStep (F G : Word n → Nat) (i : Fin n)
    (h : ∀ x, F x + F (flip x i) + 1 ≤ G x + G (flip x i)) :
    2 * total F + (words n).length ≤ 2 * total G := by
  have aux (l : List (Word n)) :
      (l.map F).sum + (l.map (fun x => F (flip x i))).sum + l.length ≤
      (l.map G).sum + (l.map (fun x => G (flip x i))).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; have := h a; omega
  have w := aux (words n)
  have a := invFlip F i; have b := invFlip G i
  unfold total at *; omega
theorem proposition5 (hm : m ≥ 2) (hn : 2*m-3 ≤ n) (f : Emb (T n) (T N)) :
    RowFull m f := by
  apply byContradiction; intro fail
  have miss (k : Nat) (x : Word n) : ∃ t, t < m ∧ ¬Hit m f k x t := by
    apply byContradiction; intro h; apply fail; refine ⟨x,fun t lt => ?_⟩
    obtain ⟨y,_,e⟩ := byContradiction (p := Hit m f k x t) fun u => h ⟨t,lt,u⟩
    exact ⟨y,e⟩
  have mono (k : Nat) (x : Word n) : size m f k x ≤ size m f (k+1) x :=
    cmono _ fun _ => moreHit
  have gain (i : Fin n) : 2 * total (size m f i.val) + (words n).length ≤
      2 * total (size m f (i.val+1)) := by
    apply totalStep _ _ i
    intro x
    have h := pairGain f hm x (flip x i) i (symS (flipped ..)) (symS (flipped ..)) (miss i.val x)
    have l := mono i.val x; have r := mono i.val (flip x i); omega
  have bounds (l : List (Word n)) : l.length ≤ (l.map (size m f 0)).sum ∧
      (l.map (size m f n)).sum + l.length ≤ m*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have h : 0 < size m f 0 a := by
        let t := colour m (f (true,a)).2 (f (false,a)).2
        have p : Hit m f 0 a t := ⟨a,fun _ _ => rfl,rfl⟩
        exact List.length_pos_of_mem (List.mem_filter.mpr
          ⟨List.mem_range.mpr (show t < m from Nat.mod_lt _ (by omega)),decide_eq_true p⟩)
      obtain ⟨t,ht,e⟩ := miss n a
      have u : size m f n a < m := by
        have r := List.length_filter_lt_length_iff_exists.mpr
          (show ∃ x ∈ List.range m, ¬decide (Hit m f n a x) = true from
            ⟨t,List.mem_range.mpr ht,fun z => e (of_decide_eq_true z)⟩)
        rw [List.length_range] at r; exact r
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]; omega
  have steps (k : Nat) (hk : k ≤ n) :
      2 * total (size m f 0) + k*(words n).length ≤ 2 * total (size m f k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := ih (by omega)
      have w := gain ⟨k,hk⟩
      simp only [Nat.succ_mul] at *; omega
  have h := steps n (Nat.le_refl _)
  have b := bounds (words n)
  have l := List.length_pos_of_mem (memWords (n := n) (fun _ => false))
  have u := Nat.mul_lt_mul_of_pos_right (show 2*m < n+4 by omega) l
  rw [Nat.add_mul,Nat.mul_assoc] at u
  unfold total at h; omega

def pickPair (x y : Word n) : Emb (T 0) (T n) where
  toFun a := (a.1, if a.1 then x else y)
  inj := by intro a b e; have u : a.1 = b.1 := congrArg (fun p : Bool × Word n => p.1) e; exact Prod.ext u (funext fun i => Fin.elim0 i)
  col _ := rfl
  rel := by
    intro a b c d; constructor
    · rintro ⟨h,_,i,_,p,_⟩; change a.1 = b.1 at h; exact (p.1 (by simp [h])).elim
    · rintro ⟨_,_,i,_⟩; exact Fin.elim0 i
theorem infiniteDegree : DegreeInfinite := by
  intro m hm C k
  obtain ⟨N,⟨g⟩⟩ := embed k
  let a : (T 0).V := (true,fun _ => false)
  let b : (T 0).V := (false,fun _ => false)
  refine ⟨fun e => ⟨colour m (g (e a)).2 (g (e b)).2,Nat.mod_lt _ (by omega)⟩,fun f t => ?_⟩
  obtain ⟨x,h⟩ := proposition5 hm (Nat.le_refl _) (comp g f)
  obtain ⟨y,eq⟩ := h t.val t.isLt
  exact ⟨pickPair x y,Fin.ext eq⟩
theorem mainTheorem : (∀ A : Obj, K A ↔ ∀ s : List A.V, s.length ≤ 6 → Good A s) ∧
    Strong ∧ (∀ n, K (T n)) ∧ (T 0).all.length = 2 ∧ DegreeInfinite :=
  ⟨observation2,proposition4,treeK,rfl,infiniteDegree⟩

/- Sharpness. Insert one new coordinate in front of each consecutive pair. -/
private theorem decomp (x : Word (n+1)) :
    x = cons (x 0) (fun i => x i.succ) := by
  funext j; cases j using Fin.cases <;> simp [cons]
private theorem scoreCons (a b : Bool) (x y : Word n) :
    score (cons a x) (cons b y) = (a && b).toNat + score x y := by
  simp [score,List.finRange_succ,cons,Function.comp_def]
private theorem headS {a b : Bool} {u v : Word n} :
    Split r (cons a u) (cons b v) 0 ↔ a ≠ b ∧ (r = false → u = v) := by
  constructor
  · intro h; refine ⟨h.1,?_⟩; rintro rfl
    funext j; simpa [cons] using h.2 j.succ (by simp [Before])
  · rintro ⟨h,k⟩; refine ⟨h,?_⟩; intro j p
    cases j using Fin.cases with
    | zero => simp [Before] at p
    | succ j => cases r <;> simp [Before,cons] at * <;> simp [k]
private theorem tailS {a b : Bool} {u v : Word n} :
    Split r (cons a u) (cons b v) i.succ ↔ Split r u v i ∧ (r = true → a = b) := by
  constructor
  · intro h; refine ⟨⟨h.1,?_⟩,?_⟩
    · intro j p; exact h.2 j.succ (by cases r <;> simp [Before] at * <;> omega)
    · rintro rfl; exact h.2 0 (by simp [Before])
  · rintro ⟨h,k⟩; refine ⟨h.1,?_⟩; intro j p
    cases j using Fin.cases with
    | zero => cases r <;> simp [Before,cons] at * <;> assumption
    | succ j => exact h.2 j (by cases r <;> simp [Before] at * <;> omega)
private def Narrow (n k : Nat) := ∃ N : Nat, ∃ (F : Bool → Word n → Word N) (h : Fin n → Fin N),
  (∀ i j, (h i).val ≤ (h j).val ↔ i.val ≤ j.val) ∧
  (∀ r x y i, Split r x y i → Split r (F r x) (F r y) (h i)) ∧
  ∀ x, ∃ a : Nat, ∀ y, ∃ t ≤ k, score (F true x) (F false y) = a+t
private def block (F : Bool → Word n → Word N) (r : Bool) (x : Word (n+2)) : Word (N+3) :=
  cons (if r then true else !(x 0 && x (Fin.succ 0)))
    (cons (x 0) (cons (x (Fin.succ 0)) (F r (fun j => x j.succ.succ))))
private theorem nextBlock {k} (w : Narrow n k) : Narrow (n+2) (k+1) := by
  obtain ⟨N,F,h,inc,sp,rng⟩ := w
  let j : Fin (n+2) → Fin (N+3) :=
    Fin.cases (Fin.succ 0) (Fin.cases (Fin.succ (Fin.succ 0)) fun i => (h i).succ.succ.succ)
  refine ⟨_,block F,j,?_,?_,?_⟩
  · intro a b
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with
      | zero => simp
      | succ b => cases b using Fin.cases <;> simp only [j,Fin.cases_succ,Fin.cases_zero] <;> simp
    | succ a =>
      cases a using Fin.cases <;> cases b using Fin.cases with
      | zero => simp only [j,Fin.cases_succ,Fin.cases_zero] <;> simp
      | succ b => cases b using Fin.cases <;> simp only [j,Fin.cases_succ,Fin.cases_zero] <;> simp [inc]
  · intro r x y i
    rw [decomp x,decomp y]
    generalize x 0 = a; generalize y 0 = b
    generalize (fun i : Fin (n+1) => x i.succ) = u; generalize (fun i : Fin (n+1) => y i.succ) = v
    rw [decomp u,decomp v]
    cases i using Fin.cases with
    | zero =>
      simp only [j,Fin.cases_zero,block,tailS,headS]
      intro p; exact ⟨⟨p.1,fun t => by have eq : u = v := (decomp u).trans ((p.2 t).trans (decomp v).symm); rw [eq]; rfl⟩,by rintro rfl; rfl⟩
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        simp only [j,Fin.cases_zero,Fin.cases_succ,block,tailS,headS]
        intro p; refine ⟨⟨⟨p.1.1,fun t => congrArg (F r) (p.1.2 t)⟩,p.2⟩,?_⟩
        rintro rfl; rfl
      | succ i =>
        simp only [j,Fin.cases_zero,Fin.cases_succ,block,tailS]
        intro p; exact ⟨⟨⟨sp _ _ _ _ p.1.1,p.1.2⟩,p.2⟩,by rintro rfl; rfl⟩
  · intro x
    obtain ⟨a,ha⟩ := rng (fun i => x i.succ.succ)
    refine ⟨(x 0 || x (Fin.succ 0)).toNat + a,fun y => ?_⟩
    obtain ⟨t,lt,eq⟩ := ha (fun i => y i.succ.succ)
    have bit : ∀ x z y w : Bool, ∃ b : Bool,
        (!(y && w)).toNat + ((x && y).toNat + (z && w).toNat) = (x || z).toNat + b.toNat := by decide
    obtain ⟨b,hb⟩ := bit (x 0) (x (Fin.succ 0)) (y 0) (y (Fin.succ 0))
    refine ⟨b.toNat+t,by cases b <;> simp <;> omega,?_⟩
    simp only [block,scoreCons,eq,↓reduceIte,Bool.true_and,Bool.false_eq_true]
    omega

private theorem truncate {k} (h : Narrow (n+1) k) : Narrow n k := by
  obtain ⟨N,F,j,p,s,w⟩ := h
  exact ⟨N,fun r x => F r (cons false x),fun i => j i.succ,
    fun i l => by simpa using p i.succ l.succ,
    fun r x y i u => s _ _ _ _ (tailS.mpr ⟨u,fun _ => rfl⟩),fun x => by
      obtain ⟨a,e⟩ := w (cons false x); exact ⟨a,fun y => e (cons false y)⟩⟩
private theorem buildNarrow (k : Nat) (hn : n ≤ 2*k) : Narrow n k := by
  have a : ∀ t, Narrow (2*t) t := by
    intro t; induction t with
    | zero => exact ⟨0,fun _ => id,id,fun _ _ => Iff.rfl,fun _ _ _ _ h => h,fun _ =>
        ⟨0,fun _ => ⟨0,Nat.le_refl _,rfl⟩⟩⟩
    | succ t ih => rw [Nat.mul_succ]; exact nextBlock ih
  have aux (s : Nat) : Narrow (n+s) k → Narrow n k := by
    induction s with
    | zero => exact id
    | succ s ih => exact fun w => ih (truncate w)
  apply aux (2*k-n); rw [Nat.add_sub_of_le hn]; exact a k
private theorem fromNarrow {k : Nat} (h : Narrow n k) (hm : k+2 ≤ m) :
    ∃ N, ∃ f : Emb (T n) (T N), ¬ RowFull m f := by
  obtain ⟨N,F,j,p,s,w⟩ := h
  let g : (T n).V → (T N).V := fun a => (a.1,F a.1 a.2)
  have inj : ∀ ⦃a b⦄, g a = g b → a = b := by
    rintro ⟨r,x⟩ ⟨t,y⟩ e
    have co : r = t := congrArg (fun u : Bool × Word N => u.1) e
    subst t
    have eq : F r x = F r y := congrArg (fun u : Bool × Word N => u.2) e
    by_cases d : x = y
    · rw [d]
    obtain ⟨i,hi⟩ := diff r d
    exact ((s _ _ _ _ hi).1 (by rw [eq])).elim
  have rel : ∀ a b c d, (T N).R (g a) (g b) (g c) (g d) ↔ (T n).R a b c d := by
    intro a b c d
    by_cases z : Pair (T n) a b ∧ Pair (T n) c d
    · obtain ⟨l,u⟩ := tdiff z.1; obtain ⟨o,v⟩ := tdiff z.2
      have ab : a.1 = b.1 := z.1.2; have cd : c.1 = d.1 := z.2.2
      have ul : Split (g a).1 (g a).2 (g b).2 (j l) := by
        change Split a.1 (F a.1 a.2) (F b.1 b.2) (j l); rw [← ab]; exact s _ _ _ _ u
      have vl : Split (g c).1 (g c).2 (g d).2 (j o) := by
        change Split c.1 (F c.1 c.2) (F d.1 d.2) (j o); rw [← cd]; exact s _ _ _ _ v
      exact (relT (a := g a) (b := g b) (c := g c) (d := g d) ab cd ul vl).trans
        ((p l o).trans (relT z.1.2 z.2.2 u v).symm)
    · constructor
      · intro r
        have t := (treeK N (g a) (g b) (g c) (g d) (g a) (g a)).1 r
        exact (z ⟨⟨fun e => t.1.1 (by rw [e]),t.1.2⟩,fun e => t.2.1 (by rw [e]),t.2.2⟩).elim
      · intro r; exact (z ((treeK n a b c d a a).1 r)).elim
  refine ⟨N,⟨g,inj,fun _ => rfl,rel⟩,?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨a,ha⟩ := w x
  obtain ⟨y,e⟩ := hx ((a+(k+1))%m) (Nat.mod_lt _ (by omega))
  obtain ⟨t,lt,eq⟩ := ha y
  change score (F true x) (F false y) % m = _ at e
  rw [eq] at e
  obtain ⟨u,v,l⟩ := Nat.mod_eq_mod_iff.mp e
  have q := Nat.mod_eq_mod_iff.mpr (show ∃ u v, t+u*m=k+1+v*m from ⟨u,v,by omega⟩)
  rw [Nat.mod_eq_of_lt (show t < m by omega),Nat.mod_eq_of_lt (show k+1 < m by omega)] at q
  omega
theorem sharpDepth (hm : m ≥ 2) (n : Nat) :
    (∀ N, ∀ f : Emb (T n) (T N), RowFull m f) ↔ 2*m-3 ≤ n := by
  refine ⟨fun h => ?_,fun e _ f => proposition5 hm e f⟩
  apply byContradiction; intro lt
  obtain ⟨N,f,bad⟩ := fromNarrow (buildNarrow (n := n) (m-2) (by omega)) (m := m) (by omega)
  exact bad (h N f)

/- The expansion argument only needs precompactness and Ramsey arrows at the pair. -/
structure PairExpansion where
  E : Obj → Type
  base : ∀ A, Nonempty (E A) ↔ K A
  res : ∀ {A B}, Emb A B → E B → E A
  law : ∀ {A B C} (g : Emb B C) (f : Emb A B) c, res (comp g f) c = res f (res g c)
  ident : ∀ {A} (a : E A), res (A := A) (B := A) ⟨id,fun _ _ h => h,fun _ => rfl,fun _ _ _ _ => Iff.rfl⟩ a = a
  forms : List (E (T 0))
  cover : ∀ a, a ∈ forms
  ram : ∀ (a : E (T 0)) {B} (b : E B) (m : Nat), m ≥ 1 →
    ∃ C, ∃ c : E C, ∀ χ : Emb (T 0) C → Fin m, ∃ g : Emb B C, res g c = b ∧
      ∃ t, ∀ e : Emb (T 0) B, res e b = a → χ (comp g e) = t
theorem noPrecompactRamsey : ¬ Nonempty PairExpansion := by
  rintro ⟨P⟩
  let r := P.forms.length + 2
  let D := T (2*r-3)
  obtain ⟨d⟩ := (P.base D).mpr (treeK _)
  have aux (s : List (P.E (T 0))) : ∃ C, ∃ c : P.E C, ∀ χ : Emb (T 0) C → Fin r,
      ∃ g : Emb D C, P.res g c = d ∧ ∃ ts : List (Fin r), ts.length = s.length ∧
        ∀ e : Emb (T 0) D, P.res e d ∈ s → χ (comp g e) ∈ ts := by
    induction s with
    | nil =>
      let u : Emb D D := ⟨id,fun _ _ h => h,fun _ => rfl,fun _ _ _ _ => Iff.rfl⟩
      -- At the empty stage work with restrictions preserving identity.
      exact ⟨D,d,fun _ => ⟨u,P.ident d,[],rfl,by simp⟩⟩
    | cons a s ih =>
      obtain ⟨B,b,h⟩ := ih
      obtain ⟨C,c,k⟩ := P.ram a b r (by unfold r; omega)
      refine ⟨C,c,fun χ => ?_⟩
      obtain ⟨u,hu,t,ht⟩ := k χ
      obtain ⟨v,hv,l,hl,cl⟩ := h (fun f => χ (comp u f))
      refine ⟨comp u v,by rw [P.law,hu,hv],t::l,by simp [hl],fun e he => ?_⟩
      rcases List.mem_cons.mp he with eq|rest
      · exact List.mem_cons.mpr (.inl (ht (comp v e) (by rw [P.law,hv,eq])))
      · exact List.mem_cons.mpr (.inr (cl e rest))
  obtain ⟨C,c,g⟩ := aux P.forms
  obtain ⟨χ,h⟩ := infiniteDegree r (by unfold r; omega) C ((P.base C).mp ⟨c⟩)
  obtain ⟨f,_,l,hl,q⟩ := g χ
  have sub : List.finRange r ⊆ l := by
    intro t _
    obtain ⟨e,rfl⟩ := h f t
    exact q e (P.cover _)
  have w := (List.nodup_finRange r).length_le_of_subset sub
  rw [List.length_finRange,hl] at w; unfold r at w; omega
end
end TwoTrees
