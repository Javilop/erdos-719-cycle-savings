import Mathlib.Data.Finset.Card

/-!
Arbitrary-length rim restoration. Number the active point first and
orient the rim toward its anchor. The input labels are arbitrary distinct
points outside a two-point core. All outputs are finite sets of actual rows.
-/

namespace CycleSavings
open Finset

abbrev Row (α : Type*) := Finset α
variable {α : Type*} [DecidableEq α]

def Avoid (p q : Row α) : Prop := (p ∩ q).card ≤ 2

def Packing (R : Finset (Row α)) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, p ≠ q → Avoid p q

theorem flip {p q : Row α} (h : Avoid p q) : Avoid q p := by
  unfold Avoid
  rw [inter_comm]
  exact h

theorem neOfAvoid {p q : Row α} (hp : p.card = 4) (h : Avoid p q) : p ≠ q := by
  intro eq
  unfold Avoid at h
  rw [← eq, inter_self, hp] at h
  omega

structure Rim (α : Type*) [DecidableEq α] where
  k : ℕ
  big : 2 ≤ k
  core : Row α
  pair : core.card = 2
  point : ℕ → α
  inj : ∀ i j, i < 2*k → j < 2*k → point i = point j → i = j
  off : ∀ i, i < 2*k → point i ∉ core

namespace Rim
variable (r : Rim α)

/-- The edge rows used for matching lie on the open path 0,...,2k-1.
The triples of consecutive points use the original cyclic adjacency. -/
def edgeIndices (i : ℕ) : Finset ℕ := {i, i+1}
def triple (c : ℕ) : Finset ℕ :=
  {if c = 0 then 2*r.k-1 else c-1, c, if c+1 = 2*r.k then 0 else c+1}

def Valid (I : Finset ℕ) : Prop := ∀ i ∈ I, i < 2*r.k
def row (B : Row α) (I : Finset ℕ) : Row α := B ∪ I.image r.point
def edge (i : ℕ) : Row α := r.row r.core (edgeIndices i)
def side (c : ℕ) (a : α) : Row α := r.row {a} (r.triple c)

/-- A is exactly the trace of the candidate Y on the rim.
No restriction is imposed on the rest of Y. -/
def Trace (Y : Row α) (A : Finset ℕ) : Prop :=
  ∀ i, i < 2*r.k → (r.point i ∈ Y ↔ i ∈ A)

private theorem separate {B : Row α} {I : Finset ℕ} (h : B ⊆ r.core) (v : r.Valid I) :
    Disjoint B (I.image r.point) := by
  apply disjoint_left.mpr
  intro x hx h'
  obtain ⟨i, hi, rfl⟩ := mem_image.mp h'
  exact r.off i (v i hi) (h hx)

private theorem cardRow {B : Row α} {I : Finset ℕ} (h : B ⊆ r.core) (v : r.Valid I) :
    (r.row B I).card = B.card + I.card := by
  have inj : Set.InjOn r.point ↑I := fun i hi j hj => r.inj i j (v i hi) (v j hj)
  rw [row, card_union_of_disjoint (r.separate h v), card_image_iff.mpr inj]

private theorem traceRow {B : Row α} {I : Finset ℕ} (h : B ⊆ r.core) (v : r.Valid I) :
    r.Trace (r.row B I) I := by
  intro i hi
  constructor
  · intro hm
    rcases mem_union.mp hm with hb | him
    · exact False.elim (r.off i hi (h hb))
    obtain ⟨j, hj, he⟩ := mem_image.mp him
    exact (r.inj j i (v j hj) hi he) ▸ hj
  exact fun hx => mem_union_right _ (mem_image_of_mem _ hx)

private theorem contact {B Y : Row α} {I A : Finset ℕ} (h : B ⊆ r.core) (v : r.Valid I)
    (tr : r.Trace Y A) :
    (r.row B I ∩ Y).card = (B ∩ Y).card + (I ∩ A).card := by
  have eq : r.row B I ∩ Y = r.row (B ∩ Y) (I ∩ A) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hr, hy⟩ := mem_inter.mp hx
      rcases mem_union.mp hr with hb | him
      · exact mem_union_left _ (mem_inter.mpr ⟨hb, hy⟩)
      obtain ⟨i, hi, rfl⟩ := mem_image.mp him
      exact mem_union_right _ (mem_image_of_mem _
        (mem_inter.mpr ⟨hi, (tr i (v i hi)).mp hy⟩))
    intro hx
    rcases mem_union.mp hx with hb | him
    · exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hb).1, (mem_inter.mp hb).2⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp him
    obtain ⟨iI, iA⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_union_right _ (mem_image_of_mem _ iI), (tr i (v i iI)).mpr iA⟩
  rw [eq]
  exact r.cardRow (inter_subset_left.trans h) (fun i hi => v i (mem_inter.mp hi).1)

private theorem twoRows {B C : Row α} {I J : Finset ℕ}
    (h : B ⊆ r.core) (g : C ⊆ r.core) (v : r.Valid I) (w : r.Valid J) :
    (r.row B I ∩ r.row C J).card = (B ∩ C).card + (I ∩ J).card := by
  rw [r.contact h v (r.traceRow g w)]
  have he : B ∩ r.row C J = B ∩ C := by
    ext x
    constructor
    · intro hx
      obtain ⟨hb, hc⟩ := mem_inter.mp hx
      rcases mem_union.mp hc with hm | hm
      · exact mem_inter.mpr ⟨hb, hm⟩
      exact False.elim (disjoint_left.mp (r.separate h w) hb hm)
    intro hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_union_left _ (mem_inter.mp hx).2⟩
  rw [he]

private theorem edgeValid {i : ℕ} (hi : i+1 < 2*r.k) : r.Valid (edgeIndices i) := by
  intro z hz
  simp only [edgeIndices, mem_insert, mem_singleton] at hz
  omega

private theorem tripleValid {c : ℕ} (hc : c < 2*r.k) : r.Valid (r.triple c) := by
  intro z hz
  simp only [triple, mem_insert, mem_singleton] at hz
  split_ifs at hz <;> omega

theorem edgeCard {i : ℕ} (hi : i+1 < 2*r.k) : (r.edge i).card = 4 := by
  rw [edge, r.cardRow (Subset.refl _) (r.edgeValid hi), r.pair]
  have h : (edgeIndices i).card = 2 := card_pair_eq_two_iff.mpr (by omega)
  omega

theorem sideCard {c : ℕ} {a : α} (hc : c < 2*r.k) (ha : a ∈ r.core) :
    (r.side c a).card = 4 := by
  rw [side, r.cardRow (singleton_subset_iff.mpr ha) (r.tripleValid hc), card_singleton]
  have hk := r.big
  have h : (r.triple c).card = 3 := by
    unfold triple
    split_ifs <;> rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp only [mem_insert, mem_singleton, not_or] <;> omega
  omega

theorem edgeSide {i c : ℕ} {a : α} (hi : i + 1 < 2*r.k) (hc : c < 2*r.k)
    (ha : a ∈ r.core) (absent : c ∉ edgeIndices i) : Avoid (r.edge i) (r.side c a) := by
  have hk := r.big
  have inter : (edgeIndices i ∩ r.triple c).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    simp only [mem_inter, edgeIndices, triple, mem_insert, mem_singleton] at hx hy absent
    split_ifs at hx hy <;> omega
  unfold Avoid edge side
  rw [r.twoRows (Subset.refl _) (singleton_subset_iff.mpr ha)
    (r.edgeValid hi) (r.tripleValid hc)]
  have hh : (r.core ∩ {a}).card ≤ 1 := by
    rw [inter_comm]
    exact card_singleton_inter
  omega

/-- The selected set contains the prescribed sides. Every other row
comes from an actual rim edge. All rows avoid every candidate with
the specified trace on the rim. -/
def Restores (A : Finset ℕ) (E : Finset (Row α)) (n : ℕ) : Prop :=
  ∃ R : Finset (Row α), E ⊆ R ∧ R.card = n ∧ Packing R ∧
    ∀ p ∈ R, p.card = 4 ∧
      (p ∈ E ∨ ∃ i, i+1 < 2*r.k ∧ p = r.edge i) ∧
      ∀ Y : Row α, r.Trace Y A → Avoid p Y

private def Plan (O : Finset ℕ) (m : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i, i < m → f i + 1 < 2*r.k ∧ Disjoint (edgeIndices (f i)) O) ∧
  ∀ i j, i < j → j < m → f i + 1 < f j

private theorem restore {A O : Finset ℕ} {m : ℕ} {f : ℕ → ℕ} {E : Finset (Row α)}
    (plan : r.Plan O m f) (sub : A ⊆ O) (pk : Packing E)
    (eligible : ∀ p ∈ E, ∃ c ∈ O, ∃ a ∈ r.core,
      c < 2*r.k ∧ p = r.side c a ∧ (r.triple c ∩ A).card ≤ 1) :
    r.Restores A E (m + E.card) := by
  let R := (range m).image (fun i => r.edge (f i))
  have card (i) (hi : i < m) := r.edgeCard (plan.1 i hi).1
  have far (i j) (hlt : i < j) (hj : j < m) :
      Avoid (r.edge (f i)) (r.edge (f j)) := by
    have le := plan.2 i j hlt hj
    have hi := plan.1 i (hlt.trans hj)
    have hdis : Disjoint (edgeIndices (f i)) (edgeIndices (f j)) := by
      apply disjoint_left.mpr
      intro x hx hy
      simp only [edgeIndices, mem_insert, mem_singleton] at hx hy
      omega
    unfold Avoid edge
    rw [r.twoRows (Subset.refl _) (Subset.refl _)
      (r.edgeValid hi.1) (r.edgeValid (plan.1 j hj).1), inter_self, r.pair,
      disjoint_iff_inter_eq_empty.mp hdis, card_empty]
  have sep (i j) (hi : i ∈ range m) (hj : j ∈ range m) (ne : i ≠ j) :
      Avoid (r.edge (f i)) (r.edge (f j)) := by
    rcases lt_or_gt_of_ne ne with hlt | hlt
    · exact far i j hlt (mem_range.mp hj)
    exact flip (far j i hlt (mem_range.mp hi))
  have cr : R.card = m := by
    have inj : Set.InjOn (fun i => r.edge (f i)) ↑(range m) := by
      intro i hi j hj eq
      by_contra hn
      exact neOfAvoid (card i (mem_range.mp hi)) (sep i j hi hj hn) eq
    exact (card_image_iff.mpr inj).trans (card_range m)
  have pr : Packing R := by
    intro p hp q hq hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
    exact sep i j hi hj (fun h => hn (h ▸ rfl))
  have cross (p) (hp : p ∈ R) (q) (hq : q ∈ E) : Avoid p q := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨c, hc, a, ha, cn, rfl, _⟩ := eligible q hq
    have hv := plan.1 i (mem_range.mp hi)
    exact r.edgeSide hv.1 cn ha (disjoint_left.mp hv.2.symm hc)
  have dis : Disjoint R E := by
    apply disjoint_left.mpr
    intro p hp he
    have h := cross p hp p he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact neOfAvoid (card i (mem_range.mp hi)) h rfl
  refine ⟨R ∪ E, subset_union_right, by rw [card_union_of_disjoint dis, cr], ?_, ?_⟩
  · intro p hp q hq hn
    rcases mem_union.mp hp with x | x <;> rcases mem_union.mp hq with y | y
    · exact pr p x q y hn
    · exact cross p x q y
    · exact flip (cross q y p x)
    exact pk p x q y hn
  · intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have hv := plan.1 i (mem_range.mp hi)
      refine ⟨card i (mem_range.mp hi), Or.inr ⟨_, hv.1, rfl⟩, ?_⟩
      intro Y tr
      have ha := Disjoint.mono_right sub hv.2
      unfold Avoid edge
      rw [r.contact (Subset.refl _) (r.edgeValid hv.1) tr,
          disjoint_iff_inter_eq_empty.mp ha, card_empty, Nat.add_zero]
      exact (card_le_card inter_subset_left).trans r.pair.le
    obtain ⟨c, _, a, ha, cn, rfl, bound⟩ := eligible p h
    refine ⟨r.sideCard cn ha, Or.inl h, ?_⟩
    intro Y tr
    unfold Avoid side
    rw [r.contact (singleton_subset_iff.mpr ha) (r.tripleValid cn) tr]
    have one : (({a} : Row α) ∩ Y).card ≤ 1 := card_singleton_inter
    omega

private theorem single (p : Row α) : Packing ({p} : Finset (Row α)) := by
  intro v hv w hw ne
  exact False.elim (ne ((mem_singleton.mp hv).trans (mem_singleton.mp hw).symm))

private theorem paired {p q : Row α} (av : Avoid p q) :
    Packing ({p,q} : Finset (Row α)) := by
  intro v hv w hw ne
  simp only [mem_insert, mem_singleton] at hv hw
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · exact False.elim (ne rfl)
  · exact av
  · exact flip av
  exact False.elim (ne rfl)

/-- One active point at 0. Either the default at 0 or the switch at 1
can have any apex in the core. -/
theorem one {c : ℕ} {a : α} (hc : c ≤ 1) (ha : a ∈ r.core) :
    r.Restores {0} {r.side c a} r.k := by
  have hk := r.big
  have plan : r.Plan {0, 1} (r.k - 1) (fun i => 2*i+2) := by
    dsimp only [Plan]
    constructor
    · intro i hi
      refine ⟨by omega, disjoint_left.mpr ?_⟩
      intro x hx h'
      simp only [edgeIndices, mem_insert, mem_singleton] at hx h'
      omega
    intro i j hij hj
    omega
  have h := r.restore (A := {0}) plan (by simp) (single (r.side c a)) (by
    intro p hp
    obtain rfl := mem_singleton.mp hp
    refine ⟨c, by simp only [mem_insert, mem_singleton]; omega, a, ha, by omega, rfl, ?_⟩
    rw [inter_comm]
    exact card_singleton_inter)
  rw [card_singleton, Nat.sub_add_cancel (by omega : 1 ≤ r.k)] at h
  exact h

private theorem sparse {d c : ℕ} (a : 3 ≤ d) (b : d+3 ≤ 2*r.k) (hc : c < 2*r.k) :
    (r.triple c ∩ {0, d}).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  simp only [mem_inter, triple, mem_insert, mem_singleton] at hx hy
  split_ifs at hx hy <;> omega

/-- Two active points of the same parity. The two orientations must
agree, but each side may use its default or switch independently. -/
theorem sameParity {d c t : ℕ} {a b : α} (ev : d % 2 = 0)
    (lo : 4 ≤ d) (hi : d + 4 ≤ 2*r.k)
    (hc : c ≤ 1) (ht : d ≤ t ∧ t ≤ d+1) (ha : a ∈ r.core) (hb : b ∈ r.core) :
    r.Restores {0,d} {r.side c a, r.side t b} r.k := by
  have hk := r.big
  have cn : c < 2*r.k := by omega
  have tn : t < 2*r.k := by omega
  have plan : r.Plan {0, 1, d, d+1} (r.k - 2)
      (fun i => if 2*i+2 < d then 2*i+2 else 2*i+4) := by
    dsimp only [Plan]
    constructor
    · intro i ix
      refine ⟨by split <;> omega, disjoint_left.mpr ?_⟩
      intro x hx hx'
      simp only [edgeIndices, mem_insert, mem_singleton] at hx hx'
      split_ifs at hx <;> omega
    intro i j ij jx
    split_ifs <;> omega
  have dis : Disjoint (r.triple c) (r.triple t) := by
    apply disjoint_left.mpr
    intro x h h'
    simp only [triple, mem_insert, mem_singleton] at h h'
    split_ifs at h h' <;> omega
  have av : Avoid (r.side c a) (r.side t b) := by
    unfold Avoid side
    rw [r.twoRows (singleton_subset_iff.mpr ha) (singleton_subset_iff.mpr hb)
      (r.tripleValid cn) (r.tripleValid tn), disjoint_iff_inter_eq_empty.mp dis, card_empty]
    have h : (({a} : Row α) ∩ {b}).card ≤ 1 := card_singleton_inter
    omega
  have sub : ({0,d} : Finset ℕ) ⊆ {0,1,d,d+1} := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx ⊢
    omega
  have h := r.restore plan sub (paired av) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨c, by simp only [mem_insert, mem_singleton]; omega, a, ha, cn, rfl,
        r.sparse (by omega) (by omega) cn⟩
    exact ⟨t, by simp only [mem_insert, mem_singleton]; omega, b, hb, tn, rfl,
      r.sparse (by omega) (by omega) tn⟩)
  rw [card_pair_eq_two_iff.mpr (neOfAvoid (r.sideCard cn ha) av), Nat.sub_add_cancel hk] at h
  exact h

private theorem oddPlan {d : ℕ} (odd : d % 2 = 1) (lo : d < 2*r.k) :
    r.Plan {0,d} (r.k - 1) (fun i => if 2*i+1 < d then 2*i+1 else 2*i+2) := by
  dsimp only [Plan]
  constructor
  · intro i ix
    refine ⟨by split <;> omega, disjoint_left.mpr ?_⟩
    intro x hx hx'
    simp only [edgeIndices, mem_insert, mem_singleton] at hx hx'
    split_ifs at hx <;> omega
  intro i j ij jx
  split_ifs <;> omega

/-- Opposite parities. Keep the default at either one of the two marks. -/
theorem oppositeParity {d c : ℕ} {a : α} (odd : d % 2 = 1)
    (lo : 3 ≤ d) (hi : d + 3 ≤ 2*r.k)
    (hc : c = 0 ∨ c = d) (ha : a ∈ r.core) :
    r.Restores {0,d} {r.side c a} r.k := by
  have hk := r.big
  have cn : c < 2*r.k := by omega
  have h := r.restore (r.oddPlan odd (by omega)) (Subset.refl _) (single (r.side c a)) (by
    intro p hp
    obtain rfl := mem_singleton.mp hp
    exact ⟨c, by simpa using hc, a, ha, cn, rfl, r.sparse lo hi cn⟩)
  rw [card_singleton, Nat.sub_add_cancel (by omega : 1 ≤ r.k)] at h
  exact h

/-- The two-side augmentation of §§3 and 9, with no spacing condition.
The empty trace is suitable when the only goal is the local packing. -/
theorem augment {d : ℕ} {a b : α} (odd : d % 2 = 1) (hd : d < 2*r.k)
    (ha : a ∈ r.core) (hb : b ∈ r.core) (av : Avoid (r.side 0 a) (r.side d b)) :
    r.Restores ∅ {r.side 0 a, r.side d b} (r.k+1) := by
  have hk := r.big
  have zn : 0 < 2*r.k := by omega
  have h := r.restore (r.oddPlan odd hd) (empty_subset _) (paired av) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨0, by simp, a, ha, zn, rfl, by simp⟩
    exact ⟨d, by simp, b, hb, hd, rfl, by simp⟩)
  rw [card_pair_eq_two_iff.mpr (neOfAvoid (r.sideCard zn ha) av)] at h
  rwa [show r.k-1+2 = r.k+1 by omega] at h

/-- The contact graph of the side rows, including the square exception.
Number the first centre 0. For two distinct centres the sides avoid one
another exactly when their apices differ or a longer rim separates them. -/
theorem sideContact {d : ℕ} (pos : 0 < d) (hd : d < 2*r.k) {a b : α}
    (ha : a ∈ r.core) (hb : b ∈ r.core) :
    Avoid (r.side 0 a) (r.side d b) ↔
      a ≠ b ∨ (3 ≤ r.k ∧ 2 ≤ d ∧ d+2 ≤ 2*r.k) := by
  have hk := r.big
  have zn : 0 < 2*r.k := by omega
  unfold Avoid side
  rw [r.twoRows (singleton_subset_iff.mpr ha) (singleton_subset_iff.mpr hb)
     (r.tripleValid zn) (r.tripleValid hd)]
  by_cases far : 3 ≤ r.k ∧ 2 ≤ d ∧ d+2 ≤ 2*r.k
  · have hs : (r.triple 0 ∩ r.triple d).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      simp only [mem_inter, triple, mem_insert, mem_singleton] at hx hy
      split_ifs at hx hy <;> omega
    have hc : (({a} : Row α) ∩ {b}).card ≤ 1 := card_singleton_inter
    exact iff_of_true (by omega) (Or.inr far)
  have size : (r.triple 0 ∩ r.triple d).card = 2 := by
    by_cases square : r.k = 2 ∧ d = 2
    · have eq : r.triple 0 ∩ r.triple d = {1,3} := by
        ext i
        simp only [triple, mem_inter, mem_insert, mem_singleton]
        split_ifs <;> omega
      rw [eq]
      decide
    have eq : r.triple 0 ∩ r.triple d = {0,d} := by
      ext i
      simp only [triple, mem_inter, mem_insert, mem_singleton]
      split_ifs <;> omega
    rw [eq]
    exact card_pair_eq_two_iff.mpr (by omega)
  rw [size]
  by_cases h : a = b
  · subst b
    simp [far]
  have dis : Disjoint ({a} : Row α) {b} := by simp [h]
  rw [disjoint_iff_inter_eq_empty.mp dis, card_empty]
  exact iff_of_true (by omega) (Or.inl h)

/-- Adjacent centres of different apices suffice for an augmentation
on every allowed rim, including the four-point rim. -/
theorem adjacent {a b : α} (ha : a ∈ r.core) (hb : b ∈ r.core) (ne : a ≠ b) :
    r.Restores ∅ {r.side 0 a, r.side 1 b} (r.k+1) := by
  have hk := r.big
  have hn : 1 < 2*r.k := by omega
  exact r.augment (by decide) hn ha hb ((r.sideContact (by decide) hn ha hb).mpr (Or.inl ne))

/-- The alternatives in §7. Directions of a same-parity pair are
forward in this numbering. Each universal choice is made *after*
the positions are fixed, so the restored size survives switching. -/
def Alternatives (A : Finset ℕ) : Prop :=
  (A = {0} ∧ ∀ c, c ≤ 1 → ∀ a ∈ r.core, r.Restores A {r.side c a} r.k) ∨
  ∃ d, A = {0,d} ∧ 3 ≤ d ∧ d+3 ≤ 2*r.k ∧
   ((d % 2 = 0 ∧ ∀ c t, c ≤ 1 → d ≤ t ∧ t ≤ d+1 → ∀ a ∈ r.core, ∀ b ∈ r.core,
       r.Restores A {r.side c a, r.side t b} r.k) ∨
    (d % 2 = 1 ∧ ∀ c, c = 0 ∨ c = d → ∀ a ∈ r.core, r.Restores A {r.side c a} r.k))

/-- A four-set containing the core, with an active position numbered 0
and all other active positions at cyclic distance at least three from 0.
The actual trace is used, not an assumed bound on its cardinality. -/
theorem allRims {A : Finset ℕ} {Y : Row α} (size : Y.card = 4) (core : r.core ⊆ Y)
    (traceY : r.Trace Y A) (valid : r.Valid A) (zero : 0 ∈ A)
    (gap : ∀ d ∈ A, d ≠ 0 → 3 ≤ d ∧ d+3 ≤ 2*r.k) :
    r.Alternatives A := by
  have sub : r.row r.core A ⊆ Y := by
    intro x hx
    rcases mem_union.mp hx with hc | hm
    · exact core hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    exact (traceY i (valid i hi)).mpr hi
  have count := card_le_card sub
  rw [r.cardRow (Subset.refl _) valid, r.pair, size] at count
  by_cases more : A ⊆ {0}
  · have eq := Subset.antisymm more (singleton_subset_iff.mpr zero)
    subst A
    exact Or.inl ⟨rfl, fun _ hc _ ha => r.one hc ha⟩
  obtain ⟨d, hd, hn⟩ := not_subset.mp more
  have ne : d ≠ 0 := fun h => hn (mem_singleton.mpr h)
  obtain ⟨lo, hi⟩ := gap d hd ne
  have eq : ({0,d} : Finset ℕ) = A := by
    apply eq_of_subset_of_card_le (insert_subset zero (singleton_subset_iff.mpr hd))
    rw [card_pair_eq_two_iff.mpr ne.symm]
    omega
  subst A
  refine Or.inr ⟨d, rfl, lo, hi, ?_⟩
  by_cases ev : d % 2 = 0
  · exact Or.inl ⟨ev, fun _ _ hc ht _ ha _ hb =>
      r.sameParity ev (by omega) (by omega) hc ht ha hb⟩
  have odd : d % 2 = 1 := by omega
  exact Or.inr ⟨odd, fun _ hc _ ha => r.oppositeParity odd lo hi hc ha⟩

#print axioms edgeSide
#print axioms one
#print axioms sameParity
#print axioms oppositeParity
#print axioms augment
#print axioms sideContact
#print axioms adjacent
#print axioms allRims
end Rim
end CycleSavings
