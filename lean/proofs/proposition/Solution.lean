import Target
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Sort

-- Layer 1: Basic geometry, crossings, and small-n colorings

lemma turn75_neg_swap (a b c : Pt75) : turn75 a c b = -turn75 a b c := by
  unfold turn75; ring

lemma turn75_cyclic (a b c : Pt75) : turn75 b c a = turn75 a b c := by
  unfold turn75; ring

lemma openSegment_mem_iff_pt (a b x : Pt75) :
    x ∈ openSegment ℝ a b ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x.1 = (1 - t) * a.1 + t * b.1 ∧ x.2 = (1 - t) * a.2 + t * b.2 := by
  rw [openSegment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t, ht0, ht1, by simp [smul_eq_mul],
      by simp [smul_eq_mul]⟩
  · rintro ⟨t, ht0, ht1, hx1, hx2⟩
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    ext <;> simp [smul_eq_mul, hx1, hx2]

lemma turn75_on_openSegment {a b x : Pt75} (hx : x ∈ openSegment ℝ a b) :
    turn75 a b x = 0 := by
  rcases (openSegment_mem_iff_pt a b x).mp hx with ⟨t, _, _, hx1, hx2⟩
  unfold turn75; rw [hx1, hx2]; ring

lemma no_cross_shared_vertex {n : ℕ} {p : Fin n → Pt75} (hp : general75 p)
    {e f : Edge75 n} (hef : e ≠ f)
    (hshare : e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 ∨ e.val.2 = f.val.1 ∨ e.val.2 = f.val.2) :
    ¬ crosses75 p e f := by
  intro ⟨_, x, hxe, hxf⟩
  rcases (openSegment_mem_iff_pt _ _ x).mp hxe with ⟨t, ht0, ht1, hxt1, hxt2⟩
  rcases (openSegment_mem_iff_pt _ _ x).mp hxf with ⟨s, hs0, hs1, hxs1, hxs2⟩
  have h1 : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      ∀ u v : ℝ, 0 < u → u < 1 → 0 < v → v < 1 →
      (1 - u) * (p a).1 + u * (p b).1 = (1 - v) * (p a).1 + v * (p c).1 →
      (1 - u) * (p a).2 + u * (p b).2 = (1 - v) * (p a).2 + v * (p c).2 → False := by
    intro a b c hab hac hbc u v hu0 _ hv0 _ hx1 hx2
    have hdx : u * ((p b).1 - (p a).1) = v * ((p c).1 - (p a).1) := by linarith
    have hdy : u * ((p b).2 - (p a).2) = v * ((p c).2 - (p a).2) := by linarith
    have hmul : u * v * turn75 (p a) (p b) (p c) = 0 := by
      calc u * v * turn75 (p a) (p b) (p c)
          = (u * ((p b).1 - (p a).1)) * (v * ((p c).2 - (p a).2)) -
            (u * ((p b).2 - (p a).2)) * (v * ((p c).1 - (p a).1)) := by unfold turn75; ring
        _ = (v * ((p c).1 - (p a).1)) * (u * ((p b).2 - (p a).2)) -
            (u * ((p b).2 - (p a).2)) * (v * ((p c).1 - (p a).1)) := by rw [hdx, hdy]
        _ = 0 := by ring
    have hzero : turn75 (p a) (p b) (p c) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (by positivity)
    exact hp.2 a b c hab hac hbc hzero
  have he_lt := e.prop
  have hf_lt := f.prop
  rcases hshare with h | h | h | h
  · have hne : e.val.2 ≠ f.val.2 := by
      intro heq; apply hef; apply Subtype.ext; exact Prod.ext h heq
    exact h1 e.val.1 e.val.2 f.val.2 (ne_of_lt he_lt) (h ▸ ne_of_lt hf_lt) hne t s ht0 ht1 hs0 hs1
      (by rw [← h] at hxs1; linarith) (by rw [← h] at hxs2; linarith)
  · have hne : e.val.2 ≠ f.val.1 := ne_of_gt (lt_trans hf_lt (h ▸ he_lt))
    exact h1 e.val.1 e.val.2 f.val.1 (ne_of_lt he_lt) (h ▸ ne_of_gt hf_lt) hne t (1 - s)
      ht0 ht1 (by linarith) (by linarith)
      (by rw [← h] at hxs1; linarith) (by rw [← h] at hxs2; linarith)
  · have hne : e.val.1 ≠ f.val.2 := ne_of_lt (lt_trans he_lt (h ▸ hf_lt))
    exact h1 e.val.2 e.val.1 f.val.2 (ne_of_gt he_lt) (h ▸ ne_of_lt hf_lt) hne (1 - t) s
      (by linarith) (by linarith) hs0 hs1
      (by rw [← h] at hxs1; linarith) (by rw [← h] at hxs2; linarith)
  · have hne : e.val.1 ≠ f.val.1 := by
      intro heq; apply hef; apply Subtype.ext; exact Prod.ext heq h
    exact h1 e.val.2 e.val.1 f.val.1 (ne_of_gt he_lt) (h ▸ ne_of_gt hf_lt) hne (1 - t) (1 - s)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [← h] at hxs1; linarith) (by rw [← h] at hxs2; linarith)

lemma no_cross_affine_sep {n : ℕ} {p : Fin n → Pt75}
    (α β γ : ℝ) {e f : Edge75 n}
    (he1 : 0 < α * (p e.val.1).1 + β * (p e.val.1).2 + γ)
    (he2 : 0 < α * (p e.val.2).1 + β * (p e.val.2).2 + γ)
    (hf1 : α * (p f.val.1).1 + β * (p f.val.1).2 + γ < 0)
    (hf2 : α * (p f.val.2).1 + β * (p f.val.2).2 + γ < 0) :
    ¬ crosses75 p e f := by
  intro ⟨_, x, hxe, hxf⟩
  rcases (openSegment_mem_iff_pt _ _ x).mp hxe with ⟨t, ht0, ht1, hxt1, hxt2⟩
  rcases (openSegment_mem_iff_pt _ _ x).mp hxf with ⟨s, hs0, hs1, hxs1, hxs2⟩
  have hpos : 0 < α * x.1 + β * x.2 + γ := by
    have : α * x.1 + β * x.2 + γ =
        (1 - t) * (α * (p e.val.1).1 + β * (p e.val.1).2 + γ) +
        t * (α * (p e.val.2).1 + β * (p e.val.2).2 + γ) := by rw [hxt1, hxt2]; ring
    rw [this]; nlinarith
  have hneg : α * x.1 + β * x.2 + γ < 0 := by
    have : α * x.1 + β * x.2 + γ =
        (1 - s) * (α * (p f.val.1).1 + β * (p f.val.1).2 + γ) +
        s * (α * (p f.val.2).1 + β * (p f.val.2).2 + γ) := by rw [hxs1, hxs2]; ring
    rw [this]; nlinarith
  linarith

lemma enough75_pred (n : ℕ) (hn : 1 ≤ n) : enough75 n (n - 1) := by
  intro p hp
  refine ⟨fun e => ⟨e.val.1.val, by have := e.prop; have := e.val.2.isLt; omega⟩, ?_⟩
  intro e f hcross hcol
  have h1 : e.val.1 = f.val.1 := Fin.ext (by simpa using congrArg Fin.val hcol)
  exact no_cross_shared_vertex hp hcross.1 (Or.inl h1) hcross

lemma enough75_zero : enough75 0 0 := by
  intro p _
  exact ⟨fun e => Fin.elim0 e.val.1, fun e => Fin.elim0 e.val.1⟩

lemma k4_at_most_one_crossing {n : ℕ} {p : Fin n → Pt75} (hp : general75 p)
    (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d)
    (hbc : b ≠ c) (_hbd : b ≠ d) (_hcd : c ≠ d)
    (h1 : (openSegment ℝ (p a) (p b) ∩ openSegment ℝ (p c) (p d)).Nonempty)
    (h2 : (openSegment ℝ (p a) (p c) ∩ openSegment ℝ (p b) (p d)).Nonempty) : False := by
  rcases h1 with ⟨x, hx1, hx2⟩
  rcases (openSegment_mem_iff_pt _ _ x).mp hx1 with ⟨t1, ht10, ht11, hx1a, hx1b⟩
  rcases (openSegment_mem_iff_pt _ _ x).mp hx2 with ⟨s1, hs10, hs11, hx2a, hx2b⟩
  rcases h2 with ⟨y, hy1, hy2⟩
  rcases (openSegment_mem_iff_pt _ _ y).mp hy1 with ⟨t2, ht20, ht21, hy1a, hy1b⟩
  rcases (openSegment_mem_iff_pt _ _ y).mp hy2 with ⟨s2, hs20, hs21, hy2a, hy2b⟩
  have hab_cd : (1 - s1) * turn75 (p a) (p b) (p c) + s1 * turn75 (p a) (p b) (p d) = 0 := by
    have : turn75 (p a) (p b) x = 0 := turn75_on_openSegment hx1
    rw [← this]; unfold turn75; rw [hx2a, hx2b]; ring
  have hcd_ab : (1 - t1) * turn75 (p a) (p c) (p d) + t1 * turn75 (p b) (p c) (p d) = 0 := by
    have : turn75 (p c) (p d) x = 0 := turn75_on_openSegment hx2
    rw [← this]; unfold turn75; rw [hx1a, hx1b]; ring
  have hac_bd : -(1 - s2) * turn75 (p a) (p b) (p c) + s2 * turn75 (p a) (p c) (p d) = 0 := by
    have : turn75 (p a) (p c) y = 0 := turn75_on_openSegment hy1
    rw [← this]; unfold turn75; rw [hy2a, hy2b]; ring
  have hA : turn75 (p a) (p b) (p c) ≠ 0 := hp.2 a b c hab hac hbc
  have hid : turn75 (p a) (p b) (p c) - turn75 (p a) (p b) (p d) +
      turn75 (p a) (p c) (p d) - turn75 (p b) (p c) (p d) = 0 := by
    unfold turn75; ring
  set A := turn75 (p a) (p b) (p c)
  set B := turn75 (p a) (p b) (p d)
  set C := turn75 (p a) (p c) (p d)
  set D := turn75 (p b) (p c) (p d)
  have h1s1 : 0 < 1 - s1 := by linarith
  have h1t1 : 0 < 1 - t1 := by linarith
  have h1s2 : 0 < 1 - s2 := by linarith
  rcases lt_or_gt_of_ne hA with hAn | hAp
  · have hBp : 0 < B := by
      have : s1 * B = -(1 - s1) * A := by linarith
      have : 0 < s1 * B := by rw [this]; exact mul_pos_of_neg_of_neg (by linarith) hAn
      exact pos_of_mul_pos_right this (le_of_lt hs10)
    have hCn : C < 0 := by
      have : s2 * C = (1 - s2) * A := by linarith
      have : s2 * C < 0 := by rw [this]; exact mul_neg_of_pos_of_neg h1s2 hAn
      exact neg_of_mul_neg_right this (le_of_lt hs20)
    have hDp : 0 < D := by
      have : t1 * D = -(1 - t1) * C := by linarith
      have : 0 < t1 * D := by rw [this]; exact mul_pos_of_neg_of_neg (by linarith) hCn
      exact pos_of_mul_pos_right this (le_of_lt ht10)
    linarith
  · have hBn : B < 0 := by
      have : s1 * B = -(1 - s1) * A := by linarith
      have : s1 * B < 0 := by rw [this]; exact mul_neg_of_neg_of_pos (by linarith) hAp
      exact neg_of_mul_neg_right this (le_of_lt hs10)
    have hCp : 0 < C := by
      have : s2 * C = (1 - s2) * A := by linarith
      have : 0 < s2 * C := by rw [this]; exact mul_pos h1s2 hAp
      exact pos_of_mul_pos_right this (le_of_lt hs20)
    have hDn : D < 0 := by
      have : t1 * D = -(1 - t1) * C := by linarith
      have : t1 * D < 0 := by rw [this]; exact mul_neg_of_neg_of_pos (by linarith) hCp
      exact neg_of_mul_neg_right this (le_of_lt ht10)
    linarith

lemma enough75_four (n : ℕ) (hn : 4 ≤ n) : enough75 n (n - 2) := by
  classical
  intro p hp
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let e01 : Edge75 n := ⟨(i0, i1), by simp [i0, i1, Fin.lt_def]⟩
  let e02 : Edge75 n := ⟨(i0, i2), by simp [i0, i2, Fin.lt_def]⟩
  let e03 : Edge75 n := ⟨(i0, i3), by simp [i0, i3, Fin.lt_def]⟩
  let e12 : Edge75 n := ⟨(i1, i2), by simp [i1, i2, Fin.lt_def]⟩
  let e13 : Edge75 n := ⟨(i1, i3), by simp [i1, i3, Fin.lt_def]⟩
  let e23 : Edge75 n := ⟨(i2, i3), by simp [i2, i3, Fin.lt_def]⟩
  let badEdge : Edge75 n :=
    if crosses75 p e01 e23 then e01
    else if crosses75 p e02 e13 then e02
    else e03
  let col : Edge75 n → Fin (n - 2) := fun e =>
    if h4 : 4 ≤ e.val.2.val then
      ⟨e.val.2.val - 2, by have := e.val.2.isLt; omega⟩
    else if e = badEdge then ⟨1, by omega⟩
    else ⟨0, by omega⟩
  refine ⟨col, ?_⟩
  intro e f hcross hcol
  by_cases he4 : 4 ≤ e.val.2.val
  · by_cases hf4 : 4 ≤ f.val.2.val
    · have hcol' : (⟨e.val.2.val - 2, by have := e.val.2.isLt; omega⟩ : Fin (n - 2)) =
          ⟨f.val.2.val - 2, by have := f.val.2.isLt; omega⟩ := by
        simpa [col, he4, hf4] using hcol
      have hv : e.val.2.val = f.val.2.val := by
        have := congrArg Fin.val hcol'; dsimp at this; omega
      exact no_cross_shared_vertex hp hcross.1 (Or.inr (Or.inr (Or.inr (Fin.ext hv)))) hcross
    · have hcol' : (⟨e.val.2.val - 2, by have := e.val.2.isLt; omega⟩ : Fin (n - 2)) =
          if f = badEdge then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by
        simpa [col, he4, hf4] using hcol
      split_ifs at hcol' <;> (have := congrArg Fin.val hcol'; dsimp at this; omega)
  · by_cases hf4 : 4 ≤ f.val.2.val
    · have hcol' : (if e = badEdge then (⟨1, by omega⟩ : Fin (n - 2)) else ⟨0, by omega⟩) =
          ⟨f.val.2.val - 2, by have := f.val.2.isLt; omega⟩ := by
        simpa [col, he4, hf4] using hcol
      split_ifs at hcol' <;> (have := congrArg Fin.val hcol'; dsimp at this; omega)
    · have hcol' : (if e = badEdge then (⟨1, by omega⟩ : Fin (n - 2)) else ⟨0, by omega⟩) =
          (if f = badEdge then ⟨1, by omega⟩ else ⟨0, by omega⟩) := by
        simpa [col, he4, hf4] using hcol
      have hne_bad : e ≠ badEdge ∧ f ≠ badEdge := by
        by_cases h1 : e = badEdge <;> by_cases h2 : f = badEdge
        · exact absurd (h1.trans h2.symm) hcross.1
        · exfalso; simp [h1, h2] at hcol'
        · exfalso; simp [h1, h2] at hcol'
        · exact ⟨h1, h2⟩
      have hdisj1 : e.val.1 ≠ f.val.1 := fun h => no_cross_shared_vertex hp hcross.1 (Or.inl h) hcross
      have hdisj2 : e.val.1 ≠ f.val.2 := fun h => no_cross_shared_vertex hp hcross.1 (Or.inr (Or.inl h)) hcross
      have hdisj3 : e.val.2 ≠ f.val.1 := fun h => no_cross_shared_vertex hp hcross.1 (Or.inr (Or.inr (Or.inl h))) hcross
      have hdisj4 : e.val.2 ≠ f.val.2 := fun h => no_cross_shared_vertex hp hcross.1 (Or.inr (Or.inr (Or.inr h))) hcross
      have hlt1 : e.val.1.val < e.val.2.val := e.prop
      have hlt2 : f.val.1.val < f.val.2.val := f.prop
      have hv1 : e.val.1.val < 4 := by omega
      have hv2 : e.val.2.val < 4 := by omega
      have hv3 : f.val.1.val < 4 := by omega
      have hv4 : f.val.2.val < 4 := by omega
      have hd1 : e.val.1.val ≠ f.val.1.val := fun h => hdisj1 (Fin.ext h)
      have hd2 : e.val.1.val ≠ f.val.2.val := fun h => hdisj2 (Fin.ext h)
      have hd3 : e.val.2.val ≠ f.val.1.val := fun h => hdisj3 (Fin.ext h)
      have hd4 : e.val.2.val ≠ f.val.2.val := fun h => hdisj4 (Fin.ext h)
      have hcases : (e = e01 ∧ f = e23) ∨ (e = e23 ∧ f = e01) ∨
          (e = e02 ∧ f = e13) ∨ (e = e13 ∧ f = e02) ∨
          (e = e03 ∧ f = e12) ∨ (e = e12 ∧ f = e03) := by
        have mkE : ∀ (x : Edge75 n) (a b : Fin n) (h : a < b),
            x.val.1.val = a.val → x.val.2.val = b.val → x = ⟨(a, b), h⟩ := by
          intro x a b h ha hb; apply Subtype.ext; exact Prod.ext (Fin.ext ha) (Fin.ext hb)
        have h4vals : ∀ m : ℕ, m < 4 → m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by intro m hm; omega
        rcases h4vals _ hv1 with he1v | he1v | he1v | he1v <;>
        rcases h4vals _ hv2 with he2v | he2v | he2v | he2v <;>
        rcases h4vals _ hv3 with hf1v | hf1v | hf1v | hf1v <;>
        rcases h4vals _ hv4 with hf2v | hf2v | hf2v | hf2v <;>
        try omega
        · exact Or.inl ⟨mkE e i0 i1 _ he1v he2v, mkE f i2 i3 _ hf1v hf2v⟩
        · exact Or.inr (Or.inr (Or.inl ⟨mkE e i0 i2 _ he1v he2v, mkE f i1 i3 _ hf1v hf2v⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mkE e i0 i3 _ he1v he2v, mkE f i1 i2 _ hf1v hf2v⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mkE e i1 i2 _ he1v he2v, mkE f i0 i3 _ hf1v hf2v⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mkE e i1 i3 _ he1v he2v, mkE f i0 i2 _ hf1v hf2v⟩)))
        · exact Or.inr (Or.inl ⟨mkE e i2 i3 _ he1v he2v, mkE f i0 i1 _ hf1v hf2v⟩)
      have hsym : ∀ u v : Edge75 n, crosses75 p u v → crosses75 p v u := by
        intro u v ⟨hne, x, hxu, hxv⟩; exact ⟨hne.symm, x, hxv, hxu⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      have h13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
      have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_bad.1 (by simp [badEdge, hcross])
      · exact hne_bad.2 (by simp [badEdge, hsym _ _ hcross])
      · by_cases h1 : crosses75 p e01 e23
        · exact k4_at_most_one_crossing hp i0 i1 i2 i3 h01 h02 h03 h12 h13 h23 h1.2 hcross.2
        · exact hne_bad.1 (by simp [badEdge, h1, hcross])
      · by_cases h1 : crosses75 p e01 e23
        · exact k4_at_most_one_crossing hp i0 i1 i2 i3 h01 h02 h03 h12 h13 h23 h1.2 (hsym _ _ hcross).2
        · exact hne_bad.2 (by simp [badEdge, h1, hsym _ _ hcross])
      · by_cases h1 : crosses75 p e01 e23
        · exact k4_at_most_one_crossing hp i0 i1 i3 i2 h01 h03 h02 h13 h12 h23.symm
            (by rcases h1.2 with ⟨x, hx1, hx2⟩; exact ⟨x, hx1, by rwa [openSegment_symm]⟩) hcross.2
        · by_cases h2 : crosses75 p e02 e13
          · exact k4_at_most_one_crossing hp i0 i2 i3 i1 h02 h03 h01 h23 h12.symm h13.symm
              (by rcases h2.2 with ⟨x, hx1, hx2⟩; exact ⟨x, hx1, by rwa [openSegment_symm]⟩)
              (by rcases hcross.2 with ⟨x, hx1, hx2⟩; exact ⟨x, hx1, by rwa [openSegment_symm]⟩)
          · exact hne_bad.1 (by simp [badEdge, h1, h2])
      · by_cases h1 : crosses75 p e01 e23
        · exact k4_at_most_one_crossing hp i0 i1 i3 i2 h01 h03 h02 h13 h12 h23.symm
            (by rcases h1.2 with ⟨x, hx1, hx2⟩; exact ⟨x, hx1, by rwa [openSegment_symm]⟩) (hsym _ _ hcross).2
        · by_cases h2 : crosses75 p e02 e13
          · exact k4_at_most_one_crossing hp i0 i2 i3 i1 h02 h03 h01 h23 h12.symm h13.symm
              (by rcases h2.2 with ⟨x, hx1, hx2⟩; exact ⟨x, hx1, by rwa [openSegment_symm]⟩)
              (by rcases (hsym _ _ hcross).2 with ⟨x, hx1, hx2⟩; exact ⟨x, hx1, by rwa [openSegment_symm]⟩)
          · exact hne_bad.2 (by simp [badEdge, h1, h2])

-- Layer 2: Double-star coloring from cyclic sign matrix & strong rank condition

lemma coloring_from_cyclic_lines {n k : ℕ} {p : Fin n → Pt75} (hp : general75 p)
    (hk0 : 0 < k) (hk : 2 * k ≤ n)
    (q : Fin (2 * k) → Fin n) (hq_inj : Function.Injective q)
    (α β γ : Fin k → ℝ)
    (hsign : ∀ (i : Fin k) (j : Fin (2 * k)),
      if i.val ≤ j.val ∧ j.val < i.val + k
      then 0 < α i * (p (q j)).1 + β i * (p (q j)).2 + γ i
      else α i * (p (q j)).1 + β i * (p (q j)).2 + γ i < 0) :
    ∃ c : Edge75 n → Fin (n - k), ∀ e f, crosses75 p e f → c e ≠ c f := by
  classical
  let Q : Finset (Fin n) := Finset.univ.image q
  have hQcard : Q.card = 2 * k := by
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  let R : Finset (Fin n) := Finset.univ \ Q
  have hRcard : R.card = n - 2 * k := by
    have h1 : (Finset.univ \ Q).card = (Finset.univ : Finset (Fin n)).card - Q.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ Q)
    rw [show R = Finset.univ \ Q from rfl, h1, Finset.card_fin, hQcard]
  let eR : R ≃ Fin (n - 2 * k) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])
  have hcover : ∀ a b : Fin (2 * k), a ≠ b →
      ∃ i : Fin k,
        (a.val = i.val ∧ b.val = i.val + k) ∨
        (b.val = i.val ∧ a.val = i.val + k) ∨
        ((a.val = i.val ∨ b.val = i.val) ∧
          0 < α i * (p (q a)).1 + β i * (p (q a)).2 + γ i ∧
          0 < α i * (p (q b)).1 + β i * (p (q b)).2 + γ i) ∨
        ((a.val = i.val + k ∨ b.val = i.val + k) ∧
          α i * (p (q a)).1 + β i * (p (q a)).2 + γ i < 0 ∧
          α i * (p (q b)).1 + β i * (p (q b)).2 + γ i < 0) := by
    intro a b hab
    wlog hlt : a.val < b.val generalizing a b
    · rcases this b a hab.symm (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hab (Fin.ext h.symm))) with
        ⟨i, h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
      · exact ⟨i, Or.inr (Or.inl h)⟩
      · exact ⟨i, Or.inl h⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inl ⟨h1.symm, h3, h2⟩))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr ⟨h1.symm, h3, h2⟩))⟩
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    by_cases hdiff : b.val < a.val + k
    · by_cases ha : a.val < k
      · refine ⟨⟨a.val, ha⟩, Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, ?_, ?_⟩))⟩
        · have h := hsign ⟨a.val, ha⟩ a
          rw [ite_eq_left (by dsimp; omega)] at h; exact h
        · have h := hsign ⟨a.val, ha⟩ b
          rw [ite_eq_left (by dsimp; omega)] at h; exact h
      · refine ⟨⟨a.val - k, by omega⟩, Or.inr (Or.inr (Or.inr ⟨Or.inl (by dsimp; omega), ?_, ?_⟩))⟩
        · have h := hsign ⟨a.val - k, by omega⟩ a
          rw [ite_eq_right (by dsimp; omega)] at h; exact h
        · have h := hsign ⟨a.val - k, by omega⟩ b
          rw [ite_eq_right (by dsimp; omega)] at h; exact h
    · by_cases heq : b.val = a.val + k
      · exact ⟨⟨a.val, by omega⟩, Or.inl ⟨rfl, heq⟩⟩
      · refine ⟨⟨b.val - k, by omega⟩, Or.inr (Or.inr (Or.inr ⟨Or.inr (by dsimp; omega), ?_, ?_⟩))⟩
        · have h := hsign ⟨b.val - k, by omega⟩ a
          rw [ite_eq_right (by dsimp; omega)] at h; exact h
        · have h := hsign ⟨b.val - k, by omega⟩ b
          rw [ite_eq_right (by dsimp; omega)] at h; exact h
  let col : Edge75 n → Fin (n - k) := fun e =>
    if h1 : e.val.1 ∈ R then ⟨k + (eR ⟨e.val.1, h1⟩).val, by have := (eR ⟨e.val.1, h1⟩).isLt; omega⟩
    else if h2 : e.val.2 ∈ R then ⟨k + (eR ⟨e.val.2, h2⟩).val, by have := (eR ⟨e.val.2, h2⟩).isLt; omega⟩
    else
      have hq1 : e.val.1 ∈ Q := by simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at h1; exact h1
      have hq2 : e.val.2 ∈ Q := by simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at h2; exact h2
      let a := (Finset.mem_image.mp hq1).choose
      let b := (Finset.mem_image.mp hq2).choose
      have ha : q a = e.val.1 := (Finset.mem_image.mp hq1).choose_spec.2
      have hb : q b = e.val.2 := (Finset.mem_image.mp hq2).choose_spec.2
      have hab : a ≠ b := fun h => ne_of_lt e.prop (by rw [← ha, ← hb, h])
      let i := (hcover a b hab).choose
      ⟨i.val, by have := i.isLt; omega⟩
  refine ⟨col, ?_⟩
  intro e f hcross hcol
  by_cases he1 : e.val.1 ∈ R
  · by_cases hf1 : f.val.1 ∈ R
    · have hv : (eR ⟨e.val.1, he1⟩) = (eR ⟨f.val.1, hf1⟩) := by
        apply Fin.ext; have := congrArg Fin.val hcol; simp only [col, he1, hf1, ↓reduceDIte] at this; omega
      have hEq : e.val.1 = f.val.1 := congrArg Subtype.val (eR.injective hv)
      exact no_cross_shared_vertex hp hcross.1 (Or.inl hEq) hcross
    · by_cases hf2 : f.val.2 ∈ R
      · have hv : (eR ⟨e.val.1, he1⟩) = (eR ⟨f.val.2, hf2⟩) := by
          apply Fin.ext; have := congrArg Fin.val hcol; simp only [col, he1, hf1, hf2, ↓reduceDIte] at this; omega
        have hEq : e.val.1 = f.val.2 := congrArg Subtype.val (eR.injective hv)
        exact no_cross_shared_vertex hp hcross.1 (Or.inr (Or.inl hEq)) hcross
      · have := congrArg Fin.val hcol; simp only [col, he1, hf1, hf2, ↓reduceDIte] at this
        omega
  · by_cases he2 : e.val.2 ∈ R
    · by_cases hf1 : f.val.1 ∈ R
      · have hv : (eR ⟨e.val.2, he2⟩) = (eR ⟨f.val.1, hf1⟩) := by
          apply Fin.ext; have := congrArg Fin.val hcol; simp only [col, he1, he2, hf1, ↓reduceDIte] at this; omega
        have hEq : e.val.2 = f.val.1 := congrArg Subtype.val (eR.injective hv)
        exact no_cross_shared_vertex hp hcross.1 (Or.inr (Or.inr (Or.inl hEq))) hcross
      · by_cases hf2 : f.val.2 ∈ R
        · have hv : (eR ⟨e.val.2, he2⟩) = (eR ⟨f.val.2, hf2⟩) := by
            apply Fin.ext; have := congrArg Fin.val hcol; simp only [col, he1, he2, hf1, hf2, ↓reduceDIte] at this; omega
          have hEq : e.val.2 = f.val.2 := congrArg Subtype.val (eR.injective hv)
          exact no_cross_shared_vertex hp hcross.1 (Or.inr (Or.inr (Or.inr hEq))) hcross
        · have := congrArg Fin.val hcol; simp only [col, he1, he2, hf1, hf2, ↓reduceDIte] at this
          omega
    · by_cases hf1 : f.val.1 ∈ R
      · have := congrArg Fin.val hcol; simp only [col, he1, he2, hf1, ↓reduceDIte] at this
        omega
      · by_cases hf2 : f.val.2 ∈ R
        · have := congrArg Fin.val hcol; simp only [col, he1, he2, hf1, hf2, ↓reduceDIte] at this
          omega
        · have hq_e1 : e.val.1 ∈ Q := by simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at he1; exact he1
          have hq_e2 : e.val.2 ∈ Q := by simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at he2; exact he2
          have hq_f1 : f.val.1 ∈ Q := by simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hf1; exact hf1
          have hq_f2 : f.val.2 ∈ Q := by simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hf2; exact hf2
          set ae := (Finset.mem_image.mp hq_e1).choose
          set be := (Finset.mem_image.mp hq_e2).choose
          set af := (Finset.mem_image.mp hq_f1).choose
          set bf := (Finset.mem_image.mp hq_f2).choose
          have hae : q ae = e.val.1 := (Finset.mem_image.mp hq_e1).choose_spec.2
          have hbe : q be = e.val.2 := (Finset.mem_image.mp hq_e2).choose_spec.2
          have haf : q af = f.val.1 := (Finset.mem_image.mp hq_f1).choose_spec.2
          have hbf : q bf = f.val.2 := (Finset.mem_image.mp hq_f2).choose_spec.2
          have habe : ae ≠ be := fun h => ne_of_lt e.prop (by rw [← hae, ← hbe, h])
          have habf : af ≠ bf := fun h => ne_of_lt f.prop (by rw [← haf, ← hbf, h])
          have hie_eq : (hcover ae be habe).choose = (hcover af bf habf).choose := by
            apply Fin.ext
            have := congrArg Fin.val hcol
            simp only [col, he1, he2, hf1, hf2, ↓reduceDIte] at this
            exact this
          set ie := (hcover ae be habe).choose
          have hspec_e := (hcover ae be habe).choose_spec
          have hspec_f := (hcover af bf habf).choose_spec
          rw [← hie_eq] at hspec_f
          have no_same : ∀ x y : Fin (2 * k),
              (ae = x ∨ be = x) → (af = y ∨ bf = y) → x.val = y.val → False := by
            intro x y hx hy hxy
            have hxy' : q x = q y := congrArg q (Fin.ext hxy)
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact no_cross_shared_vertex hp hcross.1 (Or.inl (by rw [← hae, ← haf, hxy'])) hcross
            · exact no_cross_shared_vertex hp hcross.1 (Or.inr (Or.inl (by rw [← hae, ← hbf, hxy']))) hcross
            · exact no_cross_shared_vertex hp hcross.1 (Or.inr (Or.inr (Or.inl (by rw [← hbe, ← haf, hxy'])))) hcross
            · exact no_cross_shared_vertex hp hcross.1 (Or.inr (Or.inr (Or.inr (by rw [← hbe, ← hbf, hxy'])))) hcross
          rcases hspec_e with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, hp1, hp2⟩ | ⟨h1, hn1, hn2⟩ <;>
          rcases hspec_f with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, gp1, gp2⟩ | ⟨g1, gn1, gn2⟩
          · exact no_same ae af (Or.inl rfl) (Or.inl rfl) (h1.trans g1.symm)
          · exact no_same ae bf (Or.inl rfl) (Or.inr rfl) (h1.trans g1.symm)
          · rcases g1 with g1 | g1
            · exact no_same ae af (Or.inl rfl) (Or.inl rfl) (h1.trans g1.symm)
            · exact no_same ae bf (Or.inl rfl) (Or.inr rfl) (h1.trans g1.symm)
          · rcases g1 with g1 | g1
            · exact no_same be af (Or.inr rfl) (Or.inl rfl) (h2.trans g1.symm)
            · exact no_same be bf (Or.inr rfl) (Or.inr rfl) (h2.trans g1.symm)
          · exact no_same be af (Or.inr rfl) (Or.inl rfl) (h1.trans g1.symm)
          · exact no_same be bf (Or.inr rfl) (Or.inr rfl) (h1.trans g1.symm)
          · rcases g1 with g1 | g1
            · exact no_same be af (Or.inr rfl) (Or.inl rfl) (h1.trans g1.symm)
            · exact no_same be bf (Or.inr rfl) (Or.inr rfl) (h1.trans g1.symm)
          · rcases g1 with g1 | g1
            · exact no_same ae af (Or.inl rfl) (Or.inl rfl) (h2.trans g1.symm)
            · exact no_same ae bf (Or.inl rfl) (Or.inr rfl) (h2.trans g1.symm)
          · rcases h1 with h1 | h1
            · exact no_same ae af (Or.inl rfl) (Or.inl rfl) (h1.trans g1.symm)
            · exact no_same be af (Or.inr rfl) (Or.inl rfl) (h1.trans g1.symm)
          · rcases h1 with h1 | h1
            · exact no_same ae bf (Or.inl rfl) (Or.inr rfl) (h1.trans g1.symm)
            · exact no_same be bf (Or.inr rfl) (Or.inr rfl) (h1.trans g1.symm)
          · rcases h1 with h1 | h1 <;> rcases g1 with g1 | g1
            · exact no_same ae af (Or.inl rfl) (Or.inl rfl) (h1.trans g1.symm)
            · exact no_same ae bf (Or.inl rfl) (Or.inr rfl) (h1.trans g1.symm)
            · exact no_same be af (Or.inr rfl) (Or.inl rfl) (h1.trans g1.symm)
            · exact no_same be bf (Or.inr rfl) (Or.inr rfl) (h1.trans g1.symm)
          · exact no_cross_affine_sep (α ie) (β ie) (γ ie)
              (by rwa [← hae]) (by rwa [← hbe]) (by rwa [← haf]) (by rwa [← hbf]) hcross
          · rcases h1 with h1 | h1
            · exact no_same ae bf (Or.inl rfl) (Or.inr rfl) (h1.trans g2.symm)
            · exact no_same be bf (Or.inr rfl) (Or.inr rfl) (h1.trans g2.symm)
          · rcases h1 with h1 | h1
            · exact no_same ae af (Or.inl rfl) (Or.inl rfl) (h1.trans g2.symm)
            · exact no_same be af (Or.inr rfl) (Or.inl rfl) (h1.trans g2.symm)
          · exact no_cross_affine_sep (-(α ie)) (-(β ie)) (-(γ ie))
              (by rw [← hae]; linarith) (by rw [← hbe]; linarith)
              (by rw [← haf]; linarith) (by rw [← hbf]; linarith) hcross
          · rcases h1 with h1 | h1 <;> rcases g1 with g1 | g1
            · exact no_same ae af (Or.inl rfl) (Or.inl rfl) (h1.trans g1.symm)
            · exact no_same ae bf (Or.inl rfl) (Or.inr rfl) (h1.trans g1.symm)
            · exact no_same be af (Or.inr rfl) (Or.inl rfl) (h1.trans g1.symm)
            · exact no_same be bf (Or.inr rfl) (Or.inr rfl) (h1.trans g1.symm)

lemma coloring_from_strong_rank {n k : ℕ} {p : Fin n → Pt75} (hp : general75 p)
    (hk0 : 0 < k) (hk : 2 * k ≤ n)
    (A B : Fin k → Fin n)
    (hA_inj : Function.Injective A) (hB_inj : Function.Injective B)
    (hAB_disj : ∀ i j, A i ≠ B j)
    (hAA_lt : ∀ i j : Fin k, j < i → turn75 (p (B i)) (p (A i)) (p (A j)) < 0)
    (hAA_gt : ∀ i j : Fin k, i < j → 0 < turn75 (p (B i)) (p (A i)) (p (A j)))
    (hBB_lt : ∀ i j : Fin k, j < i → 0 < turn75 (p (B i)) (p (A i)) (p (B j)))
    (hBB_gt : ∀ i j : Fin k, i < j → turn75 (p (B i)) (p (A i)) (p (B j)) < 0) :
    ∃ c : Edge75 n → Fin (n - k), ∀ e f, crosses75 p e f → c e ≠ c f := by
  classical
  let q : Fin (2 * k) → Fin n := fun j =>
    if hj : j.val < k then A ⟨j.val, hj⟩ else B ⟨j.val - k, by omega⟩
  have hq_inj : Function.Injective q := by
    intro x y hxy
    dsimp [q] at hxy
    split_ifs at hxy with hx hy hy
    · have := congrArg Fin.val (hA_inj hxy); dsimp at this; exact Fin.ext this
    · exact absurd hxy (hAB_disj _ _)
    · exact absurd hxy.symm (hAB_disj _ _)
    · have := hB_inj hxy; have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
  have hline : ∀ i : Fin k, ∃ α β γ : ℝ, ∀ j : Fin (2 * k),
      if i.val ≤ j.val ∧ j.val < i.val + k
      then 0 < α * (p (q j)).1 + β * (p (q j)).2 + γ
      else α * (p (q j)).1 + β * (p (q j)).2 + γ < 0 := by
    intro i
    set a := p (A i)
    set b := p (B i)
    let dx := a.1 - b.1
    let dy := a.2 - b.2
    let mid1 := (a.1 + b.1) / 2
    let mid2 := (a.2 + b.2) / 2
    have hne : a ≠ b := fun h => hAB_disj i i (hp.1 h)
    have hDpos : 0 < dx * (a.1 - mid1) + dy * (a.2 - mid2) := by
      have hsq : 0 < dx ^ 2 + dy ^ 2 := by
        by_contra hle
        have h0 : dx ^ 2 + dy ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
        have hdx : dx = 0 := by nlinarith
        have hdy : dy = 0 := by nlinarith
        exact hne (Prod.ext (by linarith) (by linarith))
      have : dx * (a.1 - mid1) + dy * (a.2 - mid2) = (dx ^ 2 + dy ^ 2) / 2 := by
        simp only [dx, dy, mid1, mid2]; ring
      linarith
    have hDneg : dx * (b.1 - mid1) + dy * (b.2 - mid2) < 0 := by
      have : dx * (b.1 - mid1) + dy * (b.2 - mid2) = -(dx * (a.1 - mid1) + dy * (a.2 - mid2)) := by
        simp only [dx, dy, mid1, mid2]; ring
      linarith
    let S : Finset (Fin (2 * k)) := Finset.univ.filter (fun j => j.val ≠ i.val ∧ j.val ≠ i.val + k)
    let M : ℝ := 1 + S.sum (fun j => |dx * ((p (q j)).1 - mid1) + dy * ((p (q j)).2 - mid2)|)
    have hMpos : 0 < M := by
      have h0 : (0 : ℝ) ≤ S.sum (fun j => |dx * ((p (q j)).1 - mid1) + dy * ((p (q j)).2 - mid2)|) :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      show 0 < 1 + S.sum (fun j => |dx * ((p (q j)).1 - mid1) + dy * ((p (q j)).2 - mid2)|)
      linarith
    have hm_ex : ∃ m : ℝ, 0 < m ∧ ∀ j ∈ S, m ≤ |turn75 b a (p (q j))| := by
      by_cases hS : S.Nonempty
      · refine ⟨S.inf' hS (fun j => |turn75 b a (p (q j))|), ?_, fun j hj => Finset.inf'_le _ hj⟩
        rw [Finset.lt_inf'_iff]
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have hi_lt := i.isLt
        have h1 : q j ≠ A i := by
          intro h
          have hq_i : q ⟨i.val, by omega⟩ = A i := by dsimp [q]; rw [dite_eq_left hi_lt]
          have := hq_inj (h.trans hq_i.symm)
          exact hj'.1 (congrArg Fin.val this)
        have h2 : q j ≠ B i := by
          intro h
          have hq_ik : q ⟨i.val + k, by omega⟩ = B i := by
            dsimp [q]; rw [dite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
          have := hq_inj (h.trans hq_ik.symm)
          exact hj'.2 (congrArg Fin.val this)
        exact abs_pos.mpr (hp.2 (B i) (A i) (q j) (hAB_disj i i).symm (Ne.symm h2) (Ne.symm h1))
      · exact ⟨1, one_pos, fun j hj => absurd ⟨j, hj⟩ hS⟩
    rcases hm_ex with ⟨m, hmpos, hmle⟩
    let ε := m / (2 * M)
    have hεpos : 0 < ε := by positivity
    refine ⟨-dy + ε * dx, dx + ε * dy,
      dy * b.1 - dx * b.2 - ε * (dx * mid1 + dy * mid2), ?_⟩
    intro j
    have heval : (-dy + ε * dx) * (p (q j)).1 + (dx + ε * dy) * (p (q j)).2 +
        (dy * b.1 - dx * b.2 - ε * (dx * mid1 + dy * mid2)) =
        turn75 b a (p (q j)) + ε * (dx * ((p (q j)).1 - mid1) + dy * ((p (q j)).2 - mid2)) := by
      unfold turn75; simp only [dx, dy]; ring
    rw [heval]
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    by_cases hji : j.val = i.val
    · have hqj : q j = A i := by
        dsimp [q]; rw [dite_eq_left (by omega)]; exact congrArg A (Fin.ext hji)
      rw [ite_eq_left (by omega), hqj]
      have h0 : turn75 b a a = 0 := by unfold turn75; ring
      rw [h0, zero_add]; exact mul_pos hεpos hDpos
    · by_cases hjik : j.val = i.val + k
      · have hqj : q j = B i := by
          dsimp [q]; rw [dite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
        rw [ite_eq_right (by omega), hqj]
        have h0 : turn75 b a b = 0 := by unfold turn75; ring
        rw [h0, zero_add]; exact mul_neg_of_pos_of_neg hεpos hDneg
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hjik⟩
        have hDbd : |dx * ((p (q j)).1 - mid1) + dy * ((p (q j)).2 - mid2)| ≤ M := by
          have : |dx * ((p (q j)).1 - mid1) + dy * ((p (q j)).2 - mid2)| ≤
              S.sum (fun j => |dx * ((p (q j)).1 - mid1) + dy * ((p (q j)).2 - mid2)|) :=
            Finset.single_le_sum (f := fun j => |dx * ((p (q j)).1 - mid1) + dy * ((p (q j)).2 - mid2)|)
              (fun _ _ => abs_nonneg _) hjS
          show |dx * ((p (q j)).1 - mid1) + dy * ((p (q j)).2 - mid2)| ≤
              1 + S.sum (fun j => |dx * ((p (q j)).1 - mid1) + dy * ((p (q j)).2 - mid2)|)
          linarith
        have hpert : |ε * (dx * ((p (q j)).1 - mid1) + dy * ((p (q j)).2 - mid2))| <
            |turn75 b a (p (q j))| := by
          rw [abs_mul, abs_of_pos hεpos]
          have h1 : ε * |dx * ((p (q j)).1 - mid1) + dy * ((p (q j)).2 - mid2)| ≤ ε * M :=
            mul_le_mul_of_nonneg_left hDbd (le_of_lt hεpos)
          have h2 : ε * M = m / 2 := by simp only [ε]; field_simp
          have h3 := hmle j hjS
          linarith
        split_ifs with hcond
        · have hTpos : 0 < turn75 b a (p (q j)) := by
            by_cases hjk : j.val < k
            · have hqj : q j = A ⟨j.val, hjk⟩ := by dsimp [q]; rw [dite_eq_left hjk]
              rw [hqj]; exact hAA_gt i ⟨j.val, hjk⟩ (by simp [Fin.lt_def]; omega)
            · have hqj : q j = B ⟨j.val - k, by omega⟩ := by dsimp [q]; rw [dite_eq_right hjk]
              rw [hqj]; exact hBB_lt i ⟨j.val - k, by omega⟩ (by simp [Fin.lt_def]; omega)
          rw [abs_of_pos hTpos] at hpert
          have := (abs_lt.mp hpert).1
          linarith
        · have hTneg : turn75 b a (p (q j)) < 0 := by
            by_cases hjk : j.val < k
            · have hqj : q j = A ⟨j.val, hjk⟩ := by dsimp [q]; rw [dite_eq_left hjk]
              rw [hqj]; exact hAA_lt i ⟨j.val, hjk⟩ (by simp [Fin.lt_def]; omega)
            · have hqj : q j = B ⟨j.val - k, by omega⟩ := by dsimp [q]; rw [dite_eq_right hjk]
              rw [hqj]; exact hBB_gt i ⟨j.val - k, by omega⟩ (by simp [Fin.lt_def]; omega)
          rw [abs_of_neg hTneg] at hpert
          have := (abs_lt.mp hpert).2
          linarith
  exact coloring_from_cyclic_lines hp hk0 hk q hq_inj
    (fun i => (hline i).choose)
    (fun i => (hline i).choose_spec.choose)
    (fun i => (hline i).choose_spec.choose_spec.choose)
    (fun i => (hline i).choose_spec.choose_spec.choose_spec)

-- Layer 3: Erdos-Szekeres lemma
lemma erdos_szekeres {m a b : ℕ} (hm : a * b + 1 ≤ m) (f : Fin m → ℝ) :
    (∃ g : Fin (a + 1) → Fin m, StrictMono g ∧ ∀ i j, i < j → f (g i) < f (g j)) ∨
    (∃ g : Fin (b + 1) → Fin m, StrictMono g ∧ ∀ i j, i < j → f (g j) ≤ f (g i)) := by
  classical
  by_contra h
  push Not at h
  rcases h with ⟨hinc, hdec⟩
  have hlen_inc : ∀ x : Fin m, ∃ l : Fin a,
      (∃ g : Fin (l.val + 1) → Fin m, StrictMono g ∧ g ⟨l.val, by omega⟩ = x ∧
        ∀ i j, i < j → f (g i) < f (g j)) ∧
      ∀ l' : ℕ, l.val < l' → ¬ ∃ g : Fin (l' + 1) → Fin m, StrictMono g ∧ g ⟨l', by omega⟩ = x ∧
        ∀ i j, i < j → f (g i) < f (g j) := by
    intro x
    let S := (Finset.range (a + 1)).filter fun l =>
      ∃ g : Fin (l + 1) → Fin m, StrictMono g ∧ g ⟨l, by omega⟩ = x ∧
        ∀ i j, i < j → f (g i) < f (g j)
    have h0 : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun _ => x, fun i j hij => by omega, rfl, fun i j hij => by omega⟩
    let M := S.max' ⟨0, h0⟩
    have hMmem : M ∈ S := Finset.max'_mem S ⟨0, h0⟩
    have hMlt : M < a := by
      have hMle : M ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hMmem).1)
      by_contra hge
      have hMeq : M = a := by omega
      rcases (Finset.mem_filter.mp hMmem).2 with ⟨g, hgs, _, hgf⟩
      let g' : Fin (a + 1) → Fin m := fun i => g ⟨i.val, by omega⟩
      have hg's : StrictMono g' := fun i j hij => hgs hij
      rcases hinc g' hg's with ⟨i, j, hij, hnot⟩
      exact not_lt_of_ge hnot (hgf ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij)
    refine ⟨⟨M, hMlt⟩, (Finset.mem_filter.mp hMmem).2, ?_⟩
    intro l' hl' ⟨g, hgs, hgx, hgf⟩
    by_cases hla : l' < a + 1
    · have hlmem : l' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hla, g, hgs, hgx, hgf⟩
      have := Finset.le_max' S l' hlmem
      dsimp at hl'
      exact absurd this (by omega)
    · let g' : Fin (a + 1) → Fin m := fun i => g ⟨i.val, by omega⟩
      have hg's : StrictMono g' := fun i j hij => hgs hij
      rcases hinc g' hg's with ⟨i, j, hij, hnot⟩
      exact not_lt_of_ge hnot (hgf ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij)
  have hlen_dec : ∀ x : Fin m, ∃ l : Fin b,
      (∃ g : Fin (l.val + 1) → Fin m, StrictMono g ∧ g ⟨l.val, by omega⟩ = x ∧
        ∀ i j, i < j → f (g j) ≤ f (g i)) ∧
      ∀ l' : ℕ, l.val < l' → ¬ ∃ g : Fin (l' + 1) → Fin m, StrictMono g ∧ g ⟨l', by omega⟩ = x ∧
        ∀ i j, i < j → f (g j) ≤ f (g i) := by
    intro x
    let S := (Finset.range (b + 1)).filter fun l =>
      ∃ g : Fin (l + 1) → Fin m, StrictMono g ∧ g ⟨l, by omega⟩ = x ∧
        ∀ i j, i < j → f (g j) ≤ f (g i)
    have h0 : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun _ => x, fun i j hij => by omega, rfl, fun i j hij => by omega⟩
    let M := S.max' ⟨0, h0⟩
    have hMmem : M ∈ S := Finset.max'_mem S ⟨0, h0⟩
    have hMlt : M < b := by
      have hMle : M ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hMmem).1)
      by_contra hge
      have hMeq : M = b := by omega
      rcases (Finset.mem_filter.mp hMmem).2 with ⟨g, hgs, _, hgf⟩
      let g' : Fin (b + 1) → Fin m := fun i => g ⟨i.val, by omega⟩
      have hg's : StrictMono g' := fun i j hij => hgs hij
      rcases hdec g' hg's with ⟨i, j, hij, hnot⟩
      exact not_le_of_gt hnot (hgf ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij)
    refine ⟨⟨M, hMlt⟩, (Finset.mem_filter.mp hMmem).2, ?_⟩
    intro l' hl' ⟨g, hgs, hgx, hgf⟩
    by_cases hlb : l' < b + 1
    · have hlmem : l' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlb, g, hgs, hgx, hgf⟩
      have := Finset.le_max' S l' hlmem
      dsimp at hl'
      exact absurd this (by omega)
    · let g' : Fin (b + 1) → Fin m := fun i => g ⟨i.val, by omega⟩
      have hg's : StrictMono g' := fun i j hij => hgs hij
      rcases hdec g' hg's with ⟨i, j, hij, hnot⟩
      exact not_le_of_gt hnot (hgf ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij)
  let φ : Fin m → Fin a × Fin b := fun x => ((hlen_inc x).choose, (hlen_dec x).choose)
  have hcard : Fintype.card (Fin a × Fin b) < Fintype.card (Fin m) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt φ hcard with ⟨x, y, hxy, hφ⟩
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm hφ.symm (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm)
  have h1 : (hlen_inc x).choose = (hlen_inc y).choose := congrArg Prod.fst hφ
  have h2 : (hlen_dec x).choose = (hlen_dec y).choose := congrArg Prod.snd hφ
  by_cases hf : f x < f y
  · rcases (hlen_inc x).choose_spec.1 with ⟨g, hgs, hgx, hgf⟩
    let lx := (hlen_inc x).choose.val
    let g' : Fin (lx + 1 + 1) → Fin m := fun i =>
      if hi : i.val ≤ lx then g ⟨i.val, by omega⟩ else y
    have hg's : StrictMono g' := by
      intro i j hij
      dsimp [g']
      split_ifs with hi hj hj
      · exact hgs hij
      · have hle : g ⟨i.val, by omega⟩ ≤ x := by
          have := hgs.monotone (show (⟨i.val, by omega⟩ : Fin (lx + 1)) ≤ ⟨lx, by omega⟩ by exact hi)
          exact this.trans_eq hgx
        exact lt_of_le_of_lt hle hlt
      · omega
      · omega
    have hg'y : g' ⟨lx + 1, by omega⟩ = y := by dsimp [g']; split_ifs <;> omega
    have hg'f : ∀ i j, i < j → f (g' i) < f (g' j) := by
      intro i j hij
      dsimp [g']
      split_ifs with hi hj hj
      · exact hgf ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
      · by_cases hi_eq : i.val = lx
        · have hgx' : g ⟨i.val, by omega⟩ = x := by
            have : (⟨i.val, by omega⟩ : Fin (lx + 1)) = ⟨lx, by omega⟩ := Fin.ext hi_eq
            rw [this]; exact hgx
          rw [hgx']; exact hf
        · have hlti : (⟨i.val, by omega⟩ : Fin (lx + 1)) < ⟨lx, by omega⟩ := by simp [Fin.lt_def]; omega
          have h1' : f (g ⟨i.val, by omega⟩) < f x := by
            have := hgf ⟨i.val, by omega⟩ ⟨lx, by omega⟩ hlti
            rwa [hgx] at this
          exact lt_trans h1' hf
      · omega
      · omega
    exact (hlen_inc y).choose_spec.2 (lx + 1) (by rw [← h1]; omega) ⟨g', hg's, hg'y, hg'f⟩
  · have hf' : f y ≤ f x := not_lt.mp hf
    rcases (hlen_dec x).choose_spec.1 with ⟨g, hgs, hgx, hgf⟩
    let lx := (hlen_dec x).choose.val
    let g' : Fin (lx + 1 + 1) → Fin m := fun i =>
      if hi : i.val ≤ lx then g ⟨i.val, by omega⟩ else y
    have hg's : StrictMono g' := by
      intro i j hij
      dsimp [g']
      split_ifs with hi hj hj
      · exact hgs hij
      · have hle : g ⟨i.val, by omega⟩ ≤ x := by
          have := hgs.monotone (show (⟨i.val, by omega⟩ : Fin (lx + 1)) ≤ ⟨lx, by omega⟩ by exact hi)
          exact this.trans_eq hgx
        exact lt_of_le_of_lt hle hlt
      · omega
      · omega
    have hg'y : g' ⟨lx + 1, by omega⟩ = y := by dsimp [g']; split_ifs <;> omega
    have hg'f : ∀ i j, i < j → f (g' j) ≤ f (g' i) := by
      intro i j hij
      dsimp [g']
      by_cases hj : j.val ≤ lx
      · have hi : i.val ≤ lx := by omega
        rw [dite_eq_left hi, dite_eq_left hj]
        exact hgf ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
      · have hi : i.val ≤ lx := by have := j.isLt; omega
        rw [dite_eq_left hi, dite_eq_right hj]
        by_cases hi_eq : i.val = lx
        · have hgx' : g ⟨i.val, by omega⟩ = x := by
            have : (⟨i.val, by omega⟩ : Fin (lx + 1)) = ⟨lx, by omega⟩ := Fin.ext hi_eq
            rw [this]; exact hgx
          rw [hgx']; exact hf'
        · have hlti : (⟨i.val, by omega⟩ : Fin (lx + 1)) < ⟨lx, by omega⟩ := by simp [Fin.lt_def]; omega
          have h1' : f x ≤ f (g ⟨i.val, by omega⟩) := by
            have := hgf ⟨i.val, by omega⟩ ⟨lx, by omega⟩ hlti
            rwa [hgx] at this
          exact le_trans hf' h1'
    exact (hlen_dec y).choose_spec.2 (lx + 1) (by rw [← h2]; omega) ⟨g', hg's, hg'y, hg'f⟩


-- Layer 4: Minimax order statistic, simultaneous cut via IVT, and affine H-picture

lemma coloring_from_strong_rank_neg {n k : ℕ} {p : Fin n → Pt75} (hp : general75 p)
    (hk0 : 0 < k) (hk : 2 * k ≤ n)
    (A B : Fin k → Fin n)
    (hA_inj : Function.Injective A) (hB_inj : Function.Injective B)
    (hAB_disj : ∀ i j, A i ≠ B j)
    (hAA_lt : ∀ i j : Fin k, j < i → 0 < turn75 (p (B i)) (p (A i)) (p (A j)))
    (hAA_gt : ∀ i j : Fin k, i < j → turn75 (p (B i)) (p (A i)) (p (A j)) < 0)
    (hBB_lt : ∀ i j : Fin k, j < i → turn75 (p (B i)) (p (A i)) (p (B j)) < 0)
    (hBB_gt : ∀ i j : Fin k, i < j → 0 < turn75 (p (B i)) (p (A i)) (p (B j))) :
    ∃ c : Edge75 n → Fin (n - k), ∀ e f, crosses75 p e f → c e ≠ c f := by
  let rev : Fin k → Fin k := fun i => ⟨k - 1 - i.val, by omega⟩
  have hrev_inj : Function.Injective rev := by
    intro i j hij
    have := congrArg Fin.val hij
    dsimp [rev] at this
    exact Fin.ext (by omega)
  have hrev_lt : ∀ i j : Fin k, j < i → rev i < rev j := by
    intro i j hij
    change k - 1 - i.val < k - 1 - j.val
    have : j.val < i.val := hij
    omega
  exact coloring_from_strong_rank hp hk0 hk (fun i => A (rev i)) (fun i => B (rev i))
    (hA_inj.comp hrev_inj) (hB_inj.comp hrev_inj) (fun i j => hAB_disj _ _)
    (fun i j hij => hAA_gt (rev i) (rev j) (hrev_lt i j hij))
    (fun i j hij => hAA_lt (rev i) (rev j) (hrev_lt j i hij))
    (fun i j hij => hBB_gt (rev i) (rev j) (hrev_lt i j hij))
    (fun i j hij => hBB_lt (rev i) (rev j) (hrev_lt j i hij))

lemma continuous_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t => s.sup' hs (fun i => f i t)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun t => (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i => f i t)) =
        fun t => max (f a t) (s.sup' hs (fun i => f i t)) := by
      ext t
      exact Finset.sup'_cons (f := fun i => f i t) hs
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))

lemma continuous_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t => s.inf' hs (fun i => f i t)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun t => (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) (fun i => f i t)) =
        fun t => min (f a t) (s.inf' hs (fun i => f i t)) := by
      ext t
      exact Finset.inf'_cons (f := fun i => f i t) hs
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))

noncomputable def kth_val {N : ℕ} (r : ℕ) (hr : r < N) (f : Fin N → ℝ) : ℝ :=
  (Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin N))).inf'
    (by
      rw [Finset.powersetCard_nonempty]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega)
    (fun S => if hS : S.Nonempty then S.sup' hS f else 0)

lemma kth_val_continuous {N : ℕ} (r : ℕ) (hr : r < N) (F : ℝ → Fin N → ℝ)
    (hF : ∀ i, Continuous (fun t => F t i)) :
    Continuous (fun t => kth_val r hr (F t)) := by
  unfold kth_val
  refine continuous_finset_inf' _ _ _ ?_
  intro S _
  by_cases hS : S.Nonempty
  · simp only [dite_eq_left hS]
    exact continuous_finset_sup' S hS (fun i t => F t i) (fun i _ => hF i)
  · simp only [dite_eq_right hS]
    exact continuous_const

lemma kth_val_le_card {N : ℕ} (r : ℕ) (hr : r < N) (f : Fin N → ℝ) :
    r + 1 ≤ (Finset.univ.filter (fun i => f i ≤ kth_val r hr f)).card := by
  classical
  have hne : (Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin N))).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hSm, hSeq⟩ := Finset.exists_mem_eq_inf' hne
    (fun S => if hS : S.Nonempty then S.sup' hS f else 0)
  have hScard : S.card = r + 1 := (Finset.mem_powersetCard.mp hSm).2
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSsub : S ⊆ Finset.univ.filter (fun i => f i ≤ kth_val r hr f) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc f i ≤ S.sup' hSne f := Finset.le_sup' f hi
      _ = kth_val r hr f := by
          unfold kth_val
          rw [hSeq, dite_eq_left hSne]
  calc r + 1 = S.card := hScard.symm
    _ ≤ (Finset.univ.filter (fun i => f i ≤ kth_val r hr f)).card := Finset.card_le_card hSsub

lemma kth_val_lt_card {N : ℕ} (r : ℕ) (hr : r < N) (f : Fin N → ℝ) :
    (Finset.univ.filter (fun i => f i < kth_val r hr f)).card ≤ r := by
  classical
  by_contra hgt
  have hge : r + 1 ≤ (Finset.univ.filter (fun i => f i < kth_val r hr f)).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
  have hSm : S ∈ Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin N)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hle : kth_val r hr f ≤ S.sup' hSne f := by
    have h1 := Finset.inf'_le (fun T => if hT : T.Nonempty then T.sup' hT f else 0) hSm
    rw [dite_eq_left hSne] at h1
    exact h1
  have hlt : S.sup' hSne f < kth_val r hr f := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    exact (Finset.mem_filter.mp (hSsub hi)).2
  linarith

lemma kth_val_lt_of_card_lt {N : ℕ} (r : ℕ) (hr : r < N) (f : Fin N → ℝ) (c : ℝ)
    (hc : r + 1 ≤ (Finset.univ.filter (fun i => f i < c)).card) :
    kth_val r hr f < c := by
  classical
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hc
  have hSm : S ∈ Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin N)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hle : kth_val r hr f ≤ S.sup' hSne f := by
    have h1 := Finset.inf'_le (fun T => if hT : T.Nonempty then T.sup' hT f else 0) hSm
    rw [dite_eq_left hSne] at h1
    exact h1
  have hlt : S.sup' hSne f < c := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    exact (Finset.mem_filter.mp (hSsub hi)).2
  linarith

lemma kth_val_gt_of_card_gt {N : ℕ} (r : ℕ) (hr : r < N) (f : Fin N → ℝ) (c : ℝ)
    (hc : N - r ≤ (Finset.univ.filter (fun i => c < f i)).card) :
    c < kth_val r hr f := by
  classical
  unfold kth_val
  rw [Finset.lt_inf'_iff]
  intro S hSm
  have hScard : S.card = r + 1 := (Finset.mem_powersetCard.mp hSm).2
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [dite_eq_left hSne]
  have hinter : (S ∩ Finset.univ.filter (fun i => c < f i)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint S (Finset.univ.filter (fun i => c < f i)) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hle : (S ∪ Finset.univ.filter (fun i => c < f i)).card ≤ N := by
      calc (S ∪ Finset.univ.filter (fun i => c < f i)).card
          ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N := by simp
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  obtain ⟨i, hi⟩ := hinter
  have hiS : i ∈ S := (Finset.mem_inter.mp hi).1
  have hic : c < f i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
  exact lt_of_lt_of_le hic (Finset.le_sup' f hiS)

lemma exists_distinct_y_shear {n : ℕ} (p : Fin n → Pt75) (hp : general75 p) :
    ∃ lam : ℝ, ∀ i j : Fin n, i ≠ j →
      (p i).2 + lam * (p i).1 ≠ (p j).2 + lam * (p j).1 := by
  classical
  let bad : Finset ℝ :=
    (Finset.univ.product Finset.univ).image fun ij : Fin n × Fin n =>
      if (p ij.1).1 = (p ij.2).1 then 0
      else -((p ij.1).2 - (p ij.2).2) / ((p ij.1).1 - (p ij.2).1)
  let lam : ℝ := (if h : bad.Nonempty then bad.max' h else 0) + 1
  have hlam : lam ∉ bad := by
    intro hmem
    have hne : bad.Nonempty := ⟨lam, hmem⟩
    have hle : lam ≤ bad.max' hne := Finset.le_max' bad lam hmem
    simp only [lam, dite_eq_left hne] at hle
    linarith
  refine ⟨lam, ?_⟩
  intro i j hij heq
  by_cases hx : (p i).1 = (p j).1
  · have hy : (p i).2 = (p j).2 := by rw [hx] at heq; linarith
    exact hij (hp.1 (Prod.ext hx hy))
  · have hdx : (p i).1 - (p j).1 ≠ 0 := sub_ne_zero.mpr hx
    have hlam_eq : lam = -((p i).2 - (p j).2) / ((p i).1 - (p j).1) := by
      rw [eq_div_iff hdx]
      linarith
    apply hlam
    rw [hlam_eq]
    refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    simp [hx]

lemma sort_fin_strict {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i j, i ≠ j → y i ≠ y j) :
    ∃ ord : Fin n ≃ Fin n, ∀ i j : Fin n, i < j → y (ord i) < y (ord j) := by
  classical
  let S : Finset ℝ := Finset.univ.image y
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ (fun i j h => by by_contra hne; exact hy i j hne h)]
    simp
  let emb : Fin n ↪o ℝ := S.orderEmbOfFin hScard
  have hmem : ∀ k : Fin n, ∃ i : Fin n, y i = emb k := by
    intro k
    have hk : emb k ∈ S := Finset.orderEmbOfFin_mem S hScard k
    exact (Finset.mem_image.mp hk).imp (fun i hi => hi.2)
  let f : Fin n → Fin n := fun k => (hmem k).choose
  have hf_eq : ∀ k, y (f k) = emb k := fun k => (hmem k).choose_spec
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply emb.injective
    rw [← hf_eq a, ← hf_eq b, hab]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ?_⟩
  intro i j hij
  dsimp
  rw [hf_eq i, hf_eq j]
  exact emb.strictMono hij

lemma sort_finset_by_x_aux {n : ℕ} (q : Fin n → Pt75) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      ∃ ord : Fin k → Fin n,
        (∀ i, ord i ∈ S) ∧ Function.Injective ord ∧
        (∀ i j : Fin k, i < j → (q (ord i)).1 ≤ (q (ord j)).1) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro S hScard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S (fun v => (q v).1) hSne
    have hcard' : (S.erase a).card = k := by
      rw [Finset.card_erase_of_mem haS, hScard]; omega
    obtain ⟨ord', hmem', hinj', hmono'⟩ := ih (S.erase a) hcard'
    let ord : Fin (k + 1) → Fin n := fun i =>
      if h0 : i.val = 0 then a else ord' ⟨i.val - 1, by omega⟩
    refine ⟨ord, ?_, ?_, ?_⟩
    · intro i
      dsimp [ord]
      split_ifs with h0
      · exact haS
      · exact Finset.mem_of_mem_erase (hmem' _)
    · intro i j hij
      dsimp [ord] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact absurd hij (Finset.ne_of_mem_erase (hmem' _)).symm
      · exact absurd hij (Finset.ne_of_mem_erase (hmem' _))
      · have := congrArg Fin.val (hinj' hij); dsimp at this; exact Fin.ext (by omega)
    · intro i j hij
      have hij' : i.val < j.val := hij
      dsimp [ord]
      split_ifs with hi hj hj
      · omega
      · exact hamin _ (Finset.mem_of_mem_erase (hmem' _))
      · omega
      · exact hmono' ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
          (by change i.val - 1 < j.val - 1; omega)

lemma sort_finset_by_x {n : ℕ} (q : Fin n → Pt75) (S : Finset (Fin n)) :
    ∃ ord : Fin S.card → Fin n,
      (∀ i, ord i ∈ S) ∧ Function.Injective ord ∧
      (∀ i j : Fin S.card, i < j → (q (ord i)).1 ≤ (q (ord j)).1) :=
  sort_finset_by_x_aux q S.card S rfl

-- Layer 5: Step 2, Step 3, and main theorem

lemma step3_ascending {n m : ℕ} {q : Fin n → Pt75} (hq : general75 q) (hm : 2 ≤ m)
    (cstar : ℝ)
    (hy_inj : ∀ i j : Fin n, i ≠ j → (q i).2 ≠ (q j).2)
    (Rseq : Fin (2 * m + 1) → Fin n)
    (hRx : ∀ i j : Fin (2 * m + 1), i < j → (q (Rseq i)).1 ≤ (q (Rseq j)).1)
    (hRy : ∀ i j : Fin (2 * m + 1), i < j → (q (Rseq i)).2 < (q (Rseq j)).2)
    (hRc : ∀ i, cstar ≤ (q (Rseq i)).1)
    (hRy0 : ∀ i, (q (Rseq i)).2 ≤ 0)
    (B1 : Finset (Fin n)) (hB1card : m ^ 2 + 1 ≤ B1.card)
    (hB1x : ∀ b ∈ B1, (q b).1 ≤ cstar)
    (hB1y : ∀ b ∈ B1, 0 ≤ (q b).2) :
    ∃ A B : Fin (m + 1) → Fin n,
      Function.Injective A ∧ Function.Injective B ∧ (∀ i j, A i ≠ B j) ∧
      (∀ i j : Fin (m + 1), j < i → turn75 (q (B i)) (q (A i)) (q (A j)) < 0) ∧
      (∀ i j : Fin (m + 1), i < j → 0 < turn75 (q (B i)) (q (A i)) (q (A j))) ∧
      (∀ i j : Fin (m + 1), j < i → 0 < turn75 (q (B i)) (q (A i)) (q (B j))) ∧
      (∀ i j : Fin (m + 1), i < j → turn75 (q (B i)) (q (A i)) (q (B j)) < 0) := by
  have hR_inj : Function.Injective Rseq := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · have := hRy i j h; rw [hij] at this; linarith
    · exact h
    · have := hRy j i h; rw [hij] at this; linarith
  let im : Fin (2 * m + 1) := ⟨m, by omega⟩
  let x0 : ℝ := (q (Rseq im)).1
  let y0 : ℝ := (q (Rseq im)).2
  have hx0_gt : cstar < x0 := by
    by_contra hle
    have hle' : x0 ≤ cstar := not_lt.mp hle
    let i0 : Fin (2 * m + 1) := ⟨0, by omega⟩
    let i1 : Fin (2 * m + 1) := ⟨1, by omega⟩
    have h01 : i0 < i1 := by change (0 : ℕ) < 1; omega
    have h1m : i1 < im := by change (1 : ℕ) < m; omega
    have h0m : i0 < im := lt_trans h01 h1m
    have hx0e : (q (Rseq i0)).1 = cstar := le_antisymm ((hRx i0 im h0m).trans hle') (hRc i0)
    have hx1e : (q (Rseq i1)).1 = cstar := le_antisymm ((hRx i1 im h1m).trans hle') (hRc i1)
    have hxme : (q (Rseq im)).1 = cstar := le_antisymm hle' (hRc im)
    have ht0 : turn75 (q (Rseq i0)) (q (Rseq i1)) (q (Rseq im)) = 0 := by
      unfold turn75; rw [hx0e, hx1e, hxme]; ring
    exact hq.2 (Rseq i0) (Rseq i1) (Rseq im)
      (fun h => ne_of_lt h01 (hR_inj h))
      (fun h => ne_of_lt h0m (hR_inj h))
      (fun h => ne_of_lt h1m (hR_inj h)) ht0
  have hy0_lt : y0 < 0 := by
    have hlt : im < ⟨2 * m, by omega⟩ := by change m < 2 * m; omega
    exact lt_of_lt_of_le (hRy im ⟨2 * m, by omega⟩ hlt) (hRy0 ⟨2 * m, by omega⟩)
  have hdisj_RB : ∀ i (b : Fin n), b ∈ B1 → Rseq i ≠ b := by
    intro i b hb heq
    have hy_eq : (q b).2 = 0 := le_antisymm (heq ▸ hRy0 i) (hB1y b hb)
    have hx_eq : (q (Rseq i)).1 = cstar := le_antisymm (heq ▸ hB1x b hb) (hRc i)
    have hi_last : i = ⟨2 * m, by omega⟩ := by
      by_contra hne
      have hlt : i < ⟨2 * m, by omega⟩ := lt_of_le_of_ne (by change i.val ≤ 2 * m; omega) hne
      have hy1 := hRy i ⟨2 * m, by omega⟩ hlt
      have hy2 := hRy0 ⟨2 * m, by omega⟩
      rw [heq, hy_eq] at hy1
      linarith
    have hle : x0 ≤ (q (Rseq i)).1 := by
      rw [hi_last]
      exact hRx im ⟨2 * m, by omega⟩ (by change m < 2 * m; omega)
    linarith
  obtain ⟨bOrd, hbMem, hbInj, hbMono⟩ := sort_finset_by_x q B1
  let f : Fin B1.card → ℝ := fun i => ((q (bOrd i)).2 - y0) / ((q (bOrd i)).1 - x0)
  have hES := erdos_szekeres (m := B1.card) (a := m) (b := m) (by nlinarith) f
  have hAA_sign : ∀ (A : Fin (m + 1) → Fin n) (B : Fin (m + 1) → Fin n),
      (∀ i, ∃ idx, A i = Rseq idx) →
      (∀ i j, i < j → (q (A i)).1 ≤ (q (A j)).1 ∧ (q (A i)).2 < (q (A j)).2) →
      (∀ i, B i ∈ B1) →
      (∀ i j : Fin (m + 1), j < i → turn75 (q (B i)) (q (A i)) (q (A j)) < 0) ∧
      (∀ i j : Fin (m + 1), i < j → 0 < turn75 (q (B i)) (q (A i)) (q (A j))) := by
    intro A B hA_in hA_ord hB_in
    have hAB_ne : ∀ i j, A i ≠ B j := by
      intro i j
      rcases hA_in i with ⟨idx, hidx⟩
      rw [hidx]
      exact hdisj_RB idx (B j) (hB_in j)
    have hB_y_gt : ∀ i j, (q (A i)).2 < (q (B j)).2 := by
      intro i j
      rcases hA_in i with ⟨idx, hidx⟩
      have h1 : (q (A i)).2 ≤ 0 := hidx ▸ hRy0 idx
      have h2 : 0 ≤ (q (B j)).2 := hB1y (B j) (hB_in j)
      exact lt_of_le_of_ne (le_trans h1 h2) (hy_inj (A i) (B j) (hAB_ne i j))
    have hB_x_le : ∀ i j, (q (B j)).1 ≤ (q (A i)).1 := by
      intro i j
      rcases hA_in i with ⟨idx, hidx⟩
      exact le_trans (hB1x (B j) (hB_in j)) (hidx ▸ hRc idx)
    constructor
    · intro i j hij
      have ⟨hdx, hdy⟩ := hA_ord j i hij
      have hbx := hB_x_le i i
      have hby := hB_y_gt i i
      have hle : turn75 (q (B i)) (q (A i)) (q (A j)) ≤ 0 := by
        have hcalc : turn75 (q (B i)) (q (A i)) (q (A j)) =
            ((q (A i)).1 - (q (B i)).1) * ((q (A j)).2 - (q (A i)).2) -
            ((q (A i)).2 - (q (B i)).2) * ((q (A j)).1 - (q (A i)).1) := by unfold turn75; ring
        rw [hcalc]
        nlinarith
      exact lt_of_le_of_ne hle (hq.2 (B i) (A i) (A j)
        (hAB_ne i i).symm (hAB_ne j i).symm (fun h => by rw [h] at hdy; linarith))
    · intro i j hij
      have ⟨hdx, hdy⟩ := hA_ord i j hij
      have hbx := hB_x_le i i
      have hby := hB_y_gt i i
      have hge : 0 ≤ turn75 (q (B i)) (q (A i)) (q (A j)) := by
        have hcalc : turn75 (q (B i)) (q (A i)) (q (A j)) =
            ((q (A i)).1 - (q (B i)).1) * ((q (A j)).2 - (q (A i)).2) -
            ((q (A i)).2 - (q (B i)).2) * ((q (A j)).1 - (q (A i)).1) := by unfold turn75; ring
        rw [hcalc]
        nlinarith
      exact lt_of_le_of_ne hge (Ne.symm (hq.2 (B i) (A i) (A j)
        (hAB_ne i i).symm (hAB_ne j i).symm (fun h => by rw [h] at hdy; linarith)))
  rcases hES with ⟨g, hg_mono, hg_inc⟩ | ⟨g, hg_mono, hg_dec⟩
  · -- Case 1: slope increasing -> pair B with R2 = {Rseq m, ..., Rseq (2m)}
    let A : Fin (m + 1) → Fin n := fun i => Rseq ⟨m + i.val, by omega⟩
    let B : Fin (m + 1) → Fin n := fun i => bOrd (g i)
    have hA_inj : Function.Injective A := fun i j hij => by
      have := congrArg Fin.val (hR_inj hij); dsimp at this; exact Fin.ext (by omega)
    have hB_inj : Function.Injective B := hbInj.comp hg_mono.injective
    have hAB_disj : ∀ i j, A i ≠ B j := fun i j => hdisj_RB _ _ (hbMem _)
    have ⟨hAA_lt, hAA_gt⟩ := hAA_sign A B (fun i => ⟨⟨m + i.val, by omega⟩, rfl⟩)
      (fun i j hij => by
        have hij' : i.val < j.val := hij
        exact ⟨hRx _ _ (by change m + i.val < m + j.val; omega),
               hRy _ _ (by change m + i.val < m + j.val; omega)⟩)
      (fun i => hbMem _)
    have hturn_pos : ∀ i j k : Fin (m + 1), i < j → 0 < turn75 (q (B i)) (q (B j)) (q (A k)) := by
      intro i j k hij
      have hbi_x : (q (B i)).1 ≤ cstar := hB1x _ (hbMem _)
      have hbj_x : (q (B j)).1 ≤ cstar := hB1x _ (hbMem _)
      have hbi_y : 0 ≤ (q (B i)).2 := hB1y _ (hbMem _)
      have hbj_y : 0 ≤ (q (B j)).2 := hB1y _ (hbMem _)
      have hbx_le : (q (B i)).1 ≤ (q (B j)).1 := hbMono _ _ (hg_mono hij)
      have hdx_i : (q (B i)).1 - x0 < 0 := by linarith
      have hdx_j : (q (B j)).1 - x0 < 0 := by linarith
      have hfi_lt : f (g i) < f (g j) := hg_inc i j hij
      have h1 : f (g j) * ((q (B j)).1 - x0) = (q (B j)).2 - y0 :=
        div_mul_cancel₀ _ (ne_of_lt hdx_j)
      have h2 : f (g i) * ((q (B i)).1 - x0) = (q (B i)).2 - y0 :=
        div_mul_cancel₀ _ (ne_of_lt hdx_i)
      have hturn_x0 : 0 < turn75 (q (B i)) (q (B j)) (q (Rseq im)) := by
        have hcalc : turn75 (q (B i)) (q (B j)) (q (Rseq im)) =
            ((q (B i)).1 - x0) * ((q (B j)).1 - x0) * (f (g j) - f (g i)) := by
          unfold turn75; dsimp [x0, y0] at h1 h2 ⊢
          nlinarith
        have hmul_pos : 0 < ((q (B i)).1 - x0) * ((q (B j)).1 - x0) :=
          mul_pos_of_neg_of_neg hdx_i hdx_j
        rw [hcalc]
        nlinarith
      have hfj_neg : f (g j) < 0 := div_neg_of_pos_of_neg (by linarith) hdx_j
      have hby_lt : (q (B j)).2 < (q (B i)).2 := by
        have ha : f (g j) * ((q (B i)).1 - x0) < f (g i) * ((q (B i)).1 - x0) := by nlinarith
        have hb : f (g j) * ((q (B j)).1 - x0) ≤ f (g j) * ((q (B i)).1 - x0) := by nlinarith
        linarith
      have hAx_ge : x0 ≤ (q (A k)).1 := by
        by_cases hk0 : k.val = 0
        · have : (⟨m + k.val, by omega⟩ : Fin (2 * m + 1)) = im := Fin.ext (by dsimp [im]; omega)
          dsimp [A, x0]; rw [this]
        · exact hRx im ⟨m + k.val, by omega⟩ (by change m < m + k.val; omega)
      have hAy_ge : y0 ≤ (q (A k)).2 := by
        by_cases hk0 : k.val = 0
        · have : (⟨m + k.val, by omega⟩ : Fin (2 * m + 1)) = im := Fin.ext (by dsimp [im]; omega)
          dsimp [A, y0]; rw [this]
        · exact le_of_lt (hRy im ⟨m + k.val, by omega⟩ (by change m < m + k.val; omega))
      have hcalc : turn75 (q (B i)) (q (B j)) (q (A k)) =
          turn75 (q (B i)) (q (B j)) (q (Rseq im)) +
          ((q (B j)).1 - (q (B i)).1) * ((q (A k)).2 - y0) -
          ((q (B j)).2 - (q (B i)).2) * ((q (A k)).1 - x0) := by
        unfold turn75; dsimp [x0, y0]; ring
      rw [hcalc]
      nlinarith
    refine ⟨A, B, hA_inj, hB_inj, hAB_disj, hAA_lt, hAA_gt, ?_, ?_⟩
    · intro i j hij
      have h1 := hturn_pos j i i hij
      have h2 : turn75 (q (B i)) (q (A i)) (q (B j)) = turn75 (q (B j)) (q (B i)) (q (A i)) := by
        unfold turn75; ring
      linarith
    · intro i j hij
      have h1 := hturn_pos i j i hij
      have h2 : turn75 (q (B i)) (q (A i)) (q (B j)) = -turn75 (q (B i)) (q (B j)) (q (A i)) := by
        unfold turn75; ring
      linarith
  · -- Case 2: slope decreasing -> pair reversed B with R1 = {Rseq 0, ..., Rseq m}
    let A : Fin (m + 1) → Fin n := fun i => Rseq ⟨i.val, by omega⟩
    let B : Fin (m + 1) → Fin n := fun i => bOrd (g ⟨m - i.val, by omega⟩)
    have hA_inj : Function.Injective A := fun i j hij => by
      have := congrArg Fin.val (hR_inj hij); dsimp at this; exact Fin.ext (by omega)
    have hB_inj : Function.Injective B := fun i j hij => by
      have := congrArg Fin.val (hg_mono.injective (hbInj hij)); dsimp at this; exact Fin.ext (by omega)
    have hAB_disj : ∀ i j, A i ≠ B j := fun i j => hdisj_RB _ _ (hbMem _)
    have ⟨hAA_lt, hAA_gt⟩ := hAA_sign A B (fun i => ⟨⟨i.val, by omega⟩, rfl⟩)
      (fun i j hij => by
        have hij' : i.val < j.val := hij
        exact ⟨hRx _ _ (by change i.val < j.val; omega),
               hRy _ _ (by change i.val < j.val; omega)⟩)
      (fun i => hbMem _)
    have hturn_neg : ∀ (u v : Fin (m + 1)) (k : Fin (m + 1)), u < v →
        turn75 (q (bOrd (g u))) (q (bOrd (g v))) (q (A k)) < 0 := by
      intro u v k huv
      have hbu_x : (q (bOrd (g u))).1 ≤ cstar := hB1x _ (hbMem _)
      have hbv_x : (q (bOrd (g v))).1 ≤ cstar := hB1x _ (hbMem _)
      have hbu_y : 0 ≤ (q (bOrd (g u))).2 := hB1y _ (hbMem _)
      have hbv_y : 0 ≤ (q (bOrd (g v))).2 := hB1y _ (hbMem _)
      have hbx_le : (q (bOrd (g u))).1 ≤ (q (bOrd (g v))).1 := hbMono _ _ (hg_mono huv)
      have hdx_u : (q (bOrd (g u))).1 - x0 < 0 := by linarith
      have hdx_v : (q (bOrd (g v))).1 - x0 < 0 := by linarith
      have hfv_le : f (g v) ≤ f (g u) := hg_dec u v huv
      have h1 : f (g v) * ((q (bOrd (g v))).1 - x0) = (q (bOrd (g v))).2 - y0 :=
        div_mul_cancel₀ _ (ne_of_lt hdx_v)
      have h2 : f (g u) * ((q (bOrd (g u))).1 - x0) = (q (bOrd (g u))).2 - y0 :=
        div_mul_cancel₀ _ (ne_of_lt hdx_u)
      have hturn_x0 : turn75 (q (bOrd (g u))) (q (bOrd (g v))) (q (Rseq im)) < 0 := by
        have hcalc : turn75 (q (bOrd (g u))) (q (bOrd (g v))) (q (Rseq im)) =
            ((q (bOrd (g u))).1 - x0) * ((q (bOrd (g v))).1 - x0) * (f (g v) - f (g u)) := by
          unfold turn75; dsimp [x0, y0] at h1 h2 ⊢
          nlinarith
        have hmul_pos : 0 < ((q (bOrd (g u))).1 - x0) * ((q (bOrd (g v))).1 - x0) :=
          mul_pos_of_neg_of_neg hdx_u hdx_v
        have hle : turn75 (q (bOrd (g u))) (q (bOrd (g v))) (q (Rseq im)) ≤ 0 := by
          rw [hcalc]; nlinarith
        exact lt_of_le_of_ne hle (hq.2 (bOrd (g u)) (bOrd (g v)) (Rseq im)
          (fun h => ne_of_lt huv (hg_mono.injective (hbInj h)))
          (hdisj_RB im _ (hbMem _)).symm
          (hdisj_RB im _ (hbMem _)).symm)
      have hAx_le : (q (A k)).1 ≤ x0 := by
        by_cases hkm : k.val = m
        · have : (⟨k.val, by omega⟩ : Fin (2 * m + 1)) = im := Fin.ext (by dsimp [im]; omega)
          dsimp [A, x0]; rw [this]
        · exact hRx ⟨k.val, by omega⟩ im (by change k.val < m; have := k.isLt; omega)
      have hAy_le : (q (A k)).2 ≤ y0 := by
        by_cases hkm : k.val = m
        · have : (⟨k.val, by omega⟩ : Fin (2 * m + 1)) = im := Fin.ext (by dsimp [im]; omega)
          dsimp [A, y0]; rw [this]
        · exact le_of_lt (hRy ⟨k.val, by omega⟩ im (by change k.val < m; have := k.isLt; omega))
      by_cases hby : (q (bOrd (g v))).2 ≤ (q (bOrd (g u))).2
      · have hcalc : turn75 (q (bOrd (g u))) (q (bOrd (g v))) (q (A k)) =
            turn75 (q (bOrd (g u))) (q (bOrd (g v))) (q (Rseq im)) +
            ((q (bOrd (g v))).1 - (q (bOrd (g u))).1) * ((q (A k)).2 - y0) -
            ((q (bOrd (g v))).2 - (q (bOrd (g u))).2) * ((q (A k)).1 - x0) := by
          unfold turn75; dsimp [x0, y0]; ring
        rw [hcalc]
        nlinarith
      · have hby' : (q (bOrd (g u))).2 < (q (bOrd (g v))).2 := not_le.mp hby
        have hAx_ge : cstar ≤ (q (A k)).1 := hRc ⟨k.val, by omega⟩
        have hle : turn75 (q (bOrd (g u))) (q (bOrd (g v))) (q (A k)) ≤ 0 := by
          have hcalc : turn75 (q (bOrd (g u))) (q (bOrd (g v))) (q (A k)) =
              ((q (bOrd (g v))).1 - (q (bOrd (g u))).1) * ((q (A k)).2 - (q (bOrd (g v))).2) -
              ((q (bOrd (g v))).2 - (q (bOrd (g u))).2) * ((q (A k)).1 - (q (bOrd (g v))).1) := by
            unfold turn75; ring
          rw [hcalc]
          nlinarith
        exact lt_of_le_of_ne hle (hq.2 (bOrd (g u)) (bOrd (g v)) (A k)
          (fun h => ne_of_lt huv (hg_mono.injective (hbInj h)))
          (hdisj_RB _ _ (hbMem _)).symm
          (hdisj_RB _ _ (hbMem _)).symm)
    refine ⟨A, B, hA_inj, hB_inj, hAB_disj, hAA_lt, hAA_gt, ?_, ?_⟩
    · intro i j hij
      have hij' : j.val < i.val := hij
      have h1 := hturn_neg ⟨m - i.val, by omega⟩ ⟨m - j.val, by omega⟩ i
        (by change m - i.val < m - j.val; omega)
      have h2 : turn75 (q (B i)) (q (A i)) (q (B j)) =
          -turn75 (q (bOrd (g ⟨m - i.val, by omega⟩))) (q (bOrd (g ⟨m - j.val, by omega⟩))) (q (A i)) := by
        unfold turn75; dsimp [B]; ring
      linarith
    · intro i j hij
      have hij' : i.val < j.val := hij
      have h1 := hturn_neg ⟨m - j.val, by omega⟩ ⟨m - i.val, by omega⟩ i
        (by change m - j.val < m - i.val; omega)
      have h2 : turn75 (q (B i)) (q (A i)) (q (B j)) =
          turn75 (q (bOrd (g ⟨m - j.val, by omega⟩))) (q (bOrd (g ⟨m - i.val, by omega⟩))) (q (A i)) := by
        unfold turn75; dsimp [B]; ring
      linarith

lemma strong_rank_of_h_picture {n m : ℕ} {q : Fin n → Pt75} (hq : general75 q) (hm : 2 ≤ m)
    (cstar dstar : ℝ)
    (hy_inj : ∀ i j : Fin n, i ≠ j → (q i).2 ≠ (q j).2)
    (B1 B2 R : Finset (Fin n))
    (hB1card : m ^ 2 + 1 ≤ B1.card) (hB2card : m ^ 2 + 1 ≤ B2.card) (hRcard : 4 * m ^ 2 + 1 ≤ R.card)
    (hB1x : ∀ b ∈ B1, (q b).1 ≤ cstar) (hB1y : ∀ b ∈ B1, 0 ≤ (q b).2)
    (hB2x : ∀ b ∈ B2, dstar ≤ (q b).1) (hB2y : ∀ b ∈ B2, 0 ≤ (q b).2)
    (hRx : ∀ r ∈ R, cstar ≤ (q r).1 ∧ (q r).1 ≤ dstar)
    (hRy : ∀ r ∈ R, (q r).2 ≤ 0) :
    (∃ A B : Fin (m + 1) → Fin n,
      Function.Injective A ∧ Function.Injective B ∧ (∀ i j, A i ≠ B j) ∧
      (∀ i j : Fin (m + 1), j < i → turn75 (q (B i)) (q (A i)) (q (A j)) < 0) ∧
      (∀ i j : Fin (m + 1), i < j → 0 < turn75 (q (B i)) (q (A i)) (q (A j))) ∧
      (∀ i j : Fin (m + 1), j < i → 0 < turn75 (q (B i)) (q (A i)) (q (B j))) ∧
      (∀ i j : Fin (m + 1), i < j → turn75 (q (B i)) (q (A i)) (q (B j)) < 0)) ∨
    (∃ A B : Fin (m + 1) → Fin n,
      Function.Injective A ∧ Function.Injective B ∧ (∀ i j, A i ≠ B j) ∧
      (∀ i j : Fin (m + 1), j < i → 0 < turn75 (q (B i)) (q (A i)) (q (A j))) ∧
      (∀ i j : Fin (m + 1), i < j → turn75 (q (B i)) (q (A i)) (q (A j)) < 0) ∧
      (∀ i j : Fin (m + 1), j < i → turn75 (q (B i)) (q (A i)) (q (B j)) < 0) ∧
      (∀ i j : Fin (m + 1), i < j → 0 < turn75 (q (B i)) (q (A i)) (q (B j)))) := by
  obtain ⟨rOrd, hrMem, hrInj, hrMono⟩ := sort_finset_by_x q R
  have hES := erdos_szekeres (m := R.card) (a := 2 * m) (b := 2 * m) (by nlinarith)
    (fun i => (q (rOrd i)).2)
  rcases hES with ⟨g, hg_mono, hg_inc⟩ | ⟨g, hg_mono, hg_dec⟩
  · left
    exact step3_ascending hq hm cstar hy_inj (fun i => rOrd (g i))
      (fun i j hij => hrMono _ _ (hg_mono hij))
      (fun i j hij => hg_inc i j hij)
      (fun i => (hRx _ (hrMem _)).1)
      (fun i => hRy _ (hrMem _))
      B1 hB1card hB1x hB1y
  · right
    let q' : Fin n → Pt75 := fun i => (-(q i).1, (q i).2)
    have hq'_turn : ∀ a b c : Fin n, turn75 (q' a) (q' b) (q' c) = -turn75 (q a) (q b) (q c) := by
      intro a b c; unfold turn75; dsimp [q']; ring
    have hq' : general75 q' := by
      refine ⟨fun a b h => hq.1 (Prod.ext
        (by have h1 := congrArg Prod.fst h; dsimp [q'] at h1; linarith)
        (by have h2 := congrArg Prod.snd h; dsimp [q'] at h2; exact h2)),
        fun a b c hab hac hbc ht => ?_⟩
      rw [hq'_turn] at ht
      exact hq.2 a b c hab hac hbc (by linarith)
    let Rseq' : Fin (2 * m + 1) → Fin n := fun i => rOrd (g ⟨2 * m - i.val, by omega⟩)
    obtain ⟨A, B, hA, hB, hAB, h1, h2, h3, h4⟩ := step3_ascending hq' hm (-dstar)
      (fun i j hij => hy_inj i j hij) Rseq'
      (fun i j hij => by
        have hij' : i.val < j.val := hij
        dsimp [q', Rseq']
        have hlt : (⟨2 * m - j.val, by omega⟩ : Fin (2 * m + 1)) < ⟨2 * m - i.val, by omega⟩ := by
          change 2 * m - j.val < 2 * m - i.val; omega
        have := hrMono _ _ (hg_mono hlt)
        linarith)
      (fun i j hij => by
        have hij' : i.val < j.val := hij
        dsimp [q', Rseq']
        have hlt : (⟨2 * m - j.val, by omega⟩ : Fin (2 * m + 1)) < ⟨2 * m - i.val, by omega⟩ := by
          change 2 * m - j.val < 2 * m - i.val; omega
        have hle := hg_dec _ _ hlt
        exact lt_of_le_of_ne hle (hy_inj _ _ (fun h => ne_of_lt hlt (hg_mono.injective (hrInj h.symm)))))
      (fun i => by dsimp [q', Rseq']; linarith [(hRx _ (hrMem (g ⟨2 * m - i.val, by omega⟩))).2])
      (fun i => hRy _ (hrMem _))
      B2 hB2card
      (fun b hb => by dsimp [q']; linarith [hB2x b hb])
      (fun b hb => hB2y b hb)
    refine ⟨A, B, hA, hB, hAB, ?_, ?_, ?_, ?_⟩
    · intro i j hij; have := h1 i j hij; rw [hq'_turn] at this; linarith
    · intro i j hij; have := h2 i j hij; rw [hq'_turn] at this; linarith
    · intro i j hij; have := h3 i j hij; rw [hq'_turn] at this; linarith
    · intro i j hij; have := h4 i j hij; rw [hq'_turn] at this; linarith

lemma enough75_large (n m : ℕ) (hm : 2 ≤ m) (hn : 12 * m ^ 2 + 1 ≤ n) :
    enough75 n (n - (m + 1)) := by
  classical
  intro p hp
  have hm_pos : 0 < m + 1 := by omega
  have h2k : 2 * (m + 1) ≤ n := by nlinarith
  obtain ⟨lam, hlam⟩ := exists_distinct_y_shear p hp
  let p1 : Fin n → Pt75 := fun i => ((p i).1, (p i).2 + lam * (p i).1)
  have hp1_turn : ∀ a b c, turn75 (p1 a) (p1 b) (p1 c) = turn75 (p a) (p b) (p c) := by
    intro a b c; unfold turn75; dsimp [p1]; ring
  have hp1 : general75 p1 := ⟨fun a b h => hp.1 (Prod.ext
    (by have h1 := congrArg Prod.fst h; dsimp [p1] at h1; exact h1)
    (by have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp [p1] at h1 h2; rw [h1] at h2; linarith)),
    fun a b c hab hac hbc ht => hp.2 a b c hab hac hbc (by rw [← hp1_turn]; exact ht)⟩
  obtain ⟨ord, hord⟩ := sort_fin_strict (fun i => (p1 i).2) hlam
  let p0 : Fin n := ord ⟨6 * m ^ 2, by nlinarith⟩
  let p2 : Fin n → Pt75 := fun i => ((p1 i).1 - (p1 p0).1, (p1 i).2 - (p1 p0).2)
  have hp2_turn : ∀ a b c, turn75 (p2 a) (p2 b) (p2 c) = turn75 (p a) (p b) (p c) := by
    intro a b c; rw [← hp1_turn]; unfold turn75; dsimp [p2]; ring
  have hp2 : general75 p2 := ⟨fun a b h => hp1.1 (Prod.ext
    (by have h1 := congrArg Prod.fst h; dsimp [p2] at h1; linarith)
    (by have h2 := congrArg Prod.snd h; dsimp [p2] at h2; linarith)),
    fun a b c hab hac hbc ht => hp.2 a b c hab hac hbc (by rw [← hp2_turn]; exact ht)⟩
  have hp2_y_inj : ∀ i j : Fin n, i ≠ j → (p2 i).2 ≠ (p2 j).2 := by
    intro i j hij h
    dsimp [p2] at h
    exact hlam i j hij (by linarith)
  have hp2_p0 : p2 p0 = (0, 0) := Prod.ext (by simp [p2]) (by simp [p2])
  let N : ℕ := 6 * m ^ 2 + 1
  have hrm : m ^ 2 < N := by dsimp [N]; nlinarith
  let uIdx : Fin N → Fin n := fun j => ord ⟨6 * m ^ 2 + j.val, by dsimp [N] at j; nlinarith [j.isLt]⟩
  let dIdx : Fin N → Fin n := fun j => ord ⟨j.val, by dsimp [N] at j; nlinarith [j.isLt]⟩
  have huIdx_inj : Function.Injective uIdx := fun a b h => by
    have := congrArg Fin.val (ord.injective h); dsimp at this; exact Fin.ext (by omega)
  have hdIdx_inj : Function.Injective dIdx := fun a b h => by
    have := congrArg Fin.val (ord.injective h); dsimp at this; exact Fin.ext (by omega)
  have hu_pos : ∀ j : Fin N, 0 < j.val → 0 < (p2 (uIdx j)).2 := by
    intro j hj
    have hlt : (⟨6 * m ^ 2, by nlinarith⟩ : Fin n) < ⟨6 * m ^ 2 + j.val, by dsimp [N] at j; nlinarith [j.isLt]⟩ := by
      change 6 * m ^ 2 < 6 * m ^ 2 + j.val; omega
    have := hord _ _ hlt
    dsimp [p2, uIdx, p0]; linarith
  have hu_nonneg : ∀ j : Fin N, 0 ≤ (p2 (uIdx j)).2 := by
    intro j
    by_cases hj : j.val = 0
    · have : uIdx j = p0 := by dsimp [uIdx, p0]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [this, hp2_p0]
    · exact le_of_lt (hu_pos j (by omega))
  have hd_neg : ∀ j : Fin N, j.val < 6 * m ^ 2 → (p2 (dIdx j)).2 < 0 := by
    intro j hj
    have hlt : (⟨j.val, by dsimp [N] at j; nlinarith [j.isLt]⟩ : Fin n) < ⟨6 * m ^ 2, by nlinarith⟩ := by
      change j.val < 6 * m ^ 2; omega
    have := hord _ _ hlt
    dsimp [p2, dIdx, p0]; linarith
  have hd_nonpos : ∀ j : Fin N, (p2 (dIdx j)).2 ≤ 0 := by
    intro j
    by_cases hj : j.val = 6 * m ^ 2
    · have : dIdx j = p0 := by dsimp [dIdx, p0]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [this, hp2_p0]
    · exact le_of_lt (hd_neg j (by dsimp [N] at j; omega))
  let cU : ℝ → ℝ := fun t => kth_val (m ^ 2) hrm (fun j => (p2 (uIdx j)).1 + t * (p2 (uIdx j)).2)
  let cD : ℝ → ℝ := fun t => kth_val (m ^ 2) hrm (fun j => (p2 (dIdx j)).1 + t * (p2 (dIdx j)).2)
  have hcU_cont : Continuous cU :=
    kth_val_continuous (m ^ 2) hrm _ (fun j => continuous_const.add (continuous_id.mul continuous_const))
  have hcD_cont : Continuous cD :=
    kth_val_continuous (m ^ 2) hrm _ (fun j => continuous_const.add (continuous_id.mul continuous_const))
  have hne_n : (Finset.univ : Finset (Fin n)).Nonempty := ⟨p0, Finset.mem_univ _⟩
  let T : ℝ := 1 + Finset.univ.sup' hne_n (fun i =>
    if (p2 i).2 = 0 then 0 else |(p2 i).1| / |(p2 i).2|)
  have hT_pos : 0 < T := by
    have h0 : 0 ≤ Finset.univ.sup' hne_n (fun i =>
        if (p2 i).2 = 0 then 0 else |(p2 i).1| / |(p2 i).2|) := by
      have h1 := Finset.le_sup' (fun i => if (p2 i).2 = 0 then 0 else |(p2 i).1| / |(p2 i).2|)
        (Finset.mem_univ p0)
      rw [hp2_p0] at h1
      simp only [ite_true] at h1
      exact h1
    linarith
  have hT_bound : ∀ i : Fin n, (p2 i).2 ≠ 0 → |(p2 i).1| < T * |(p2 i).2| := by
    intro i hi
    have hle : |(p2 i).1| / |(p2 i).2| ≤ T - 1 := by
      have h1 := Finset.le_sup' (fun k => if (p2 k).2 = 0 then 0 else |(p2 k).1| / |(p2 k).2|)
        (Finset.mem_univ i)
      rw [ite_eq_right hi] at h1
      dsimp [T]; linarith
    have habs : 0 < |(p2 i).2| := abs_pos.mpr hi
    have hmul : |(p2 i).1| ≤ (T - 1) * |(p2 i).2| := (div_le_iff₀ habs).mp hle
    nlinarith
  have hcard_u_pos : (Finset.univ.filter (fun j : Fin N => 0 < j.val)).card = 6 * m ^ 2 := by
    have hcompl : Finset.univ.filter (fun j : Fin N => 0 < j.val) =
        Finset.univ \ {⟨0, by dsimp [N]; omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      Finset.card_singleton]; rfl
  have hcard_d_lt : (Finset.univ.filter (fun j : Fin N => j.val < 6 * m ^ 2)).card = 6 * m ^ 2 := by
    have hcompl : Finset.univ.filter (fun j : Fin N => j.val < 6 * m ^ 2) =
        Finset.univ \ {⟨6 * m ^ 2, by dsimp [N]; omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_singleton, Fin.ext_iff]; have := j.isLt; dsimp [N] at this; omega
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      Finset.card_singleton]; rfl
  have hcU_negT : cU (-T) < 0 := by
    apply kth_val_lt_of_card_lt (m ^ 2) hrm _ 0
    have hsub : (Finset.univ.filter (fun j : Fin N => 0 < j.val)) ⊆
        Finset.univ.filter (fun j : Fin N => (p2 (uIdx j)).1 + -T * (p2 (uIdx j)).2 < 0) := by
      intro j hj
      have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
      have hy : 0 < (p2 (uIdx j)).2 := hu_pos j hjpos
      have hb := hT_bound (uIdx j) (ne_of_gt hy)
      rw [abs_of_pos hy] at hb
      have hx : (p2 (uIdx j)).1 ≤ |(p2 (uIdx j)).1| := le_abs_self _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    calc m ^ 2 + 1 ≤ 6 * m ^ 2 := by nlinarith
      _ = (Finset.univ.filter (fun j : Fin N => 0 < j.val)).card := hcard_u_pos.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcD_negT : 0 < cD (-T) := by
    apply kth_val_gt_of_card_gt (m ^ 2) hrm _ 0
    have hsub : (Finset.univ.filter (fun j : Fin N => j.val < 6 * m ^ 2)) ⊆
        Finset.univ.filter (fun j : Fin N => 0 < (p2 (dIdx j)).1 + -T * (p2 (dIdx j)).2) := by
      intro j hj
      have hjlt : j.val < 6 * m ^ 2 := (Finset.mem_filter.mp hj).2
      have hy : (p2 (dIdx j)).2 < 0 := hd_neg j hjlt
      have hb := hT_bound (dIdx j) (ne_of_lt hy)
      rw [abs_of_neg hy] at hb
      have hx : -|(p2 (dIdx j)).1| ≤ (p2 (dIdx j)).1 := neg_abs_le _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    have hNle : N - m ^ 2 ≤ 6 * m ^ 2 := by
      have hm1 : 1 ≤ m ^ 2 := by nlinarith
      dsimp [N]; omega
    calc N - m ^ 2 ≤ 6 * m ^ 2 := hNle
      _ = (Finset.univ.filter (fun j : Fin N => j.val < 6 * m ^ 2)).card := hcard_d_lt.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcU_posT : 0 < cU T := by
    apply kth_val_gt_of_card_gt (m ^ 2) hrm _ 0
    have hsub : (Finset.univ.filter (fun j : Fin N => 0 < j.val)) ⊆
        Finset.univ.filter (fun j : Fin N => 0 < (p2 (uIdx j)).1 + T * (p2 (uIdx j)).2) := by
      intro j hj
      have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
      have hy : 0 < (p2 (uIdx j)).2 := hu_pos j hjpos
      have hb := hT_bound (uIdx j) (ne_of_gt hy)
      rw [abs_of_pos hy] at hb
      have hx : -|(p2 (uIdx j)).1| ≤ (p2 (uIdx j)).1 := neg_abs_le _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    have hNle : N - m ^ 2 ≤ 6 * m ^ 2 := by
      have hm1 : 1 ≤ m ^ 2 := by nlinarith
      dsimp [N]; omega
    calc N - m ^ 2 ≤ 6 * m ^ 2 := hNle
      _ = (Finset.univ.filter (fun j : Fin N => 0 < j.val)).card := hcard_u_pos.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcD_posT : cD T < 0 := by
    apply kth_val_lt_of_card_lt (m ^ 2) hrm _ 0
    have hsub : (Finset.univ.filter (fun j : Fin N => j.val < 6 * m ^ 2)) ⊆
        Finset.univ.filter (fun j : Fin N => (p2 (dIdx j)).1 + T * (p2 (dIdx j)).2 < 0) := by
      intro j hj
      have hjlt : j.val < 6 * m ^ 2 := (Finset.mem_filter.mp hj).2
      have hy : (p2 (dIdx j)).2 < 0 := hd_neg j hjlt
      have hb := hT_bound (dIdx j) (ne_of_lt hy)
      rw [abs_of_neg hy] at hb
      have hx : (p2 (dIdx j)).1 ≤ |(p2 (dIdx j)).1| := le_abs_self _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    calc m ^ 2 + 1 ≤ 6 * m ^ 2 := by nlinarith
      _ = (Finset.univ.filter (fun j : Fin N => j.val < 6 * m ^ 2)).card := hcard_d_lt.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hivt : (0 : ℝ) ∈ Set.Icc (cU (-T) - cD (-T)) (cU T - cD T) := ⟨by linarith, by linarith⟩
  obtain ⟨tstar, _, htstar⟩ := intermediate_value_Icc (by linarith : -T ≤ T)
    (hcU_cont.sub hcD_cont).continuousOn hivt
  have hce : cU tstar = cD tstar := by
    have ht : cU tstar - cD tstar = 0 := htstar
    linarith
  let p3 : Fin n → Pt75 := fun i => ((p2 i).1 + tstar * (p2 i).2, (p2 i).2)
  have hp3_turn : ∀ a b c, turn75 (p3 a) (p3 b) (p3 c) = turn75 (p a) (p b) (p c) := by
    intro a b c; rw [← hp2_turn]; unfold turn75; dsimp [p3]; ring
  have hp3 : general75 p3 := ⟨fun a b h => hp2.1 (Prod.ext
    (by have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp [p3] at h1 h2; rw [h2] at h1; linarith)
    (by have h2 := congrArg Prod.snd h; dsimp [p3] at h2; exact h2)),
    fun a b c hab hac hbc ht => hp.2 a b c hab hac hbc (by rw [← hp3_turn]; exact ht)⟩
  let cstar : ℝ := cU tstar
  let dU : ℝ := -kth_val (m ^ 2) hrm (fun j => -(p3 (uIdx j)).1)
  let dD : ℝ := -kth_val (m ^ 2) hrm (fun j => -(p3 (dIdx j)).1)
  have hcard_mid : ∀ (idx : Fin N → Fin n) (hidx : Function.Injective idx) (dval : ℝ),
      (Finset.univ.filter (fun j : Fin N => (p3 (idx j)).1 < cstar)).card ≤ m ^ 2 →
      (Finset.univ.filter (fun j : Fin N => dval < (p3 (idx j)).1)).card ≤ m ^ 2 →
      4 * m ^ 2 + 1 ≤ ((Finset.univ.image idx).filter
        (fun v => cstar ≤ (p3 v).1 ∧ (p3 v).1 ≤ dval)).card := by
    intro idx hidx dval hlt hgt
    have h1 : (Finset.univ.filter (fun j : Fin N => cstar ≤ (p3 (idx j)).1 ∧ (p3 (idx j)).1 ≤ dval)).card =
        ((Finset.univ.image idx).filter (fun v => cstar ≤ (p3 v).1 ∧ (p3 v).1 ≤ dval)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hidx]
    rw [← h1]
    have hcov : (Finset.univ : Finset (Fin N)) ⊆
        (Finset.univ.filter (fun j : Fin N => (p3 (idx j)).1 < cstar)) ∪
        ((Finset.univ.filter (fun j : Fin N => dval < (p3 (idx j)).1)) ∪
         (Finset.univ.filter (fun j : Fin N => cstar ≤ (p3 (idx j)).1 ∧ (p3 (idx j)).1 ≤ dval))) := by
      intro j _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hlt1 : (p3 (idx j)).1 < cstar
      · exact Or.inl hlt1
      · by_cases hgt1 : dval < (p3 (idx j)).1
        · exact Or.inr (Or.inl hgt1)
        · exact Or.inr (Or.inr ⟨not_lt.mp hlt1, not_lt.mp hgt1⟩)
    have hle := Finset.card_le_card hcov
    have hu1 := Finset.card_union_le
      (Finset.univ.filter (fun j : Fin N => (p3 (idx j)).1 < cstar))
      ((Finset.univ.filter (fun j : Fin N => dval < (p3 (idx j)).1)) ∪
       (Finset.univ.filter (fun j : Fin N => cstar ≤ (p3 (idx j)).1 ∧ (p3 (idx j)).1 ≤ dval)))
    have hu2 := Finset.card_union_le
      (Finset.univ.filter (fun j : Fin N => dval < (p3 (idx j)).1))
      (Finset.univ.filter (fun j : Fin N => cstar ≤ (p3 (idx j)).1 ∧ (p3 (idx j)).1 ≤ dval))
    have huniv : (Finset.univ : Finset (Fin N)).card = 6 * m ^ 2 + 1 := by
      simp [N]
    rw [huniv] at hle
    omega
  have hB_left : ∀ (idx : Fin N → Fin n) (hidx : Function.Injective idx),
      m ^ 2 + 1 ≤ (Finset.univ.filter (fun j : Fin N => (p3 (idx j)).1 ≤ cstar)).card →
      m ^ 2 + 1 ≤ ((Finset.univ.image idx).filter (fun v => (p3 v).1 ≤ cstar)).card := by
    intro idx hidx h
    rw [Finset.filter_image, Finset.card_image_of_injective _ hidx]
    exact h
  have hB_right : ∀ (idx : Fin N → Fin n) (hidx : Function.Injective idx) (dval : ℝ),
      m ^ 2 + 1 ≤ (Finset.univ.filter (fun j : Fin N => dval ≤ (p3 (idx j)).1)).card →
      m ^ 2 + 1 ≤ ((Finset.univ.image idx).filter (fun v => dval ≤ (p3 v).1)).card := by
    intro idx hidx dval h
    rw [Finset.filter_image, Finset.card_image_of_injective _ hidx]
    exact h
  have hu_le_c : m ^ 2 + 1 ≤ (Finset.univ.filter (fun j : Fin N => (p3 (uIdx j)).1 ≤ cstar)).card :=
    kth_val_le_card (m ^ 2) hrm (fun j => (p3 (uIdx j)).1)
  have hu_lt_c : (Finset.univ.filter (fun j : Fin N => (p3 (uIdx j)).1 < cstar)).card ≤ m ^ 2 :=
    kth_val_lt_card (m ^ 2) hrm (fun j => (p3 (uIdx j)).1)
  have hd_le_c : m ^ 2 + 1 ≤ (Finset.univ.filter (fun j : Fin N => (p3 (dIdx j)).1 ≤ cstar)).card := by
    have h := kth_val_le_card (m ^ 2) hrm (fun j => (p3 (dIdx j)).1)
    have hc : kth_val (m ^ 2) hrm (fun j => (p3 (dIdx j)).1) = cstar := hce.symm
    rwa [hc] at h
  have hd_lt_c : (Finset.univ.filter (fun j : Fin N => (p3 (dIdx j)).1 < cstar)).card ≤ m ^ 2 := by
    have h := kth_val_lt_card (m ^ 2) hrm (fun j => (p3 (dIdx j)).1)
    have hc : kth_val (m ^ 2) hrm (fun j => (p3 (dIdx j)).1) = cstar := hce.symm
    rwa [hc] at h
  have hu_ge_dU : m ^ 2 + 1 ≤ (Finset.univ.filter (fun j : Fin N => dU ≤ (p3 (uIdx j)).1)).card := by
    have h := kth_val_le_card (m ^ 2) hrm (fun j => -(p3 (uIdx j)).1)
    have hfeq : Finset.univ.filter (fun j : Fin N => -(p3 (uIdx j)).1 ≤ kth_val (m ^ 2) hrm (fun j => -(p3 (uIdx j)).1)) =
        Finset.univ.filter (fun j : Fin N => dU ≤ (p3 (uIdx j)).1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, dU]; constructor <;> intro h1 <;> linarith
    rwa [hfeq] at h
  have hu_gt_dU : (Finset.univ.filter (fun j : Fin N => dU < (p3 (uIdx j)).1)).card ≤ m ^ 2 := by
    have h := kth_val_lt_card (m ^ 2) hrm (fun j => -(p3 (uIdx j)).1)
    have hfeq : Finset.univ.filter (fun j : Fin N => -(p3 (uIdx j)).1 < kth_val (m ^ 2) hrm (fun j => -(p3 (uIdx j)).1)) =
        Finset.univ.filter (fun j : Fin N => dU < (p3 (uIdx j)).1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, dU]; constructor <;> intro h1 <;> linarith
    rwa [hfeq] at h
  have hd_ge_dD : m ^ 2 + 1 ≤ (Finset.univ.filter (fun j : Fin N => dD ≤ (p3 (dIdx j)).1)).card := by
    have h := kth_val_le_card (m ^ 2) hrm (fun j => -(p3 (dIdx j)).1)
    have hfeq : Finset.univ.filter (fun j : Fin N => -(p3 (dIdx j)).1 ≤ kth_val (m ^ 2) hrm (fun j => -(p3 (dIdx j)).1)) =
        Finset.univ.filter (fun j : Fin N => dD ≤ (p3 (dIdx j)).1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, dD]; constructor <;> intro h1 <;> linarith
    rwa [hfeq] at h
  have hd_gt_dD : (Finset.univ.filter (fun j : Fin N => dD < (p3 (dIdx j)).1)).card ≤ m ^ 2 := by
    have h := kth_val_lt_card (m ^ 2) hrm (fun j => -(p3 (dIdx j)).1)
    have hfeq : Finset.univ.filter (fun j : Fin N => -(p3 (dIdx j)).1 < kth_val (m ^ 2) hrm (fun j => -(p3 (dIdx j)).1)) =
        Finset.univ.filter (fun j : Fin N => dD < (p3 (dIdx j)).1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, dD]; constructor <;> intro h1 <;> linarith
    rwa [hfeq] at h
  by_cases hd_cmp : dD ≤ dU
  · -- Case A: dD ≤ dU -> U gives B1, B2; D gives R
    have hd_gt_dU : (Finset.univ.filter (fun j : Fin N => dU < (p3 (dIdx j)).1)).card ≤ m ^ 2 := by
      calc (Finset.univ.filter (fun j : Fin N => dU < (p3 (dIdx j)).1)).card
          ≤ (Finset.univ.filter (fun j : Fin N => dD < (p3 (dIdx j)).1)).card :=
            Finset.card_le_card (fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; linarith)
        _ ≤ m ^ 2 := hd_gt_dD
    have hsr := strong_rank_of_h_picture hp3 hm cstar dU hp2_y_inj
      ((Finset.univ.image uIdx).filter (fun v => (p3 v).1 ≤ cstar))
      ((Finset.univ.image uIdx).filter (fun v => dU ≤ (p3 v).1))
      ((Finset.univ.image dIdx).filter (fun v => cstar ≤ (p3 v).1 ∧ (p3 v).1 ≤ dU))
      (hB_left uIdx huIdx_inj hu_le_c)
      (hB_right uIdx huIdx_inj dU hu_ge_dU)
      (hcard_mid dIdx hdIdx_inj dU hd_lt_c hd_gt_dU)
      (fun b hb => (Finset.mem_filter.mp hb).2)
      (fun b hb => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
        exact hu_nonneg j)
      (fun b hb => (Finset.mem_filter.mp hb).2)
      (fun b hb => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
        exact hu_nonneg j)
      (fun r hr => (Finset.mem_filter.mp hr).2)
      (fun r hr => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
        exact hd_nonpos j)
    rcases hsr with ⟨A, B, hA, hB, hAB, h1, h2, h3, h4⟩ | ⟨A, B, hA, hB, hAB, h1, h2, h3, h4⟩
    · exact coloring_from_strong_rank hp hm_pos h2k A B hA hB hAB
        (fun i j hij => by rw [← hp3_turn]; exact h1 i j hij)
        (fun i j hij => by rw [← hp3_turn]; exact h2 i j hij)
        (fun i j hij => by rw [← hp3_turn]; exact h3 i j hij)
        (fun i j hij => by rw [← hp3_turn]; exact h4 i j hij)
    · exact coloring_from_strong_rank_neg hp hm_pos h2k A B hA hB hAB
        (fun i j hij => by rw [← hp3_turn]; exact h1 i j hij)
        (fun i j hij => by rw [← hp3_turn]; exact h2 i j hij)
        (fun i j hij => by rw [← hp3_turn]; exact h3 i j hij)
        (fun i j hij => by rw [← hp3_turn]; exact h4 i j hij)
  · -- Case B: dU < dD -> reflect y -> -y so D gives B1, B2 and U gives R
    have hd_lt : dU ≤ dD := le_of_lt (not_le.mp hd_cmp)
    have hu_gt_dD : (Finset.univ.filter (fun j : Fin N => dD < (p3 (uIdx j)).1)).card ≤ m ^ 2 := by
      calc (Finset.univ.filter (fun j : Fin N => dD < (p3 (uIdx j)).1)).card
          ≤ (Finset.univ.filter (fun j : Fin N => dU < (p3 (uIdx j)).1)).card :=
            Finset.card_le_card (fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; linarith)
        _ ≤ m ^ 2 := hu_gt_dU
    let p4 : Fin n → Pt75 := fun i => ((p3 i).1, -(p3 i).2)
    have hp4_turn : ∀ a b c, turn75 (p4 a) (p4 b) (p4 c) = -turn75 (p a) (p b) (p c) := by
      intro a b c; rw [← hp3_turn]; unfold turn75; dsimp [p4]; ring
    have hp4 : general75 p4 := ⟨fun a b h => hp3.1 (Prod.ext
      (by have h1 := congrArg Prod.fst h; dsimp [p4] at h1; exact h1)
      (by have h2 := congrArg Prod.snd h; dsimp [p4] at h2; linarith)),
      fun a b c hab hac hbc ht => hp.2 a b c hab hac hbc (by rw [hp4_turn] at ht; linarith)⟩
    have hp4_y_inj : ∀ i j : Fin n, i ≠ j → (p4 i).2 ≠ (p4 j).2 := by
      intro i j hij h; dsimp [p4] at h; exact hp2_y_inj i j hij (by dsimp [p3] at h; linarith)
    have hsr := strong_rank_of_h_picture hp4 hm cstar dD hp4_y_inj
      ((Finset.univ.image dIdx).filter (fun v => (p3 v).1 ≤ cstar))
      ((Finset.univ.image dIdx).filter (fun v => dD ≤ (p3 v).1))
      ((Finset.univ.image uIdx).filter (fun v => cstar ≤ (p3 v).1 ∧ (p3 v).1 ≤ dD))
      (hB_left dIdx hdIdx_inj hd_le_c)
      (hB_right dIdx hdIdx_inj dD hd_ge_dD)
      (hcard_mid uIdx huIdx_inj dD hu_lt_c hu_gt_dD)
      (fun b hb => (Finset.mem_filter.mp hb).2)
      (fun b hb => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
        dsimp [p4, p3]; linarith [hd_nonpos j])
      (fun b hb => (Finset.mem_filter.mp hb).2)
      (fun b hb => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
        dsimp [p4, p3]; linarith [hd_nonpos j])
      (fun r hr => (Finset.mem_filter.mp hr).2)
      (fun r hr => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
        dsimp [p4, p3]; linarith [hu_nonneg j])
    rcases hsr with ⟨A, B, hA, hB, hAB, h1, h2, h3, h4⟩ | ⟨A, B, hA, hB, hAB, h1, h2, h3, h4⟩
    · exact coloring_from_strong_rank_neg hp hm_pos h2k A B hA hB hAB
        (fun i j hij => by have := h1 i j hij; rw [hp4_turn] at this; linarith)
        (fun i j hij => by have := h2 i j hij; rw [hp4_turn] at this; linarith)
        (fun i j hij => by have := h3 i j hij; rw [hp4_turn] at this; linarith)
        (fun i j hij => by have := h4 i j hij; rw [hp4_turn] at this; linarith)
    · exact coloring_from_strong_rank hp hm_pos h2k A B hA hB hAB
        (fun i j hij => by have := h1 i j hij; rw [hp4_turn] at this; linarith)
        (fun i j hij => by have := h2 i j hij; rw [hp4_turn] at this; linarith)
        (fun i j hij => by have := h3 i j hij; rw [hp4_turn] at this; linarith)
        (fun i j hij => by have := h4 i j hij; rw [hp4_turn] at this; linarith)

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  by_cases h0 : n = 0
  · subst h0
    refine ⟨0, enough75_zero, ?_⟩
    simp
  · by_cases h3 : n ≤ 3
    · refine ⟨n - 1, enough75_pred n (by omega), ?_⟩
      have hn1 : (1 : ℕ) ≤ n := by omega
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn1, Nat.cast_one]
      rw [hcast]
      have hsq : Real.sqrt ((n : ℝ) / 12) ≤ 1 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        have : (n : ℝ) ≤ 3 := by exact_mod_cast h3
        linarith
      linarith
    · by_cases h48 : n ≤ 48
      · refine ⟨n - 2, enough75_four n (by omega), ?_⟩
        have hn2 : (2 : ℕ) ≤ n := by omega
        have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub hn2]; norm_num
        rw [hcast]
        have hsq : Real.sqrt ((n : ℝ) / 12) ≤ 2 := by
          rw [Real.sqrt_le_iff]
          refine ⟨by norm_num, ?_⟩
          have : (n : ℝ) ≤ 48 := by exact_mod_cast h48
          linarith
        linarith
      · let m : ℕ := Nat.sqrt ((n - 1) / 12)
        have hm2 : 2 ≤ m := by
          have h4 : 4 ≤ (n - 1) / 12 := by omega
          have hsq : 2 ^ 2 ≤ (n - 1) / 12 := by omega
          exact (Nat.le_sqrt).mpr hsq
        have h12m : 12 * m ^ 2 + 1 ≤ n := by
          have hsq : m ^ 2 ≤ (n - 1) / 12 := by
            simpa [sq] using Nat.sqrt_le ((n - 1) / 12)
          omega
        have hn_le : n ≤ 12 * (m + 1) ^ 2 := by
          have hlt : (n - 1) / 12 < (m + 1) ^ 2 := by
            simpa [sq] using Nat.lt_succ_sqrt ((n - 1) / 12)
          omega
        refine ⟨n - (m + 1), enough75_large n m hm2 h12m, ?_⟩
        have hle_n : m + 1 ≤ n := by nlinarith
        have hcast : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - ((m + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hle_n]
        rw [hcast]
        have hsq : Real.sqrt ((n : ℝ) / 12) ≤ ((m + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          have hnr : (n : ℝ) ≤ 12 * (((m + 1 : ℕ) : ℝ) ^ 2) := by
            exact_mod_cast hn_le
          linarith
        linarith
