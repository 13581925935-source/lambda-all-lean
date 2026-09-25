/-
# T2 层2：有限截断 S₄ = 0 的代数核心

**数学内容**（对应路线A定理1的有限形式）：
涡旋拉伸四次积分 S₄ ∝ ⟨ω, S·ω⟩|ω|² 的被积函数是 5 个因子的乘积，
每个因子的 Fourier 支撑都 ⊆ supp(ω̂)（Biot–Savart 与应变张量保持支撑）。
"环面平均" = 乘积的零模 Fourier 系数。若 ω̂ 支撑 ⊆ Λ_o（全奇模式），
则 5 个全奇向量之和不可能为零分量地成立（五奇数之和必奇 ≠ 0），
故零模系数 = 0，即 S₄ = 0。

**本文件的抽象层次**：不做任何分析（core 无测度论、无大运算符）。
将 Fourier 系数建模为有限支撑函数 `FC`（支撑用 List 表示），
乘法 = 卷积（和式用自定义 `sumL`），"平均" = 零模系数。
证明的定理：五个 Λ_o 支撑系数函数的任意乘积的零模系数为零
（`five_mul_zero_mode_eq_zero`）。解析桥接（环面积分 = 零模系数，
标准正交性）是标准 Fourier 分析，见分析文档。

**与 T1 的关系**：全部奇偶算术复用 `LambdaAll.lean` 的闭包引理
（系数卷积支撑的奇偶归约 = 格点加法的奇偶归约，结构完全同构）。

**公理**：本文件使用 Classical（三标准公理 propext, Quot.sound,
Classical.choice）；无 sorry、无自定义公理。

**与 DNS 的联系（W56）**：此定理刻画的是"精确 Λ_o 支撑"的理想情形；
W56 发现浮点舍入会播种混合模式并指数放大（不稳定不变量，
破格阈值 |ω|≈150-180），即数值上该代数结构是"不稳定"的——
但正则性不受影响（本定理的物理含义是拉伸项的结构性消失，
而 DNS 显示泄漏后自阻挫机制仍有效）。
-/

import Init
import LambdaAll

namespace LambdaAll

/-! ## 自定义有限求和（core 无大运算符） -/

def sumL : List Int → Int := List.foldr (· + ·) 0

@[simp] theorem sumL_nil : sumL [] = 0 := rfl

@[simp] theorem sumL_cons (a : Int) (l : List Int) :
    sumL (a :: l) = a + sumL l := rfl

theorem sumL_eq_zero {l : List Int} (h : ∀ x ∈ l, x = 0) : sumL l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem exists_ne_zero_of_sumL_ne_zero {l : List Int}
    (h : sumL l ≠ 0) : ∃ x ∈ l, x ≠ 0 := by
  refine Classical.byContradiction (fun hcon => ?_)
  refine h (sumL_eq_zero (fun x hx => ?_))
  refine Classical.byContradiction (fun hx0 => hcon ⟨x, hx, hx0⟩)

/-! ## 点态运算（与 `addP` 配套） -/

def subP (k p : Int × Int × Int) : Int × Int × Int :=
  (k.1 - p.1, k.2.1 - p.2.1, k.2.2 - p.2.2)

theorem addP_subP (k p : Int × Int × Int) : addP p (subP k p) = k := by
  obtain ⟨k1, k2, k3⟩ := k
  obtain ⟨p1, p2, p3⟩ := p
  show (p1 + (k1 - p1), p2 + (k2 - p2), p3 + (k3 - p3)) = (k1, k2, k3)
  have h1 : p1 + (k1 - p1) = k1 := by omega
  have h2 : p2 + (k2 - p2) = k2 := by omega
  have h3 : p3 + (k3 - p3) = k3 := by omega
  rw [h1, h2, h3]

theorem eq_addP_of_subP_eq {k p q : Int × Int × Int}
    (h : subP k p = q) : k = addP p q := by
  subst h
  exact (addP_subP k p).symm

/-! ## 有限支撑 Fourier 系数 -/

/-- Fourier 系数：有限支撑的格点函数（`supp` 是支撑的超集估计）。 -/
structure FC where
  c : (Int × Int × Int) → Int
  supp : List (Int × Int × Int)
  zero_outside : ∀ k, k ∉ supp → c k = 0

namespace FC

/-- 卷积乘法的系数。 -/
def mulC (f g : FC) (k : Int × Int × Int) : Int :=
  sumL (f.supp.map (fun p => f.c p * g.c (subP k p)))

/-- 卷积乘法的支撑估计：⊆ {p + q | p ∈ supp f, q ∈ supp g}。 -/
def mulS (f g : FC) : List (Int × Int × Int) :=
  f.supp.flatMap (fun p => g.supp.map (fun q => addP p q))

theorem mul_zero_outside (f g : FC) : ∀ k, k ∉ mulS f g → mulC f g k = 0 := by
  intro k hk
  refine sumL_eq_zero (fun x hx => ?_)
  obtain ⟨p, hp, hx_eq⟩ := List.mem_map.mp hx
  have hq : subP k p ∉ g.supp := by
    intro hq
    apply hk
    have h1 : addP p (subP k p) ∈ g.supp.map (fun q => addP p q) :=
      List.mem_map.mpr ⟨subP k p, hq, rfl⟩
    have h2 : addP p (subP k p) ∈ mulS f g := by
      rw [mulS, List.mem_flatMap]
      exact ⟨p, hp, h1⟩
    rw [addP_subP] at h2
    exact h2
  have h0 : g.c (subP k p) = 0 := g.zero_outside _ hq
  rw [← hx_eq, h0, Int.mul_zero]

/-- 卷积乘积。 -/
def mul (f g : FC) : FC where
  c := mulC f g
  supp := mulS f g
  zero_outside := mul_zero_outside f g

instance : Mul FC := ⟨mul⟩

theorem mulC_eq (f g : FC) (k : Int × Int × Int) :
    (f * g).c k = sumL (f.supp.map (fun p => f.c p * g.c (subP k p))) := rfl

/-- 非零系数必有加法分解见证，且两因子系数均非零。
（"真实支撑"意义上的卷积结构。） -/
theorem mul_ne_zero_witness {f g : FC} {k : Int × Int × Int}
    (h : (f * g).c k ≠ 0) :
    ∃ p, f.c p ≠ 0 ∧ ∃ q, g.c q ≠ 0 ∧ k = addP p q := by
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_sumL_ne_zero
    (l := f.supp.map (fun p => f.c p * g.c (subP k p))) (by rw [← mulC_eq]; exact h)
  obtain ⟨p, hp, hx_eq⟩ := List.mem_map.mp hx
  have hf0 : f.c p ≠ 0 := by
    intro hc; exact hx0 (by rw [← hx_eq, hc, Int.zero_mul])
  have hg0 : g.c (subP k p) ≠ 0 := by
    intro hc; exact hx0 (by rw [← hx_eq, hc, Int.mul_zero])
  exact ⟨p, hf0, subP k p, hg0, eq_addP_of_subP_eq (k := k) (p := p) rfl⟩

end FC

/-! ## 真实支撑的奇偶性 -/

/-- 真实支撑（非零系数模式集）含于谓词 P 确定的集合。 -/
def SuppIn (f : FC) (P : (Int × Int × Int) → Prop) : Prop :=
  ∀ k, f.c k ≠ 0 → P k

/-! ## 支撑奇偶性在乘法下的传播 -/

section ParityMul
variable (f g : FC)

theorem mul_lamO_lamO (hf : SuppIn f InLamO) (hg : SuppIn g InLamO) :
    SuppIn (f * g) InLamE := by
  intro k hk
  obtain ⟨p, hp, q, hq, hk_eq⟩ := FC.mul_ne_zero_witness hk
  rw [hk_eq]; exact lamO_add_lamO (hf p hp) (hg q hq)

theorem mul_lamO_lamE (hf : SuppIn f InLamO) (hg : SuppIn g InLamE) :
    SuppIn (f * g) InLamO := by
  intro k hk
  obtain ⟨p, hp, q, hq, hk_eq⟩ := FC.mul_ne_zero_witness hk
  rw [hk_eq]; exact lamO_add_lamE (hf p hp) (hg q hq)

theorem mul_lamE_lamO (hf : SuppIn f InLamE) (hg : SuppIn g InLamO) :
    SuppIn (f * g) InLamO := by
  intro k hk
  obtain ⟨p, hp, q, hq, hk_eq⟩ := FC.mul_ne_zero_witness hk
  rw [hk_eq]; exact lamE_add_lamO (hf p hp) (hg q hq)

theorem mul_lamE_lamE (hf : SuppIn f InLamE) (hg : SuppIn g InLamE) :
    SuppIn (f * g) InLamE := by
  intro k hk
  obtain ⟨p, hp, q, hq, hk_eq⟩ := FC.mul_ne_zero_witness hk
  rw [hk_eq]; exact lamE_add_lamE (hf p hp) (hg q hq)

end ParityMul

/-! ## 主定理：五重全奇乘积的零模系数为零 -/

/-- 零模系数（"环面平均"的代数化身）。 -/
def zeroMode (f : FC) : Int := f.c (0, 0, 0)

theorem zero_even : IsEvenI (0 : Int) := by unfold IsEvenI; omega

theorem zero_lamE : InLamE (0, 0, 0) := ⟨zero_even, zero_even, zero_even⟩

/-- **T2 层2 主定理（S₄ = 0 的代数核心）**：
五个 Λ_o 支撑系数函数的乘积的零模系数为零。
物理对应：ω̂ 支撑 ⊆ Λ_o 时 ⟨ω, S·ω⟩|ω|² 的环面平均为零，
即涡旋拉伸四次积分 S₄ = 0（定理1的有限截断形式）。 -/
theorem five_mul_zero_mode_eq_zero
    (f1 f2 f3 f4 f5 : FC)
    (h1 : SuppIn f1 InLamO) (h2 : SuppIn f2 InLamO)
    (h3 : SuppIn f3 InLamO) (h4 : SuppIn f4 InLamO) (h5 : SuppIn f5 InLamO) :
    zeroMode (f1 * f2 * f3 * f4 * f5) = 0 := by
  -- 奇偶链：O*O=E, E*O=O, O*O=E, E*O=O
  have e12 := mul_lamO_lamO f1 f2 h1 h2
  have o123 := mul_lamE_lamO (f1 * f2) f3 e12 h3
  have e1234 := mul_lamO_lamO (f1 * f2 * f3) f4 o123 h4
  have o12345 := mul_lamE_lamO (f1 * f2 * f3 * f4) f5 e1234 h5
  refine Classical.byContradiction (fun hc => ?_)
  exact lamO_disj_lamE (o12345 _ hc) zero_lamE

/-- **推论（3-形版本）**：三重全奇乘积的零模系数同样为零。
可用于涡量平方 ⟨ω²⟩ 型三因子量（如 Λ_o 上的 enstrophy 输运项检验）。 -/
theorem three_mul_zero_mode_eq_zero
    (f1 f2 f3 : FC)
    (h1 : SuppIn f1 InLamO) (h2 : SuppIn f2 InLamO) (h3 : SuppIn f3 InLamO) :
    zeroMode (f1 * f2 * f3) = 0 := by
  have e12 := mul_lamO_lamO f1 f2 h1 h2
  have o123 := mul_lamE_lamO (f1 * f2) f3 e12 h3
  refine Classical.byContradiction (fun hc => ?_)
  exact lamO_disj_lamE (o123 _ hc) zero_lamE

end LambdaAll
