/-
# T1'：Kida 峰点模式级 S = 0 的机器验证

**数学内容**（W63a 报告 §三命题的完整展开，补全 Paper 1 §4.4 的"事实部分"）：
Kida 初值 ω = (sin x cos y cos z, cos x sin y cos z, −2 cos x cos y sin z)，
Fourier 支撑 = 8 模 {±1}³。在全部峰点 x* = (n₁π, n₂π, π/2+n₃π)（nⱼ ∈ ℤ）处：

  (i)  u(x*) = 0（8 模相位两两相消）；
  (ii) ∇u(x*) = σ·L，L = [[0,1,0],[−1,0,0],[0,0,0]] 纯反对称，σ = (−1)^{n₁+n₂+n₃}
       —— 对称应变 S = (∇u + ∇uᵀ)/2 = 0 **精确**；
  (iii) ω(x*) = −2σ·e₃（z-型峰，|ω| = 2 = 全域最大）。

**建模**（与 LambdaAll2 同策略：纯代数、core-only）：
- 系数 × 24 后为高斯整数 `GI = Int × Int`，全部计算精确；
- 峰点相位 e^{ik·x*} = (−1)^{n₁}(−1)^{n₂}(−1)^{n₃}·i^{k₃} ∈ {±1,±i}
  （用 Bool 奇偶位参数化：e^{ikⱼnⱼπ} = (−1)^{nⱼ} 与 kⱼ 符号无关，
  因 kⱼnⱼ ≡ ±nⱼ ≡ nⱼ (mod 2)）；
- "24·∇u(x*) 的 (i,j) 元" = Σ_{k∈{±1}³} (i kⱼ)·(24ûᵢ(k))·φ(k)，
  û = i k×ω̂/|k|²（|k|²=3）——解析桥接 = 标准谱微分，一行事实；
- 主定理 8 种奇偶组合逐支 `decide` 内核归约验证（有限整数算术）。

**与 W63a 修正的关系**：本文件证明的是"模式级代数事实"（Paper 1 陈述的
事实部分），而非"群论强制"（归因已修正，见任务记录 E-001）。t > 0 时
峰移动，本事实不保证——见 W63a 报告注记。

**公理**：decide 证明，零公理（见 `#print axioms` 审计）。
-/

import Init

namespace KidaPeak

/-! ## 高斯整数 -/

abbrev GI := Int × Int

def addG (a b : GI) : GI := (a.1 + b.1, a.2 + b.2)

def negG (a : GI) : GI := (-a.1, -a.2)

def mulG (a b : GI) : GI := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def smulG (x : Int) (a : GI) : GI := (x * a.1, x * a.2)

def iG : GI := (0, 1)

def zeroG : GI := (0, 0)

def sumGI : List GI → GI := List.foldr addG zeroG

/-! ## Kida 模式数据 -/

/-- 8 个模式 {±1}³。 -/
def modes : List (Int × Int × Int) :=
  [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),(-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]

/-- s(e) = +1 若 e = 1，−1 若 e = −1。 -/
def sgn (e : Int) : Int := if e = 1 then 1 else -1

/-- 8·ω̂(k)：全高斯整数。
ω = (sin x cos y cos z, cos x sin y cos z, −2 cos x cos y sin z)，
ω̂₁(k) = s(k₁)/(8i) = −i·s(k₁)/8，ω̂₂ 同理，ω̂₃(k) = i·s(k₃)/4。 -/
def what8 (k : Int × Int × Int) : GI × GI × GI :=
  ((0, -sgn k.1), (0, -sgn k.2.1), (0, 2 * sgn k.2.2))

/-- 分量选取（Nat 索引 0/1/2）。 -/
def comp3 (v : GI × GI × GI) (i : Fin 3) : GI := match i with
  | 0 => v.1 | 1 => v.2.1 | _ => v.2.2

def kcomp (k : Int × Int × Int) (i : Fin 3) : Int := match i with
  | 0 => k.1 | 1 => k.2.1 | _ => k.2.2

/-- 24·ûᵢ(k) = i·(k × 8ω̂)ᵢ（û = i k×ω̂/3，故 24û = i(k×8ω̂)）。 -/
def uhat24 (k : Int × Int × Int) (i : Fin 3) : GI :=
  let w := what8 k
  match i with
  | 0 => mulG iG (addG (smulG (kcomp k 1) (comp3 w 2)) (negG (smulG (kcomp k 2) (comp3 w 1))))
  | 1 => mulG iG (addG (smulG (kcomp k 2) (comp3 w 0)) (negG (smulG (kcomp k 0) (comp3 w 2))))
  | _ => mulG iG (addG (smulG (kcomp k 0) (comp3 w 1)) (negG (smulG (kcomp k 1) (comp3 w 0))))

/-! ## 峰点相位（Bool 奇偶位参数化） -/

/-- 奇偶位 b（= n mod 2 == 1）→ 符号 (−1)^n。 -/
def psgn (b : Bool) : GI := if b then (-1, 0) else (1, 0)

/-- 峰点相位（高斯整数精确）：
φ(k) = (−1)^{n₁}(−1)^{n₂}(−1)^{n₃} · (i 若 k₃=1 否则 −i)。 -/
def phaseG (b1 b2 b3 : Bool) (k : Int × Int × Int) : GI :=
  mulG (mulG (psgn b1) (psgn b2)) (mulG (psgn b3)
    (if k.2.2 = 1 then iG else negG iG))

/-- 总体符号 σ = (−1)^{n₁+n₂+n₃}（奇数个奇位为负）。 -/
def sigmaG (b1 b2 b3 : Bool) : GI :=
  if (b1 ^^ b2 ^^ b3) then (-1, 0) else (1, 0)

/-! ## 峰点量（全部 ×24 或 ×8，高斯整数精确） -/

/-- 24·u(x*)_i = Σ_k (24ûᵢ(k))·φ(k)。 -/
def u24 (b1 b2 b3 : Bool) (i : Fin 3) : GI :=
  sumGI (modes.map (fun k => mulG (uhat24 k i) (phaseG b1 b2 b3 k)))

/-- 24·∂ⱼuᵢ(x*) = Σ_k (i·kⱼ)·(24ûᵢ(k))·φ(k)。 -/
def grad24 (b1 b2 b3 : Bool) (i j : Fin 3) : GI :=
  sumGI (modes.map (fun k =>
    mulG (mulG iG (smulG (kcomp k j) (1, 0)))
         (mulG (uhat24 k i) (phaseG b1 b2 b3 k))))

/-- 8·ω(x*)_i = Σ_k (8ω̂ᵢ(k))·φ(k)。 -/
def w8 (b1 b2 b3 : Bool) (i : Fin 3) : GI :=
  sumGI (modes.map (fun k => mulG (comp3 (what8 k) i) (phaseG b1 b2 b3 k)))

/-! ## 主定理 -/

/-- 消去引理：x·s + (−x)·s = 0（逐分量，omega 线性）。 -/
theorem smul_cancel (x a b : Int) :
    addG (smulG x (a, b)) (smulG (-x) (a, b)) = zeroG := by
  have h1 : x * a + (-x) * a = 0 := by rw [Int.neg_mul]; omega
  have h2 : x * b + (-x) * b = 0 := by rw [Int.neg_mul]; omega
  exact Prod.ext h1 h2

/-- **主定理（模式级 S=0 的闭式）**：在奇偶位 (b₁,b₂,b₃) 下：
24·u(x*) = 0，24·∇u(x*) = 24σ·L（L 纯反对称），8·ω(x*) = (0,0,−16σ)。 -/
theorem kida_peak_closed_form (b1 b2 b3 : Bool) :
    -- 24·u(x*) = 0
    u24 b1 b2 b3 0 = zeroG ∧ u24 b1 b2 b3 1 = zeroG ∧ u24 b1 b2 b3 2 = zeroG ∧
    -- 24·∇u(x*)：反对称旋转型
    grad24 b1 b2 b3 0 1 = smulG 24 (sigmaG b1 b2 b3) ∧
    grad24 b1 b2 b3 1 0 = smulG (-24) (sigmaG b1 b2 b3) ∧
    -- 其余全部为零
    grad24 b1 b2 b3 0 0 = zeroG ∧ grad24 b1 b2 b3 1 1 = zeroG ∧
    grad24 b1 b2 b3 2 2 = zeroG ∧
    grad24 b1 b2 b3 0 2 = zeroG ∧ grad24 b1 b2 b3 2 0 = zeroG ∧
    grad24 b1 b2 b3 1 2 = zeroG ∧ grad24 b1 b2 b3 2 1 = zeroG ∧
    -- 8·ω(x*) = (0, 0, −16σ)
    w8 b1 b2 b3 0 = zeroG ∧ w8 b1 b2 b3 1 = zeroG ∧
    w8 b1 b2 b3 2 = smulG (-16) (sigmaG b1 b2 b3) := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- **推论（S = 0）**：全部峰点应变张量逐分量为零。 -/
theorem kida_peak_S_zero (b1 b2 b3 : Bool) (i j : Fin 3) :
    addG (grad24 b1 b2 b3 i j) (grad24 b1 b2 b3 j i) = zeroG := by
  have h := kida_peak_closed_form b1 b2 b3
  obtain ⟨u0, u1, u2, g01, g10, g00, g11, g22, g02, g20, g12, g21, w0, w1, w2⟩ := h
  match i, j with
  | 0, 0 => rw [g00]; rfl
  | 0, 1 => rw [g01, g10]; exact smul_cancel 24 _ _
  | 0, 2 => rw [g02, g20]; rfl
  | 1, 0 => rw [g10, g01]; exact smul_cancel (-24) _ _
  | 1, 1 => rw [g11]; rfl
  | 1, 2 => rw [g12, g21]; rfl
  | 2, 0 => rw [g20, g02]; rfl
  | 2, 1 => rw [g21, g12]; rfl
  | 2, 2 => rw [g22]; rfl

end KidaPeak
