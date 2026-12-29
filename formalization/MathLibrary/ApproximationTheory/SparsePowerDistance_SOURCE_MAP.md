# Approximation theory — Ch.15 exact source map

Fixed source revision: `37c3c1b29ead8fc126872ee508b73188422f7a03`. Pinned Lean 4.29.1, Mathlib 5e932f97. Twelve source objects, five paired exercise answers; exact source spans and declarations in JSONL.

- 7–13 definition h-8d17a0c1185ca5be: 实际 Lebesgue L² 的幂向量、精确平方可积边界 λ>−1/2、真内积 1/(λ+ν+1)、有限幂张成空间。 以实际 Lebesgue 限制 Ioo 的 Lp ℝ 2 实现，与 Icc 测度等；Real.rpow 及 a.e. 表示；真实 Integrable iff 和 Bochner 内积精确积分。
- 13–17 theorem h-553c5efdf163dec7: 实际 Hilbert 正交投影 Gram 行列式比给精确距离平方。 实际有限维子空间 starProjection、正交驻点和 infDist 最小；真矩阵行替换保行列式，残差行正交，Laplace 展开；最后附入目标以真实循环置换同时更行列。
- 21–38 lemma h-e7952a1672c60307: 任意有限阶真实 Cauchy 行列式等于成对差乘积除全部交叉和乘积。 真实 Mathlib Matrix.det 逐行添加倍数消元、Schur 因子，行列提出和 n 归纳；成对 i<j 的实际双乘积与分母实际双乘积。含 n=0，所有 p_i+r_j 非零，无额外假设；互异给行列式非零。
- 40–48 theorem h-ffefc18476669af3: 对任意 q>−1/2、有限互异 λ_j>−1/2，真实 L² 距离平方精确为 1/(2q+1) 乘全部差比分母平方。 实际 Lp 空间的 Cauchy Gram、可逆性与目标首添 Schur 因子相消；不要求目标与指数不同，目标重复时自动零。另有真距离开方。
- 50–50 example h-dc8437d9d9ec3f35: 偶数幂例：x 到 span{1,x²} 的 L² 距离平方精确1/192。 直接引用同章完整例题与正交投影核证，无重复计算。
- 54–69 theorem h-f52a8e3dc50152a5: 任意互异指数序列 λ_j>−1/2，全部有限幂组合在实际 L² 稠密当且仅当 Σv_j/(1+v_j²) 发散。 真实普通整数幂稠密：实际 bounded continuous 函数 L² 稠密、Weierstrass 及概率测度范数界；有限前缀穷尽真实张成、实际差距乘积与两向级数比较；非负乘积趋零/统一严格正下界；收敛时以 ℝ 不可数选真正表外正目标。
- 71–71 remark h-976224f8cf36ba32: 趋于无穷时判据精确化为 Σ1/λ_j 发散；靠近 −1/2 的正偏移 1/j² 与 1/j 系列分别收敛、发散。 真实 Tendsto atTop 及最终正指数比较；小 v 的 v/2≤criterion≤v，p 级数严格两向比较。
- 77–81 exercise h-ba724607da0310d4: 精确1/192，实际最优正交投影 3/16+15/16 x²，内积与投影平方范数21/64、目标平方范数1/3。 实际 L² 向量、有限维投影、真实正交条件两个基方向，系数与内积精确。
- 83–87 exercise h-1f0876aeeea61bdf: 真实 x^−1/4 到 span{1,x^1/2} 距离平方2/25；x^−1/2 不在 L²，其平方 x^−1 不可积。 真实负指数向量与精确可积边界，真实积分不收敛。
- 89–93 exercise h-459fec2bca525fef: 实际 1 到 x,…,x^n 的 L² 距离1/(n+1) 趋零；全部同型连续幂组合一致范数误差至少1，零组合精确达到1。 真实有限前缀乘积望远镜、连续函数实际原点求值和一致范数。
- 95–99 exercise h-59ad956b3afaa668: λ_j=2^j 的所有实际有限前缀及无限幂张成, x 的真实 L² 距离统一至少 e^(−3)/(4√3)>0。 实际首项1/4，余项 0<t≤1/2，精确 −log(1−t)≤t+2t²≤2t、几何尾和≤3/2；有限前缀包含全部有限组合。
- 101–105 exercise h-c13952bc2b0ea764: λ_j=cj、c>0、q>−1/2 且不在指数表，真实 L² 距离与 n^{−(2q+1)/c} 同阶（对所有 n≥1 两个正倍数）。 真实绝对差分因子、明确最终 O(j^-2) 对数余差与 summability，调和和 log n 有界误差，严格正乘积取指数。

Independent project-local module, imports Mathlib only. No shared entry mutation.
