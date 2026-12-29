# Approximation theory — Ch.64 extended disk interpolation exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Four exact source groups including two paired exercises1–2 (64.1–2 only). True plus infinite product, finite subproduct bound, actual extended radius Leja growth, exact Cauchy remainder on enlarged disk, actual supremum and iterated derivative geometric rate/convergence. Frozen 61/62.1–2 dependencies preserved; 64.3–4/ex3–5 outside this batch, not counted. No shared entry change.

- 5–33 theorem h-6b21550dd46bc00a: 真实任意 Leja 前缀在半径 r>1 闭圆盘上的 supremum 上界 r^{n+1}/(r−1)，外圆 R>r 的下界 C_R Rⁿ 同时成立。 真实二进单位模因式分解逐因子三角不等式及实际幂次数求和；实际无穷 plus 乘积定义并由配答1验收收敛与精确值，有限子积扩张给上界。外圆下界直接复用已严格证明的前章真实定理。
- 35–60 theorem h-47c210a303b88989: 实际 Lagrange 解析插值余项围道公式扩展到1<r<R的闭圆盘；真实任意固定阶导数差的单位圆盘 supremum 按几何率趋零，任意1<S<R 可取 S^{-n}。 真实 Lagrange 与节点多项式除式依旧适用，外圆分母和 ζ−z 非零，逐一 Cauchy 核项积分精确重放实际余项。实际 iteratedDeriv 差等于余项导数；配答2的真实高阶 Cauchy 估计给 sup 几何界，并用正的实际 r/R<1 得 filter 极限及 S=R/r 的纯几何率。
- 113–117 exercise h-d92c5cc5a7ba7473: 真实有限乘积望远镜恒等式和实际无穷乘积精确值 (1−u)⁻¹；对任意 r>1 的 Leja 前缀最大模上界。 任意 m 的有限积递推用平方差恒等式；正 u<1 的真实幂项可和，标准对数乘积收敛；实际 tprod 极限唯一性、u^{2^m}→0，精确无穷乘积恒等。有限子集的实积被真实整体无穷积控制，代入 r⁻¹ 得节点多项式上界。
- 119–123 exercise h-7d95931df0ade1fd: 实际扩展圆盘余项统一上界 A(r,R)(r/R)^n，以及单位圆盘任意固定 j 阶实际导数误差 j!/(r−1)^j 乘此前界。 精确实际围道核的模界由分母 C_R Rⁿ(R−r) 及扩展上界 r^{n+1}/(r−1)。规范化圆积分长度估计得真实 supremum；以每个单位圆盘点为中心半径 r−1 的闭小圆包含于 D_r，原 f 在内圈复解析，真实 iteratedDeriv 线性差及标准高阶 Cauchy 估计给精确因子。
