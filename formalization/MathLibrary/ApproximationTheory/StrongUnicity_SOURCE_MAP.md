# Approximation theory — Ch.29 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Twelve source objects, all five paired exercise answers. Actual signed positive weights and continuous linear functional of norm one, genuine finite reverse estimate and full strong-unicity/posterior certificate, sharp one-third example, whole-interval residual certificate, arbitrary-degree Chebyshev extremal weights including zero-degree edge, true translation and sensitivity. Exact spans/declarations in JSONL.

- 7–13 definition h-27ab758831585b1d: 真实互异递增区间节点、重心逆积、归一化绝对值正权、交错符号、连续函数空间上的有界线性泛函，正权之和为一。 使用真正的有限积与有限和；互异性保证每个分母非零，符号由指标右侧因子的奇偶数精确确定。实际 ContinuousLinearMap 构造为连续点求值的加权有限和，E 和一致范数复用第2章。
- 15–17 theorem h-3ec6934fd8b6d30c: 交错泛函消灭真正的所有次数≤n多项式，其真实连续线性算子范数严格等于1；对任意连续 f，|L(f)|≤实际最佳误差 E。 真实 Lagrange 插值最高次系数等于重心和，在低次多项式上为零；所有正权和为1得范数上界。实际插值符号多项式截断到[-1,1]给连续测试函数，严格范数下界。残量线性恒等式与真实最佳多项式存在性给 E 界；不需要预设交错性。
- 19–19 remark h-b92f63e85d140ad1: 对任意实际低阶候选和真实带号节点余量下界 m（包括原文 m>0），m≤L(f)≤E。 点残量均≥m，归一化正权乘积有限求和直接给 m≤L(f−p)=L(f)，后一界由算子范数定理。
- 23–36 theorem h-a5c793fdd287815b: 任选 n+1 个互异实际交错节点组成 J，真实 Lebesgue 常数及显式正系数 C_J，任意 d∈P_n 满足 ||d||∞≤C_J M(d)。 实际 sup 最大值 M；零加权和给 M≥0，去掉 i 后余权重之和为 1−w_i 给点值下边，与上界合并得实际各节点绝对值界。J 使用任意注入索引而非固定端点，真实 Lagrange 插值等式及第9章冻结的 Lebesgue 常数控制一致范数。C_J 正值亦明确。
- 38–50 theorem h-11c1f063a1e93ad3: 一般真实最佳多项式等幅交错推出强唯一不等式 E+C_J⁻¹||p−p*||≤实际误差；任意可核实整区间 U、实际节点最小带号余量 m 推出 m≤L(f)≤E≤U 和 ||p−p*||≤C_J(U−m)。 实际多项式差次数≤n，差范数与连续映射范数相等；取 p−p* 或 p*−p，点误差界代入有限反向估计。后验结果允许任意实 m，故覆盖原文正值情形，真实 min 用有限 inf 构造；没有把采样误差冒充整区间上界。
- 52–52 remark h-6f096e8ac099a1d8: 对任意非退化实区间及任意连续目标 f 的真实最优多项式，存在严格正的强唯一常数；E=0 时可取1。 正误差时冻结第6章的一般交错定理给实际节点和交错符号，再取任意 n+1 节点与正 C_J；零误差分支直接用范数为零得到目标等于最佳多项式。
- 56–64 theorem h-54b61388dfdecb63: 对任意真实连续 f,g，给定 f 的任意严格正强唯一常数 c，真实最佳解改变范数≤2c⁻¹||g−f||。 两次真实连续映射范数三角不等式及 g 的最优性，合并得 f 对 g 最优解的误差上界 E_n(f)+2||f−g||；代入实际强唯一关系。没有为任意 f 声称共同斜率，也不使用未经核实的采样上界。
- 68–72 exercise h-1c788719d3ddf090: [-1,1] 的真实节点−1,0,1，原始带号权1/2,−1,1/2，归一化权1/4,1/2,1/4，完整连续泛函 L(f)=(f(-1)−2f(0)+f(1))/4。x²真实最佳一次逼近误差1/2，常数1/2取到，节点带号误差1/2。 直接计算真实乘积和全部节点有限和；范数以连续区间内 x² 范围及端点见证严格计算，并用一般泛函下界认证真正最佳解。
- 74–78 exercise h-00ede1e8157878ca: 任意实际 d=A+Bx，真实一致范数=|A|+|B|，M=max(A,|B|−A)，一般强唯一最佳常数恰1/3。正 t≤2 的真实锐性族 d=t(1/2+x)，误差=(1/2+t/2+t²/4)，比值=1/3+t/6、真实右极限1/3，排除一切更大常数。 一次以下多项式实际系数表示；端点见证范数。三点带号读数及有限最大值逐个计算，代入实数分情况不等式；真实二次余量配方，顶点 t/2 在区间内且提供真实误差精确值，实际 Filter.Tendsto 及正 t 构造反证所有更大 c。
- 80–84 exercise h-1278c2140342fa77: 真实候选0.51+0.02x，带号余量0.51,0.51,0.47，m=0.47，真实整区间误差U=0.5101；两端点插值 Λ_J=1、C_J=3，距离证书≤0.1203，实际距离0.03，额外 L(f)=0.5 已由29.1证。 真实端点 Lagrange 基函数及真实连续函数一致范数，范数上界来自区间内两基非负且和1、下界来自节点见证。候选实际二次残量顶点精确公式由锐性族直接计算；证书是一般定理具体实例，实际距离独立由一次多项式范数算得。
- 86–90 exercise h-051777a2c94e14d5: 任意 n≥0 的实际 Chebyshev 极值节点 cos(iπ/(n+1)) 互异，升序可取真实反索引且归一化权在任意排列下等变。W=(X²−1)U_n 与实际首一节点多项式差精确常数 2^n；|W’| 端点=2(n+1)，内部=n+1；原始绝对权的总和=2^n，归一化端点=1/[2(n+1)]、内部=1/(n+1)，包含 n=0 无内部点。 真实三角余弦严格反单调、U_n 的固定 Mathlib 真多项式三角公式，真实次数、首项与所有节点零值唯一确定 W。对真实 U(cos θ)sin θ 恒等式用实际 HasDerivAt 链式乘积法则；内部 U=0，导数乘 sin² 后符号精确。端点用 U 值公式。实际 Lagrange nodalWeight 导数恒等式得重心逆导数；去掉两个端点的有限集基数为 n，求和归一化。重排用真实有限置换积和。
- 92–96 exercise h-5a4136f1fb52347b: 任意实际 q∈P_n，真实目标 f+q 的最佳误差不变，唯一最佳多项式 p*+q，若 q≠0 则实际距离等于非零目标改变量；任一普遍 Lipschitz 常数≥1。 真实多项式到连续函数映射保加减；任一候选减去 q 仍低次，反向平移建立真正最优性。复用冻结唯一性，非退化区间上的非零多项式不可能一致范数为零，因此可合法除以该范数。

Independent module importing frozen Ch.6 Alternation and Ch.9 LagrangeStability (both importing Ch.2 BestPolynomial). No shared-entry change.
