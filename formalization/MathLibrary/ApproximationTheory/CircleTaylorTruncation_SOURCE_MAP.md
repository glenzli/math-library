# Approximation theory — Ch.65 circle reconstruction source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Three exact groups: §65.3 and paired exercises3/5. Actual reconstructed polynomial, exact decomposition, true error supremum, geometric regimes, numerical three terms and strict decrease when N grows. Frozen 65.1–2 and ex1/2 not counted again. §65.4/ex4 outside this batch. No shared entry change.

- 57–79 theorem h-2e6f1baaeb100378: 真实次数≤m的带噪 Taylor 截断多项式在实际闭目标圆盘上的 supremum 三项上界及简化几何上界；三个采样/目标半径关系下的真实噪声有限和。 实际 uExact/vNoisy 构造复多项式，逐项 eval 和 degree；真实 Cauchy Taylor 的可和尾、独立混叠与噪声，通过配答3的恒等拆分、每项真实模界和三角不等式，实际 supremum 上界；有限几何和进一步界简化。
- 115–119 exercise h-d3cca46d77d02cf2: 实际解析函数与带噪截断多项式之差严格等于 Taylor 无限尾、混叠有限和及噪声有限和，三项真实模界；s<r 噪声上界常数、s=r 线性增长、s>r 精确几何和。 真实 Taylor HasSum 按 m+1 分拆，实际多项式 eval 有限和逐项代数消去，Cauchy 系数界精确几何尾比较，实际混叠和逐项噪声估计，三项三角不等式。内圈通过有限和≤无穷和，同圈每项1，外圈真实有限几何和公式给指数增长。
- 127–131 exercise h-cd951cb24d4cb547: 实例 r=1/2,R=2,s=1,N=4,m=2,M=1：真实三项分别1/4、7/1020、7ε，实际截断 supremum 统一上界为其和；固定m=2继续加N仅混叠界严格下降。 精确有理数运算计算同一三项真实定义，在 f 全纯且盘上界1 与逐点噪声约束下直接用已证真实总界。q=1/4 的幂对 N 严格下降，正分母下 x/(1−x) 保序，故混叠项严格下降；而 Taylor 尾与 ε 噪声有限和的定义完全不含 N。
