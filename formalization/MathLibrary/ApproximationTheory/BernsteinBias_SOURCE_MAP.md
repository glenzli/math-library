# Approximation theory — Ch.24 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Ten source objects, all five paired exercise answers. Exact spans/declarations in JSONL. The formulas are actual Mathlib Bernstein expectations, uniform C²/C⁴ conclusions use exact closed-interval derivatives, and saturation needs only continuity.

- 7–16 remark h-3ca4f707138f031e: 对任意 n≥1 及闭区间 x，真实二项权 K/n−x 的第1至4阶中心矩正是(24.1)，第6阶绝对矩统一≤161/n³。 实际 Mathlib Bernstein 权的 Pascal 卷积直接推出一般中心矩递推；各阶精确递推至6阶，包括端点；不是将原文的独立 Bernoulli 直觉替换成假设或另造抽象权重。
- 18–32 theorem h-555ba0e1c5847eba: 在真实闭区间 C² 假设下 n(B_n f−f) 一致趋于 p f″/2；C⁴ 时 n²(B_n f−f−A₁/n) 一致趋于 p(1−2x)f‴/6+p²f⁽⁴⁾/8，所有边界单侧导数使用 iteratedDerivWithin。 固定整个闭区间的真实 Taylor 多项式，用 Cauchy 中值定理得到任意方向 Lagrange 剩余（端点、自点和反向均覆盖）；Heine–Cantor 对最高阶导数给近、远 Taylor 残差上界，六阶中心矩给尾部界。有限期望展开及原系数恒等式给统一 ε,N 全 x 结论；不加强为全实轴光滑。
- 36–47 theorem h-68af2c17542a058e: 每个真实连续非仿射 f 都有同一个 c_f>0，使所有 n≥1 的实际 sup 范数误差≥c_f/n；n·误差趋零当且仅当 f 仿射。 不要求任何导数；从真实 C(I,ℝ) 减端点仿射线，适当取反；用连续函数在紧区间取最大值及正权平均，构造不依赖 n 的比较点和正 c=e·p(x*)。真实 Bernstein 线性、仿射保持、抛物线精确偏差证明原双向。
- 53–58 remark h-35bb9acd226a2edf: 真实 E_n=2B_{2n}−B_n 仅使用细网格，C² 误差一致 o(1/n)，C⁴ 的 n² 误差一致趋于−A₂/2；端点及任意实系数二次函数精确再现。 显式粗细网格嵌套，按同一 n 和2n 的一致定理逐项消首项；严谨计算比例与余项；精确保持常数、线性、二次及实际端点。
- 60–64 remark h-2cd5b8b2633511cd: 每个固定 n≥1，实际非负、单调不增且凸的 g_n(t)=max(1−2nt,0)，E_n g_n(x)=2(1−x)^{2n}−(1−x)^n，在原条件 0<(1−x)^n<1/2 下负，存在内点精确为−1/8。 直接检查真实两个网格读数、非负性和 min/max 的凸形定义；真实 Bernstein 仅第零项参与。中间值定理取固定 n 的内点 (1−x)^n=1/4，条件一般性保留。
- 68–76 exercise h-012c253dd116681e: 每个在实际闭区间 C² 且凸的 f，真实 Bernstein 偏差在0与‖f″‖∞ p/(2n)之间；非仿射平方函数在中点精确达1/(4n)，其真实二阶导数 sup 范数=2。 复用已验收 Jensen 下界；真正二阶 Taylor Lagrange 余项按实际 f″ 范数控制并取期望、一阶矩消失；确证平方函数凸、非仿射和实际导数及上界取等。
- 78–82 exercise h-368d283b3a4f735e: 折角 min(t,1−t) 的真实一致误差≥1/(4n)，实际 h=g−p 在中点取最大1/4，不要求尖点导数。 构造真实 min 连续函数、按左右半区间的比较抛物线严格证中点最大，正权平均及 p 的精确偏差；再由逐点绝对误差下界控制真正 sup 范数。
- 84–88 exercise h-680d37b22a33cb23: 四次函数 t⁴ 的 n·实际一致误差趋于81/128，首项 6x³(1−x) 在内点3/4达到最大。 真正闭区间二阶迭代导数12x²，C²一致 Voronovskaya；显式非负因式分解证最大值，转为 C(I,ℝ) sup 范数极限，并以范数连续性得精确值。
- 90–94 exercise h-bd2267a826530ac8: 真实三次函数 E_n f−f=−x(1−x)(1−2x)/(2n²)，左半内负、右半内正、端点中点零，反射误差取反。 实际有限二项权的幂展开及(24.1)，精确计算两次 Bernstein 组合，给符号、反射及零点。
- 96–100 exercise h-a43bb10198ddefbb: 固定任何 n≥1，存在 m≥2 及固定内点 x，非负、凸且单调不增的实多项式 (1−t)^m 满足 E_n f_m(x)<0。 固定 n,x，实际粗细节点第零项为1、其余节点底数在[0,1)，有限和逐项收敛。选择 (1−x)^n=1/4 的内点时组合极限严格为−1/8；用真实多项式及非负、单调、凸性证明所有要求，无倒置极限顺序。

Independent new module importing frozen BernsteinShape and BernsteinBounds; no shared entry mutation.
