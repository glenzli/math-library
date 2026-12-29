# Approximation theory — Ch.40 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Thirteen source objects including all five paired exercise answers. Actual finite Fourier complexification, two-sided Laurent clearing, max-modulus and multi-order Cauchy, true minimizers, dyadic finite inverse sum, quantitative asymptotics in three regimes, angle-to-algebraic best approximation by even real projection and genuine Chebyshev polynomials. Exact source/solution spans and declarations in JSONL.

- 7–22 theorem h-0e1fe4c9d460d40e: 任意次数至多 n≥1 的真实三角多项式，任意 r≥1，r 阶导数一致范数≤ e·r!·n^r·‖P‖∞；实际全纯延拓条带增长 ≤ exp(n|Im z|)‖P‖∞。 使用冻结第39章实际 Fourier 频率跨度及系数截断构造真实复指数有限和；两向 Laurent 分母通过正负指数的实际自然次数多项式清除，单位圆求值等于 f 值乘单位模因子，Mathlib 最大模原理用于闭单位圆盘；对任意 z 取符号得到条带界。真实半径 1/n Cauchy 导数估计，复数导数和实限制的任意阶一致性及真实周期导数上确界，精确标称常数。
- 24–28 theorem h-5ae5954c60a1c85d: 同一真实 n 次三角多项式 P 的 r 阶连续模量≤ min(2^r,e·r!·(nt)^r)·‖P‖∞。 复用冻结真实高阶差分范数上界、C^r 迭代积分和导数界，分别建立两条估计再取最小值，确保所有 t≥0 及真实上确界。
- 32–32 theorem h-85882951fd9e3bb7: 真实有限维三角多项式空间内最佳一致逼近存在且误差随 n 非增。 用实际有限 Fourier 生成集得到有限维实例；连续范数误差在半径2‖f‖的紧球实现最小，球外误差由三角不等式不可能更小，再对真实 hBestError 下确界验证精确极小值。由跨度包含证明次数误差单调。
- 34–49 theorem h-279375aab859181d: 对任意 r≥1、J≥1、连续周期函数，存在仅依赖 r 的正 C_r，给出原文真实高阶模量的有限二进逆和式。 使用实际最佳近似选择及常数层、P1−c、各 P_{2^{j+1}}−P_{2^j} 差和末层余项；准确建立每层次数及2倍前层误差，逐项用 Bernstein 型模量和真实差分线性/统一范数估计，求和给原式 C_r=max(2^r,2e·r!)。自然下标 j 从0到J−1与原文1到J一一对应；亦覆盖 J=0。
- 55–70 theorem h-bfbbf07b5d536bbf: 固定 0<α<r，真正 E_n=O(n^{−α}) 当且仅当 ω_r(f,t)=O(t^α)（t 从正方向趋零）。 使用真实 Asymptotics.IsBigO 滤子语义，将 atTop 的有限早项并入统一常数，精确二进加权项和 q=2^{r−α}>1 的几何级数闭合；对每个 t∈(0,1] 选实际二进 J 保证 t≤2^{−J}<2t，利用模量单调推广。反向调用已冻结高阶 Jackson 直接定理及 n↦1/n 的真实右滤子极限。
- 72–77 theorem h-e4cee6439c94fe5d: 临界指数 α=r 时，E_n=O(n^{−r}) 推出真实 ω_r(f,t)=O(t^r(1+log(1/t)))；不声称对数因子必需，也不声称可以无条件去掉。 严格临界 q=1 求和（相应完整配对习题亦作独立源记录），在二进尺度推出 2^{-Jr}(1+J)，实际 J log 2≤log(1/t) 与 t≤2^{-J}<2t 导出原文的右滤子 Big-O。
- 79–79 theorem h-5aef1e76fc7d7e70: 若 α>r≥1 且 E_n=O(n^{−α})，逆界仅推出真实高阶模量 O(t^r)。 真正加权公比 0<q<1，有限几何和统一小于等于 1/(1−q)，E_{2^J} 的速率强于 r 阶，从实际二进逆界推广至任意正小 t 并得右滤子 Big-O；固定非恒定三角模式的锐阶例由本章40.5的完整配答严格验证。
- 83–101 theorem h-ac01263b457b8464: 真实 g∈C([-1,1],ℝ) 的角变量余弦提升是偶周期连续函数，代数/三角最佳一致误差在每个 n 完全相等，0<α<r 时真实对应的幂次速率等价。 构造从实际圆周到闭区间的余弦连续满射及等距提升，代数多项式由实际有限幂和变成同次数三角跨度；对任意复三角近似取实部和偶化，用每个真实 Fourier 系数实部乘真实 Chebyshev T_k 构造同次数代数多项式并证明实际求值等于两侧均值。明确任意偶实三角函数的精确回表示；误差不增。结合两边已存在的最佳近似得下确界等式，再调用完整双向幂次定理。
- 105–109 exercise h-19804b97706637a3: 真实一阶导数范数≤en‖P‖，二阶≤2en²‖P‖；P=sin(nx) 原范数1、一二阶导数范数分别精确 n 与 n²。 真实 Fourier 正负模式差得到正弦函数，冻结导数范数和实际 r=1,2 Cauchy 界，计算实限制导数，严格全局范数上界且分别在0及π/(2n)达到，原文关于 n 指数不能降低的例子得到精确证明。
- 111–115 exercise h-483b68846186411d: 若所有 n≥1 的 E_n≤A n^{−1/2}，则 ω_2(f,t)=O(t^{1/2})；二进加权和严格有 C′2^{3J/2} 上界。 取 r=2、α=1/2 得实际 q=2^{3/2} 的有限几何级数估计，并给显式常数4A/(2^{3/2}−1)；从原二进逆定理的已证幂次推论得到实际右滤子 O(t^{1/2})。
- 117–121 exercise h-580e228cfc918bb4: 临界 E_n=O(n^{−r}) 时，有限二进加权和≤ A·2^r·J，ω_r(f,2^{-J})≤B·2^{−Jr}(1+J)，并推广为 O(t^r(1+log(1/t)))。 将临界误差界代入真实加权和，公比为1，确切 J 项，得任意 J 的定量估计；源结论的右滤子推广由本章一般临界命题完成，原答案全部结论对应，不附加共轭或正则性假设。
- 123–127 exercise h-ae8726542a07cd9e: 真实 Chebyshev T_{n+1} 在闭区间上的 n 次代数多项式最佳一致误差恰等于1。 Mathlib 精确 Chebyshev 余弦恒等变成上一章的真实峰谷交替余弦，利用本章已证明代数和三角最佳误差等价及冻结39.5，严格得到原结论；不是重写之前单独的极值零点证明。
- 129–133 exercise h-74b2d30b01813238: 真实 cos x 的 n≥1 最佳误差为0，任意高阶差分为对应复特征值的实部，模量 t≤π 时精确 (2sin(t/2))^r 且 t→0+ 渐近等价 t^r。 实际连续实部函数与有实权的差分算子交换；复数单频乘任意系数后其实部一致范数恰为复数模（取负相位达到）；因此复指数的已冻结精确模量和渐近等价可转移至真实余弦函数，零误差由其属于一次频率带。这给出原文固定差分阶数的饱和例。

Reuses frozen HigherJackson, JacksonModulus, Alternation, BestPolynomial; no shared-entry change.
