# Approximation theory — Ch.35 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Ten source objects including all five paired exercise answers. Actual complex compact sets and monic polynomials, Fekete tuples, transfinite diameter, Chebyshev constant and general equality, complex Hadamard and roots of unity, real interval extremal principle, all paired exercises. Exact source/answer spans and declarations in JSONL.

- 7–27 theorem h-fd7e8355d20529f5: 非空复平面紧集实际 Vandermonde 极大值、Fekete 点互异性、归一化 d_n 非增以及非负极限；包含与相似变换单调/尺度性质，有限集超限直径零。 实际复矩阵 Vandermonde 行列式及点对乘积，紧函数空间取得最大；无限集可选任意数目互异点，严格正的行列式保证极值点互异。删除点的双重计数直接用真实 Fin 类型和有限积，平方全有向点对乘积避免符号问题，再取实际实幂与极限。相似变换在真实集合像上精确缩放，有限集合超过基数时重复而乘积零。
- 31–49 theorem h-18ddda0a3040e664: 真实复首一多项式一致范数的下确界 t_n 可达，任意无限复紧集 t_n>0、次乘性，根范数极限为正次数下确界（允许零）。原点圆和圆盘 t_n=R^n、t=R，含零半径边界。 在实际 C(E,ℂ) 中有限维低次多项式限制子空间上，以紧闭球取得最小，转换回首一多项式；非零首一多项式不能有无限根。实际乘法及一致范数次乘；实对数次可加利用固定 k 的 Fekete 引理保证全部正 n 的根范数趋下确界（包括 inf=0）。圆盘和圆周用 n+1 个单位根的实际 Lagrange 最高系数恒等式及因子模，替代 Cauchy 公式而结论完全一致；相似变换通过实际仿射多项式及逆坐标保持首一和次数，零半径单点直接处理。
- 53–85 theorem h-52fa5676c1e5683a: 对任意非空复紧集，真实超限直径 d(E) 等于真实首一多项式 Chebyshev 常数 t(E)，含有限及无限紧集、零容量情形。 实际 Fekete 节点因子 P_i 首一且次数 n，移动节点时其余点对乘积消去，逐因子给 t_n 上界；所有 P_i 节点模之积为 Vandermonde 平方，从而根范数≤d_{n+1}。每个次数的真实最优首一多项式产生上三角对角一的基列变换，实际行列式经排列展开估计 n!∏ t_j。对数归一化误差用常数 C 统一有限前缀，log n/n→0；反证取 t<B<d，无须假定 t>0。有限点集 Vandermonde 及首一范数最终为零。
- 89–93 theorem h-a097594295886daa: 单位及任意正半径圆周/圆盘真实有限点 Vandermonde 极值平方为 n^n（单位半径），d_n=R n^(1/(n−1))；极限为 R，含正半径，零半径极限单点。 实际复欧氏空间 Gram-Schmidt 正交基和行列式模不变，证明 Hadamard（包括线性相关行）；根单位实际复指数本原根、互异、模1，首一根积恒等于 X^n−1，导数给每个节点因子模 n，故实际 Vandermonde 平方精确达到 n^n（等价于原文行列式绝对值 n^(n/2)）；真实圆盘和圆周包含夹逼、相似缩放及一般 d=t 得极限。
- 95–99 theorem h-b5a67fd05a2ebac7: 真实实区间作为复平面子集，首一复多项式最优范数 t_n([-1,1])=2^(1−n)，d=t=1/2；任意非退化 [a,b] 的 d=t=(b−a)/4。 由真实系数逐项取实部定义真实实多项式，证明首一和次数不变、实轴评估等于复值实部且范数不增；复化最优实 Chebyshev 多项式范数不变，复用冻结第3章完整交错最优性。真实根范数等于 2^(1/n)/2 并收敛；真实区间相似变换与首一多项式尺度定律得到一般区间。
- 103–107 exercise h-062a0c36748d6ed8: 真实 [-1,1] 的 d₂=2、d₃=2^(1/3)，两者严格大于 d=1/2。 实际 2×2、3×3 Vandermonde 行列式精确化为点对距离积；真实三点六种次序，L≤2，两个相邻间隔乘积≤L²/4，乘积≤2；真实 (-1,0,1) 取到上界，两点端点取到2。实幂归一化和严格比较。
- 109–113 exercise h-52fee2781c515012: 任意非空紧集 n+1 个互异实际 Fekete 点的对应 Lagrange 基在全域模≤1、节点取1、一致范数恰为1。 实际因子多项式归一化，分母因互异不为零；真实节点单点极值给模上界，原节点评估为1，实际一致范数精确。
- 115–119 exercise h-892dcc481cf29330: 真实闭半径3圆盘 t_n=3^n、d₄=3·4^(1/3)、d=t=3，有限根范数 t₃^(1/3)=3 严格小于 d₄。 应用上述实际圆盘端点公式而非独立数值假设，取具体次数并证明严格比较。另证未归一化 t₄ 与 d₄ 不等。
- 121–125 exercise h-c68adaaf6eab5410: 实际复有限集 {0,1,2} 的 d₂=2,d₃=2^(1/3),d₄=0 且后续均零，d=t=0；最小首一零范数次数3，由 X(X−1)(X−2) 达到。 真实三点有限集合基数3及包含于 [0,2]，利用已证区间极值给上界，并构造实际两点和三点达到。四点及更高次数必须重复；实际构造首一且次数3、每点零，若次数更低则实际多项式三个不同根推出零，矛盾首一。
- 127–131 exercise h-274ce7a68fe637f7: 真实 [2,6] 对任意 n≥1，t_n=2、d=t=1；真实首一多项式 P_n(x)=2 T_n((x−4)/2) 的次数 n、一致范数2。 精确相似关系、实际复化 Chebyshev 多项式及真实仿射复合，验证首一性、次数、范数以及在全部复数 x 上的精确候选评估公式。区间极限直接由一般公式。

Independent module reuses frozen Ch.3 ChebyshevExtremal. No shared-entry change.
