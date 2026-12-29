# Approximation theory — Ch.25 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Ten source objects, all five paired exercise answers. Exact spans/declarations in JSONL. True polynomial Rodrigues derivatives, actual interval integral, real L² functions via MemLp, actual real root multiset, exact Christoffel–Darboux formula and normalized minimum.

- 7–13 definition h-d4b6837b07889f1c: 真实 Legendre 多项式 P_n 是 Rodrigues 的 n 阶实际解析导数除以2ⁿn!，次数恰 n、首项系数 L_n=(2n)!/(2ⁿ(n!)²)>0，且 P_n(1)=1、P_n(−x)=(−1)^nP_n(x)。 以教材的未平移 Rodrigues 多项式为对象，证明与 Mathlib 标准 shiftedLegendre 在 t=(1−x)/2 下的完全相同坐标表达；复用其 Rodrigues、常数项及对称性。Polynomial.derivative 与真实 iteratedDeriv 用标准 Semiconj 迭代桥接，非重复声明一个 shiftedLegendre。
- 15–24 theorem h-54461ff2fee707b4: 任意 n 正交于真实低次数实多项式空间，真实无权[-1,1]积分范数平方=2/(2n+1)，三项递推精确成立并覆盖 n=0。 真实区间积分分部积分 n 次、两端根的幂整除；精确 I_n 积分及递推、与 xⁿ 的内积、首项消去和范数证明。真实 polynomial span 和积分正定，三项递推由基正交、奇偶积分、最高项、相邻系数计算得到，未假定抽象正交系。
- 26–35 theorem h-8d47ea7940bc1c20: 真实 Legendre 多项式满足两个(25.3)微分等式；n≥1 时全部 n 根互异且在(−1,1)，其导数全部 n−1 根互异且在(−1,1)。 真实 Sturm–Liouville 多项式算子，自伴性通过端点消失的实际分部积分，次数与最高系数直接验证；另一微分式由已证递推的导数严格归纳。ODE 的任意阶真实多项式导数递推排除内部重根，再用真实内根乘积整除和无零点余因子在区间同号、积分非零与正交反证。Finset interleaving/Rolle 证明全部导数内根；实根 multiset 精确等于无重复 Finset，故单根条件实际完成。
- 39–52 theorem h-8707acd6322ddad3: 对任意实际 L²[-1,1] 函数，Legendre 正交投影最佳且唯一，由真实 CD 核积分给出；核非对角闭式及对角真实连续延拓、再生、范数平方=对角值>0。任意 y 固定且 p(y)=1 的次数≤n 多项式，整体最小平方范数 1/K_n(y,y)，唯一最优是归一化核。 实际 MemLp f 2 (volume.restrict Icc)、Hölder 积分乘积与真实 polynomial 空间，正交残差和精确平方能量等式。CD 望远镜使用已证明的三项递推，非对角闭式和连续延拓；再生式及积分能量正定给等式及唯一最小者，不使用抽象未实现的内积公理。
- 54–54 remark h-3c19692b062abb35: K_n(1,1)=(n+1)²/2，端点取一的实际最小平方范数2/(n+1)²。 用 P_j(1)=1 的精确有限和，代入真实最优者已证能量。
- 58–62 exercise h-2c7fbbde8f66c996: 真实递推给 P₂=(3x²−1)/2、P₃=(5x³−3x)/2，并直接展开积分证明真实平方范数2/5、2/7和 P₃,P₁ 内积零。 归纳递推在实际实数 x 处运算，显式二、三次式。按原文单项积分公式逐项重新计算平方和交叉项，不仅转引正交定理。
- 64–68 exercise h-09d18bbb39a271b0: 真实 x⁴ 的最佳二次 L² 逼近为 6x²/7−3/35，平方误差128/11025，唯一。 先由原 Legendre 递推求 P₄，证实际多项式 x⁴=(8/35)P₄+(4/7)P₂+1/5，正交投影精确删除 P₄；计算其真实范数并证明全体二次多项式的最小性、唯一性。
- 70–74 exercise h-e62e63dfb35428a4: 真实二次核 K₂(x,0)=9/8−15x²/8，0点取一唯一最小者1−5x²/3，积分平方范数8/9。 直接求核，归一化并代入已严格验证的最小能量和唯一性定理；量词遍历所有次数≤2的实际多项式。
- 76–80 exercise h-0fed226df04d4b46: 真实二次端点核 K₂(x,1)，端点取一唯一最小者(5x²+2x−1)/6，平方范数2/9；比较者(1+x)²/4确实取一，平方范数2/5，更大。 核与真实最优定理精确计算，比较者实际多项式、次数及真实积分换元/幂积分；严格不等式。
- 82–86 exercise h-8553c7d5d5bf187f: 真实导数多项式族P_n′（n≥1）在权1−x² 的内积下正交，范数平方2n(n+1)/(2n+1)；P₁′=1且范数4/3，次数恰n−1，所有次数从0开始且实际张成。 使用已验证的实际微分算子分部积分、真实正交与范数。导数次数/根精确结论及首项消去证明真实导数族逐次跨度；无须纳入零多项式 P₀′。

Independent new module using Mathlib shiftedLegendre with a proved exact coordinate transformation; no shared entry mutation.
