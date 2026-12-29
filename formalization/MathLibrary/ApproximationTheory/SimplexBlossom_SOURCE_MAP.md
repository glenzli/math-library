# Approximation theory — Ch.60 exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Ten verified exact source-object groups including five paired exercises. Actual finite sequence blossom, exact local subdivision coefficients, L1 diameter and extremal interval bounds, real barycentric subdivision/refinement with coverage, geometric contraction and convergence, quadratic nonnegative certificate and numerical sufficient-depth example. Frozen local dependencies reused; no shared-entry change.

- 5–20 theorem h-b662bdfbb8503145: 真实有限序列定义的对称多线性 blossom、对角线等于原 Bernstein 多项式及实际非负凸组合范围。 用真实 Fin n 颜色函数与多项式计数；逐输入重排置换保持 histogram，固定其余输入时有限积拆出本坐标并得到任意实线性组合。所有概率权重乘积和为1，实际对角线以冻结多项分布核验。
- 22–35 theorem h-4e42d34df19aaffa: 真实任意子单纯形顶点重复次数 blossom 系数，局部与全域多项式精确相等，系数范围经凸组合保留。 实际计数对应颜色序列存在性由冻结多项分布正值证明；同 histogram 的有限位置 fibers 等势给置换，故重复序列选取无关。逐输入实际乘积求和展开得一般局部极形式及其对角线评价；复合细分的局部系数公式。
- 37–64 theorem h-7c558e2241e23b4b: 真实 L1 单元直径，任意局部系数误差≤n B D(S)，实际全域最小/最大局部系数给双向误差，任意网格直径趋零则外区间收敛。 实际坐标绝对值和、凸组合直径及非空有界直径 sSup；逐位置误差的配答证明与实际终点极值。实际有限覆盖系数最小最大、全域真实极值存在并取得；对任意覆盖网格序列直径趋零给两端点极限。
- 66–84 theorem h-39dd1cd726f78613: 真实重心链细分、排序 ω 望远镜严格覆盖、相邻面重心分解及每轮 d/(d+1) 直径缩减，迭代真实覆盖和正系数终止。 非空有限面平均与实际重心凸组合；任意点对坐标逆序排列，ω_k=k(y_k−y_{k+1}) 非负、和1、每原坐标的尾差望远镜精确恢复。嵌套面差分解与 L1 凸包顶点界给收缩。有限子单元按全部排列迭代、覆盖与直径幂界、系数端点单调与极限，严格正时实际有限步证书。
- 86–88 theorem h-72bab9958b414fe5: 真实 (x₀−x₁)^2 原 Bernstein 系数(1,−1,1)，两个半区重心细分给非负真实全域证书，实际零点和任意有限升阶负系数。 实际两个半区覆盖全域，通过局部系数凸组合得非负证书；评价精确变为左右局部坐标平方，中点真实零。冻结 Ch59 奇偶中心升阶负系数与实际原多项式评价桥，说明非负不是严格正。
- 92–96 exercise h-13ec31b555773162: 实际 n=2 的双重颜色求和式、交换对称、固定另一输入线性及对角线实际值。 真实二次有限序列对应两颜色及计数 e_i+e_j，双重和直接给对称、多线性和对角线；凸组合性质复用本章一般证明。
- 98–102 exercise h-07ede217c31a0b2e: 实际有限覆盖局部系数的全域最小值和最大值；若每个子单元为原单元进一步细分，则精确最小下界非减、最大上界非增。 实际 Finset 局部系数值集合，确切 min/max 和成员区间；复合 blossom 子单元公式给每新局部系数仍落旧范围，实际 extremal 成员推出全域边界单调。
- 104–108 exercise h-c51075e445909a3e: 实际每次单输入误差≤B L1 距离，逐个替换 n 输入，覆盖上真实局部评价/全域区间。 真实独立序列首坐标拆分重心凸组合递推；逐输入替换实际差分、三角、局部系数误差（原定理），对每个局部点系数凸组合再结合真实覆盖和实际多项式极值，双向全域误差。
- 110–114 exercise h-579f246d8ccb7e42: d=2,n=3,B=2,μ≥1/4，实际第10轮全部局部系数严格正；由此特定充分界第9轮及以前不足。 真实迭代细分覆盖和直径幂上界，数值精确有理不等式12(2/3)^10<1/4，九轮值及其前轮反向不等式。
- 116–120 exercise h-37f0299c1c5b1e94: 真实二次双变量 blossom 计算两个半区的三系数(1,0,0)和(0,0,1)，中点恰为零。 实际左右半区顶点两个颜色列的 histogram 与局部系数对应，直接在二次极形式上分别核验六个值；全系数非负与中点函数值0精确区分严格正。
