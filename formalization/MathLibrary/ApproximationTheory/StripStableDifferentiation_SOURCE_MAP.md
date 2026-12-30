# Approximation theory — Ch.69 iterative complex Bernstein gain and stable differentiation

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent derivative-gain line46, §69.3 lines48–70, paired ex3. Frozen exact complex Bernstein n_phase_bernstein proof, actual derivative recurrence and continuous-map norms, genuine noisy discrete data and residual operator. Exact original constants and true iterated derivatives; no later minimax claim. No shared entry change.

- 46–46 theorem h-c2d955809858dbf1: 真实任意复三角多项式 n 次频带的 r 阶迭代实导数仍在同一频带，一致范数 ≤n^r 原范数；真实平坦通带滤波导数增益 ≤3(2K)^r。 复用已验第53章单位相位旋转、实部在同频带、真实求导实部及精确 n Bernstein 不等式 n_phase_bernstein；本模块证明真实逐阶导数、同带、迭代范数，n=0及r=0包括。原69.2其余26–44不重复。
- 48–70 theorem h-accd0c843970a850: N≥3K：V_K(y)−p_K=V_K((f−p_K)|grid+η)；真实导数估计算法、原精确中间一致误差与最终 A_ar[M(K+1)^r exp(−a(K+1))+δ K^r]。 真实任意复杂观测误差向量，真实 pClass、真实截断和逐阶导数，不借助随机假设。真实线性再现、残差及完整真函数导数误差 sup。
- 115–119 exercise h-d79179017a820296: 实转复精确 Bernstein 已由冻结 n_phase_bernstein 完整执行；再结合真实滤波剩余、原中间误差界与 A_ar 两组成常数的逐项代数比较，获得最终一致范数。 配答3757–3769所有组成，包括真实相位旋转规范（冻结第53章）、迭代导数范数、实际低通再现与真残差、零阶和r阶尾界、显式6·2^r C_a0+2C_ar及3·2^r系数合并；复用前两源对象而非重复声明。
