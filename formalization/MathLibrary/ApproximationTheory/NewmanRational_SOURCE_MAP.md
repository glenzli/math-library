# Approximation theory — Ch.55 exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Nine verified exact source-object groups including five paired exercises. Genuine Newman rational construction, exact parity degrees, actual positive rational class and infimum, finite integer window, root-exponential error and scaling. Frozen local dependencies reused; no shared-entry change.

- 5–22 theorem h-86388981ca7fd13d: 真实有理类及下确界、实际 Newman 分子分母、全实轴正分母、偶函数及次数预算。 复用既有正分母 RationalClass，连续中值定理证明无零分母与正分母表示等价。定义实际多项式积和反射，正因子与绝对值严格积比较（零因子特列），全实轴分母正、反射偶性与真实次数上界、实际下确界的上下界传递。
- 24–32 theorem h-7efbe23ee4103519: 真实节点末项 α^{n−1} 内 0≤r≤x，原点区间显式误差 e^{−(n−1)/√n}。 节点指数递减，每个反射因子在该区间非负且被原因子支配，实际多项式乘积及严格正分母，两侧乘正分母得准确误差。
- 34–70 theorem h-6ec43f91acb3df1d: 实际 Q 比率与严格小于1、真实幂乘积窗口及误差代数式，精确 β^floor√n 及原文两个误差上界。 对数坐标严谨区间，真实有限节点因子绝对值积和窗口计数（配对习题中），真实正分母误差恒等及分子分母同时比较，给出原文常数和根指数项。
- 72–84 theorem h-0b62906851e8f569: 实际统一误差与真实最佳误差下确界 E_{n+1} 的根指数上界 C·e^{−c√n}，明确正常数和速率比较。 实际 √n 与 n−1、floor 半界，结合全域两个区域；用紧区间连续映射一致范数和已证有理类成员及下确界界。Mathlib 实际 exp 相对任意幂的极限，及单调比较证明几何指数比根指数更快。
- 88–92 exercise h-1266da897b89b794: 偶数 n：分子分母均 n 次；奇数 n：分子 n+1、分母 n−1，实际构造为偶有理且全实轴分母正。 真实首一积的最高与次高系数由 Polynomial.Monic.nextCoeff_prod 和严格正节点和给出；反射系数乘 (−1)^k，高阶系数逐项抵消及次高非零，准确 natDegree。偶性及正分母复用同模块主对象。
- 94–98 exercise h-3f71ffd62c315bbc: 节点处真实 r_n(±α^j)=|±α^j| 与原点区间非负和上界。 配对第一结论由同模块原点误差，实际反射积在第 j 节点零因子且原积正；具体计算有理值并利用偶性。
- 100–104 exercise h-29bd0b161226226a: 真实交集合内至少 floor√n 个整数，以及 γ=1/√n 的 β 逐因子收缩。 显式窗口 Finset，a=max(0,t−w),b=min(n−1,t+w)，b−a≥w；从 ceil a 起构造连续 floor w 个整数并证明全部落在窗口、真实卡数。真实指数比值及两段绝对值线性不等式得 β。
- 106–110 exercise h-42faea23e8450760: 一般 γ∈(0,1] 且 n−1≥1/γ，原点 e^{−(n−1)γ}、外区 2β^floor(1/γ)/(1−β)，γ=k/√n 精确上下缩放。 将已证一般窗口与 β 收缩应用到真实 q 比率；统一误差两区域最大值，证明 nγ 与 1/γ 在 γ=k/√n 时夹在正倍 √n 之间。
- 112–116 exercise h-a08df25ed1ab99cf: 任意 L>0 的实际多项式伸缩 R_n(x)=Lr_n(x/L)，准确次数上界及全实轴分母正，一致误差恰 L 倍，得到 LC e^{−c√n}。 真实分子分母分别复合 C L⁻¹*X 并缩放，实际求值、次数、正分母及区间类；通过 x↦x/L 和 t↦Lt 的双向一致范数比较给精确缩放。
