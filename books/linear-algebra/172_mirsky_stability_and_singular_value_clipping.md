# 第一百七十二章　Mirsky 奇异值扰动不等式与区间约束

奇异值可对任意有限维实或复矩阵定义，并按非增次序排列，无需正规性假设。本章从 von Neumann 迹不等式证明奇异值平方和的扰动界，并考察谱统计的 Lipschitz 估计及奇异值区间约束下的 Frobenius 最近矩阵问题。

## 172.1 奇异值差的平方和估计

**定理 172.1（Mirsky 不等式的 Frobenius 情形）。** 对任意同型矩阵 $A,B\in\mathbb C^{m\times n}$，设 $m,n\ge1$，$r=\min(m,n)$，奇异值均按非增序排列，则
$$
\sum_{i=1}^r\bigl(\sigma_i(A)-\sigma_i(B)\bigr)^2
\le\|A-B\|_F^2.
\tag{172.1}
$$

**证明。** 写 $a_i=\sigma_i(A)$、$b_i=\sigma_i(B)$。由奇异值分解得
$$
\|A\|_F^2=\sum_i a_i^2,\qquad
\|B\|_F^2=\sum_i b_i^2.
$$
再由定理167.2，
$$
\operatorname{Re}\operatorname{tr}(A^*B)
\le|\operatorname{tr}(A^*B)|\le\sum_i a_i b_i.
$$
因此
$$
\begin{aligned}
\|A-B\|_F^2
&=\|A\|_F^2+\|B\|_F^2
-2\operatorname{Re}\operatorname{tr}(A^*B)\\
&\ge\sum_i a_i^2+\sum_i b_i^2-2\sum_i a_i b_i\\
&=\sum_i(a_i-b_i)^2.
\end{aligned}
$$
这就是 (172.1)。$\square$

证明仅依赖奇异值分解及同型矩阵的迹不等式，故不要求矩阵为方阵或正规矩阵。对于复数特征值，配对可能需要排列；而奇异值均按非增次序排列，故式 (172.1) 无须再选择配对。

## 172.2 谱统计及阈值计数的扰动界

由 (172.1)，奇异值向量满足
$$
\|\sigma(A)-\sigma(B)\|_2\le\|A-B\|_F.
$$
另一方面，由 Cauchy–Schwarz 不等式得
$$
\sum_i|\sigma_i(A)-\sigma_i(B)|
\le\sqrt r\,\|A-B\|_F.
\tag{172.2}
$$
以下应用该估计研究谱统计量。

**命题 172.2（Lipschitz 谱统计扰动界）。** 若 $\varphi:[0,\infty)\to\mathbb R$ 为 $L$-Lipschitz 函数，则
$$
\left|\frac1r\sum_{i=1}^r\varphi(\sigma_i(A))
-\frac1r\sum_{i=1}^r\varphi(\sigma_i(B))\right|
\le\frac{L}{\sqrt r}\|A-B\|_F.
\tag{172.3}
$$

**证明。** 先取差的绝对值并使用三角不等式，再由 Lipschitz 性，
$$
\left|\frac1r\sum_i(\varphi(a_i)-\varphi(b_i))\right|
\le\frac Lr\sum_i|a_i-b_i|
\le\frac{L}{\sqrt r}\|A-B\|_F,
$$
最后一步为 (172.2)。$\square$

对于 $t\ge0$，令 $N_A(t)=|\{i:a_i>t\}|$，为严格超过该阈值的奇异值数目。若已知 $\|A-B\|_{\mathrm{op}}\le\eta$，由第20章单项奇异值扰动界 $|a_i-b_i|\le\eta$，则有
$$
N_A(t+\eta)\le N_B(t)\le N_A(t-\eta)
\qquad(t\ge\eta).
\tag{172.4}
$$
若 $a_i>t+\eta$，则 $b_i\ge a_i-\eta>t$；若 $b_i>t$，则 $a_i\ge b_i-\eta>t-\eta$。若仅已知 Frobenius 扰动界，可以用 $\|A-B\|_{\mathrm{op}}\le\|A-B\|_F$ 获得这一结论，但 (172.1) 还控制了所有奇异值差的平方和。

例如在满足 $|a_i-b_i|\ge\gamma>0$ 的编号集合上求和，每一项平方误差至少 $\gamma^2$，故此编号集合的大小至多 $\|A-B\|_F^2/\gamma^2$，可对上界向下取整。这是对误差达到给定阈值的指标数目的统一上界。

## 172.3 奇异值区间约束的最近矩阵

给定常数 $0\le\ell\le u<\infty$，考察与给定矩阵 $A$ Frobenius 距离最小的同型矩阵 $B$，约束为其每个奇异值位于闭区间 $[\ell,u]$。若 $\ell>0$，约束要求矩阵具有最大可能秩 $r$。

定义裁剪函数
$$
c(s)=\min(u,\max(\ell,s)),\qquad s\ge0.
$$

**定理 172.3（奇异值区间约束的最近矩阵）。** 若 $A$ 的奇异值分解为 $A=\sum_{i=1}^r a_i p_i q_i^*$，则矩阵
$$
B_0=\sum_{i=1}^r c(a_i)p_i q_i^*
\tag{172.5}
$$
是区间约束下的 Frobenius 最近矩阵，最小距离平方为
$$
\min_{\sigma_i(B)\in[\ell,u]\ \forall i}\|A-B\|_F^2
=\sum_{i=1}^r(a_i-c(a_i))^2.
\tag{172.6}
$$

**证明。** 因为裁剪函数单调不减，$a_i$ 非增推出 $c(a_i)$ 非增，而它们均在指定区间内。由于左右奇异向量正交归一，(172.5) 的奇异值正是这些 $c(a_i)$，故 $B_0$ 可行。直接计算
$$
\|A-B_0\|_F^2=\sum_i(a_i-c(a_i))^2.
$$

反过来对任意可行矩阵 $B$，记其排序奇异值为 $b_i$。实数到闭区间 $[\ell,u]$ 的唯一最近点为裁剪值 $c(a_i)$：当 $a_i<\ell$ 唯一最近点为 $\ell$；当 $a_i>u$ 唯一最近点为 $u$；当 $a_i$ 属于区间中，距离零。故 $(a_i-b_i)^2\ge(a_i-c(a_i))^2$ 对全部 $i$ 成立。再由 (172.1)，
$$
\|A-B\|_F^2\ge\sum_i(a_i-b_i)^2\ge\sum_i(a_i-c(a_i))^2.
$$
结合上述可行矩阵所达到的距离，即得最优性。$\square$

![区间为[2,5]时的标量裁剪曲线和四项奇异值的距离。低于2者提升至2，超过5者降至5，中间保留。原奇异值7、4、1、0到5、4、2、2的平方距离依次4、0、1、4，总和9。](assets/singular-value-interval-clipping.svg)

图 172.1　标量裁剪与习题 172.3 的距离平方。虚线表示恒等参考函数，实线为裁剪函数；竖直线段表示逐项误差。最优矩阵的 Frobenius 距离平方等于各误差平方之和。

特别地若 $\ell=0$，这一构造将超过上界的奇异值截为 $u$ 而保留其他奇异值；即求得算子范数不超过 $u$ 的矩阵的 Frobenius 投影。这一特例的最优矩阵总是唯一：该算子范数闭球为凸集；若不同的 $B_1,B_2$ 均为最优矩阵，其平均值仍可行，且 $\|A-(B_1+B_2)/2\|_F^2=(\|A-B_1\|_F^2+\|A-B_2\|_F^2)/2-\|B_1-B_2\|_F^2/4$，严格小于最优距离平方，矛盾。若 $\ell=u=1$，则所有 $r$ 个奇异值均设为1，得到列或行正交归一的最近矩阵（由矩阵形状决定），这是第16章极分解近似思想的一个矩形推广。

## 172.4 最近矩阵的唯一性与零奇异值

如果 $A$ 恰具有零奇异值且 $\ell>0$，裁剪将这些零方向变成非零方向。此时所选择的奇异向量组可能并不唯一，故定理172.3构造的最优矩阵不一定唯一。例如 $A=0$ 且 $[\ell,u]=[1,1]$：任意具有全部奇异值1的同型矩阵均可行，其 Frobenius 距离平方都是 $r$，所以存在多个最优矩阵。

若 $a_1>\cdots>a_r>0$，且裁剪值也严格递减并严格正，则由命题167.3可证明唯一性。实际上若某个 $B$ 最优，由 (172.6) 证明中各步不等式均须取等，标量最近点唯一性先给 $b_i=c(a_i)$。然后由 (172.1) 的取等推出
$$
\operatorname{Re}\operatorname{tr}(A^*B)=\sum_i a_i b_i.
$$
严格奇异值条件使命题167.3的取等条件适用，因此 $B=\zeta B_0$、$|\zeta|=1$；而迹实部达到正的最大值要求 $\operatorname{Re}\zeta=1$，故 $\zeta=1$。以上为矩阵最优解唯一的充分条件，但当裁剪产生重奇异值时，不能由此充分条件的失效推出最优解不唯一。

## 习题

<div data-mb-exercise="ch172-ex01">

**172.1** 取 $A=\operatorname{diag}(5,2,0)$、$B=\operatorname{diag}(4,1,3)$，计算排序奇异值向量的平方差和与矩阵 Frobenius 距离平方，验证 (172.1)。

</div>

<div data-mb-exercise="ch172-ex02">

**172.2** 对实数矩阵 $A,B$，假设 $r=100$、$\|A-B\|_F\le2$。估计奇异值平均绝对误差的上界，并证明相差至少 $1/2$ 的奇异值编号数不超过指定整数。

</div>

<div data-mb-exercise="ch172-ex03">

**172.3** 设 $A=\operatorname{diag}(7,4,1,0)$，要求最近矩阵的所有奇异值位于 $[2,5]$。求裁剪值、一个最优矩阵及最小 Frobenius 距离平方。

</div>

<div data-mb-exercise="ch172-ex04">

**172.4** 设矩形 $A=\begin{pmatrix}3&0\\0&1\\0&0\end{pmatrix}$，构造与之最近且具有两列正交归一向量的矩阵，并计算最小 Frobenius 距离。

</div>

<div data-mb-exercise="ch172-ex05">

**172.5** 令 $A=0_{2\times2}$，要求 $B$ 的两个奇异值均为1。给出两个不同的最优矩阵并求最小距离平方，以说明存在唯一奇异值列表不等于矩阵解唯一。

</div>
