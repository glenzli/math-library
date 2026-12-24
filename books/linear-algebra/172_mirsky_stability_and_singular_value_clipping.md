# 第一百七十二章　Mirsky 奇异值稳定性与谱区间裁剪

正规矩阵的特征值可以利用谱定理进行整体匹配，但一般矩阵既可能非正规，也可能是矩形。奇异值则始终存在一组非负有序的数列，不需正规假设，并且上一章的非正规特征值失效现象不会直接发生在奇异值上。本章从 von Neumann 迹不等式证明奇异值平方和的扰动界，再把它用于整体谱误差、Lipschitz 谱统计以及把所有奇异值限制到指定区间的最近矩阵问题。

## 172.1 奇异值平方和的稳定性

**定理172.1（Mirsky 不等式的 Frobenius 情形）。** 对任意同型矩阵 $A,B\in\mathbb C^{m\times n}$，$r=\min(m,n)$，奇异值均按非增序排列，则
$$
\sum_{i=1}^r\bigl(\sigma_i(A)-\sigma_i(B)\bigr)^2
\le\|A-B\|_F^2.
\tag{172.1}
$$

**证明。** 写 $a_i=\sigma_i(A)$、$b_i=\sigma_i(B)$。奇异值分解给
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

这个证明既不要求矩阵方阵，也不要求其正规，原因是任何有限维实复矩阵都有奇异值分解，迹不等式本来就是对同型矩形矩阵成立的。对于复数特征值，配对可能需要排列；而奇异值已经按照非增序统一排序，故式 (172.1) 无须再选择配对。

## 172.2 谱分布与有效秩的误差控制

由 (172.1)，奇异值向量满足
$$
\|\sigma(A)-\sigma(B)\|_2\le\|A-B\|_F.
$$
另一方面，Cauchy–Schwarz 给
$$
\sum_i|\sigma_i(A)-\sigma_i(B)|
\le\sqrt r\,\|A-B\|_F.
\tag{172.2}
$$
因此可控制某些整体谱统计。

**命题172.2。** 若 $\varphi:[0,\infty)\to\mathbb R$ 为 $L$-Lipschitz 函数，则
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

对于 $t\ge0$，令 $N_A(t)=|\{i:a_i>t\}|$，表示严格超过给定阈值的奇异值数量。如果扰动给出 $\|A-B\|_{\mathrm{op}}\le\eta$，由第20章单项奇异值扰动界 $|a_i-b_i|\le\eta$，则有
$$
N_A(t+\eta)\le N_B(t)\le N_A(t-\eta)
\qquad(t\ge\eta).
\tag{172.4}
$$
确实，若 $a_i>t+\eta$，则 $b_i\ge a_i-\eta>t$；若 $b_i>t$，则 $a_i\ge b_i-\eta>t-\eta$。如果只知道 Frobenius 扰动界，可以用 $\|A-B\|_{\mathrm{op}}\le\|A-B\|_F$ 获得这一结论，但 (172.1) 还给出了多个奇异值误差共享一个整体平方预算的信息。

例如在满足 $|a_i-b_i|\ge\gamma>0$ 的编号集合上求和，每一项平方误差至少 $\gamma^2$，故此编号集合的大小至多 $\|A-B\|_F^2/\gamma^2$，可再对上界取整。这不是所有奇异值逐个独立使用同一个最大误差界，而是对可能出现明显变化的编号数量作出统一限制。

## 172.3 奇异值区间约束的最近矩阵

给常数 $0\le\ell\le u<\infty$，希望找到与给定矩阵 $A$ 最近的同型矩阵 $B$，同时要求其每个奇异值位于闭区间 $[\ell,u]$。若 $\ell>0$，这还强制矩阵具有最大可能秩 $r$。

定义裁剪函数
$$
c(s)=\min(u,\max(\ell,s)),\qquad s\ge0.
$$

**定理172.3。** 若 $A$ 的奇异值分解为 $A=\sum_{i=1}^r a_i p_i q_i^*$，则矩阵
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

反过来对任意可行矩阵 $B$，记其排序奇异值为 $b_i$。在实直线上，到闭区间 $[\ell,u]$ 中的最近点恰是裁剪值 $c(a_i)$：当 $a_i<\ell$ 最近端点为 $\ell$；当 $a_i>u$ 最近端点为 $u$；当 $a_i$ 本来就在区间中，距离零。故 $(a_i-b_i)^2\ge(a_i-c(a_i))^2$ 对全部 $i$ 成立。再由 (172.1)，
$$
\|A-B\|_F^2\ge\sum_i(a_i-b_i)^2\ge\sum_i(a_i-c(a_i))^2.
$$
与上面构造的可行矩阵的距离合并，即得最优性。$\square$

特别地若 $\ell=0$，这一构造将过大的奇异值压到 $u$ 而保留其他奇异值；即求到算子范数不超过 $u$ 的矩阵的 Frobenius 投影。若 $\ell=u=1$，则所有 $r$ 个奇异值均设为1，得到正交列或正交行的最近矩阵（依矩阵形状决定），这是第16章极分解近似思想的一个矩形推广。

## 172.4 唯一性与零方向

如果 $A$ 恰具有某些零奇异值且 $\ell>0$，裁剪将这些零方向变成非零方向。此时所选择的奇异向量组可能并不唯一，所以虽然定理172.3给一种最优矩阵，却不能无条件宣称唯一。最简单的例子是 $A=0$ 且 $[\ell,u]=[1,1]$：任意具有全部奇异值1的同型矩阵均可行，其 Frobenius 距离平方都是 $r$，所以存在多个最优矩阵。

若 $a_1>\cdots>a_r>0$，且裁剪值也严格递减并严格正，则可以由命题167.3得唯一性。实际上若某个 $B$ 最优，由 (172.6) 证明中每级不等式都需取等，标量最近点唯一性先给 $b_i=c(a_i)$。然后由 (172.1) 的取等推出
$$
\operatorname{Re}\operatorname{tr}(A^*B)=\sum_i a_i b_i.
$$
严格奇异值条件使命题167.3的取等刻画适用，因此 $B=\zeta B_0$、$|\zeta|=1$；而迹实部达到正的最大值要求 $\operatorname{Re}\zeta=1$，故 $\zeta=1$。这给出一个保证唯一性的充分条件，但当裁剪产生重奇异值时，需要其他论证才能判断唯一性，不能反过来直接断言不唯一。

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

**172.4** 给矩形 $A=\begin{pmatrix}3&0\\0&1\\0&0\end{pmatrix}$，构造与之最近且具有两列正交归一列向量的矩阵，并计算最小 Frobenius 距离。

</div>

<div data-mb-exercise="ch172-ex05">

**172.5** 令 $A=0_{2\times2}$，要求 $B$ 的两个奇异值均为1。给出两个不同的最优矩阵并求最小距离平方，以说明存在唯一奇异值列表不等于矩阵解唯一。

</div>
