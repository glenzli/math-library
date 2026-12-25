# 第二百五十章 CGS 的 BiCG 残量多项式平方与放大风险

上一章的 BiCG 每步需要作用 $A$ 和 $A^T$，但有时程序只提供原矩阵作用，并没有相应的转置作用。一个自然的问题是能否用原递推的多项式构造新的求解过程，避免直接计算影子向量的每一步更新。共轭梯度平方 CGS 就是这样产生的：它以原算子中的多项式平方代替双向迭代，但其残量表现并不只是简单地把 BiCG 的误差收敛率平方。

## 250.1 从两向递推读出两个多项式

设处于第249章的实数精确算术场景，且假设基准 BiCG 的相应步骤均无故障。定义实多项式 $R_0(t)=P_0(t)=1$，并用 BiCG 的实系数递推

$$
R_{j+1}(t)=R_j(t)-\alpha_jtP_j(t),\qquad
P_{j+1}(t)=R_{j+1}(t)+\beta_jP_j(t).
$$

原残量、原方向可以表示为

$$
r_j=R_j(A)r_0,\qquad p_j=P_j(A)r_0 .
$$

影子对应量则是 $\widetilde r_j=R_j(A^T)\widetilde r_0$、$\widetilde p_j=P_j(A^T)\widetilde r_0$。这些等式直接由起点和两边相同的标量递推归纳得到。特别地，$R_j(0)=1$，$\deg R_j\le j$、$\deg P_j\le j$。

由于实多项式满足 $R_j(A^T)^T=R_j(A)$，有

$$
\rho_j=\widetilde r_j^T r_j
=\widetilde r_0^T R_j(A)^2r_0,\qquad
d_j=\widetilde p_j^T A p_j
=\widetilde r_0^T A P_j(A)^2r_0 .
$$

这里使用了同一矩阵的多项式可以交换。因此用于 BiCG 选择步长的内积，实际上只需调用原算子作用于相应的平方多项式向量，就有可能得到相同的标量。这是 CGS 不显式计算 $A^T$ 的代数基础。复数场景还需正确处理共轭的影子递推，不能不加修改地将实数证明套用。

## 250.2 如何实现平方残量而不形成平方矩阵

定义四个原算子向量（使用不同于上一章的记号以免混淆）：

$$
g_j=R_j(A)^2r_0,\quad
s_j=R_j(A)P_j(A)r_0,\quad
w_j=P_j(A)^2r_0,\quad
q_j=R_{j+1}(A)P_j(A)r_0 .
$$

在第 $j$ 步开始，已有 $g_j,s_j,w_j$，且 $g_0=s_0=w_0=r_0$。先计算 $Aw_j$，由上一节得

$$
\alpha_j=\frac{\widetilde r_0^Tg_j}{\widetilde r_0^TAw_j}.
$$

然后根据 $R_{j+1}=R_j-\alpha_jtP_j$，计算

$$
q_j=s_j-\alpha_jAw_j .
$$

残量平方的变化由普通多项式乘法得到：

$$
R_{j+1}^2
=R_j^2-\alpha_jt(R_jP_j+R_{j+1}P_j).
$$

于是令 CGS 近似解为 $z_0=x_0$，递推

$$
z_{j+1}=z_j+\alpha_j(s_j+q_j),\qquad
g_{j+1}=g_j-\alpha_j A(s_j+q_j).
$$

从 $g_0=b-Az_0$ 开始归纳，$g_j$ 正是 CGS 的真实原残量，而非对应 BiCG 残量向量的逐分量平方。每次仅计算两次原矩阵向量作用：$Aw_j$ 和 $A(s_j+q_j)$。

如果 $g_{j+1}=0$，可以直接停止；否则需要计算

$$
\beta_j=\frac{\widetilde r_0^Tg_{j+1}}{\widetilde r_0^Tg_j}.
$$

由 $P_{j+1}=R_{j+1}+\beta_jP_j$，可以把下一步两个向量更新为

$$
\begin{aligned}
s_{j+1}&=g_{j+1}+\beta_jq_j,\\
w_{j+1}&=s_{j+1}+\beta_j(q_j+\beta_jw_j).
\end{aligned}
$$

第一行等于 $R_{j+1}(A)P_{j+1}(A)r_0$；第二行展开成 $g_{j+1}+2\beta_jq_j+\beta_j^2w_j$，恰为 $P_{j+1}(A)^2r_0$。这就完整闭合了 CGS 的原算子递推，并证明在基准 BiCG 标量均有定义时，它确实产生了平方残量多项式。

## 250.3 平方残量究竟带来什么

从多项式关系有

$$
g_j=R_j(A)r_j,\qquad
\|g_j\|_2\le\|R_j(A)\|_2\|r_j\|_2 .
$$

若 $A$ 为实正规矩阵（必要时使用复酉谱分解），则 $\|R_j(A)\|_2=\max_{\lambda\in\sigma(A)}|R_j(\lambda)|$，而实际残量在各谱分量上的乘数由 $R_j(\lambda)$ 变为 $R_j(\lambda)^2$。例如如果所有活跃谱分量上的乘数绝对值不超过 $\varepsilon<1$，则

$$
\|g_j\|_2\le\varepsilon^2\|r_0\|_2 .
$$

这正是平方方法的潜在加速解释。若 $A$ 可对角化但非正规，写 $A=S\Lambda S^{-1}$，则最多可以依据对角化条件数得 $\|g_j\|_2\le\|S\|_2\|S^{-1}\|_2\max_\lambda|R_j(\lambda)|^2\|r_0\|_2$；没有条件数控制时，不能只依赖特征值上的乘数判断原残量。在不可对角化时，还可能出现多项式在 Jordan 块上的导数项。

即使在正定对角矩阵上，$R_j$ 也不一定在每个特征值上绝对值小于1。以 $A=\operatorname{diag}(1,4)$、$r_0=\widetilde r_0=(2,1)^T$ 为例，初始 $\rho_0=5,d_0=8$，$\alpha_0=5/8$。于是 $R_1(t)=1-5t/8$，其在两个特征值上的取值分别为 $3/8,-3/2$。对应原 BiCG 残量及 CGS 残量为

$$
r_1=(3/4,-3/2)^T,\qquad
g_1=(9/32,9/4)^T .
$$

前者的二范数小于初始范数 $\sqrt5$；后者的第二个分量已大于初始范数。这个简单反例证明平方残量并不意味着每一步更稳，也不意味着 CGS 原残量非增。小于1的谱乘数被加强抑制，而大于1的谱乘数也被加强放大。

## 250.4 故障与有限步结论的正确读法

在精确算术中，CGS 中分子 $\widetilde r_0^Tg_j$ 和分母 $\widetilde r_0^TAw_j$ 与基准 BiCG 的 $\rho_j,d_j$ 完全相等。故当普通 BiCG 在尚未求解时发生零分母故障，CGS 的普通递推也可能发生相同故障。若此时 CGS 本身已有零残量则应直接成功停止，不再要求定义下一步的标量。

如果基准 BiCG 在第 $m$ 步得到精确解（此前标量均可正常生成），则 $R_m(A)r_0=0$，继而 $g_m=R_m(A)R_m(A)r_0=0$。所以 CGS 在相应步骤也达到零残量（若提前达到可以更早停止），而无需计算影子算子作用。注意每步两次 $A$ 作用使平方残量多项式次数最多为 $2m$，这种有限步性质不表示只花费了 $m$ 次矩阵向量乘法。

此外 CGS 使用的 $\rho_j$ 仍是与固定影子起点的内积，不是 $\|g_j\|_2^2$；即使原矩阵正定，数值实现中的分母与系数误差也不可与普通共轭梯度的能量单调性混为一谈。

## 250.5 短递推的真实残量差额及替换边界

平方所带来的峰值放大也可能使舍入误差被积累。假设实际解和残量更新在浮点运算中可写作

$$
\widehat z_{j+1}=\widehat z_j+\widehat\alpha_j \widehat u_j+\delta^z_j,
\qquad
\widehat g_{j+1}=\widehat g_j-\widehat\alpha_j (A\widehat u_j+e_j)+\delta^g_j,
$$

其中 $\widehat u_j$ 是实际形成的 $s_j+q_j$，$e_j$ 描述本次矩阵作用的误差，两个 $\delta$ 表示更新的舍入缺陷。实际残量与递推残量的差记为 $D_j=b-A\widehat z_j-\widehat g_j$。两式相减严格得到

$$
D_{j+1}=D_j-A\delta^z_j+\widehat\alpha_j e_j-\delta^g_j .
$$

因此有逐步误差预算

$$
\|D_m\|_2
\le \|D_0\|_2+
\sum_{j=0}^{m-1}
\left(\|A\|_2\|\delta^z_j\|_2+
|\widehat\alpha_j|\|e_j\|_2+\|\delta^g_j\|_2\right).
$$

即使递推残量很小，也应独立地重新计算实际 $b-A\widehat z_j$ 或得到可靠的差额上界后才宣布收敛。若将递推残量直接替换为真实残量，而不同时调整其他搜索向量，之前的平方多项式恒等式一般不再成立。较清楚的保护方式是在重新计算残量后重启新的 CGS 过程，重新初始化相应向量与影子起点；更复杂的残量替换策略需要额外的递推修复和分析。

## 习题

<div data-mb-exercise="ch250-ex01">

取 $A=\operatorname{diag}(1,4)$、$r_0=\widetilde r_0=(2,1)^T$，用 CGS 原算子递推实际计算第一步的 $\alpha_0,q_0,z_1,g_1$（$x_0=0,b=r_0$），并验证 $g_1=b-Az_1$。

</div>

<div data-mb-exercise="ch250-ex02">

假设已知 $R_{j+1}=R_j-\alpha_jtP_j$、$P_{j+1}=R_{j+1}+\beta_jP_j$。逐式证明 CGS 后续两个方向更新 $s_{j+1}=g_{j+1}+\beta_jq_j$、$w_{j+1}=s_{j+1}+\beta_j(q_j+\beta_jw_j)$ 确实对应目标多项式。

</div>

<div data-mb-exercise="ch250-ex03">

设 $A$ 为 Hermitian 矩阵，实多项式 $R(t)$ 在所有活跃特征值上的绝对值不超过 $0.2$。证明 $\|R(A)^2r_0\|_2\le0.04\|r_0\|_2$；再解释这个结论为何不能仅从 $\|R(A)r_0\|_2\le0.2\|r_0\|_2$ 出发推出。

</div>

<div data-mb-exercise="ch250-ex04">

取 $A=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$、$r_0=\widetilde r_0=e_1$。计算 CGS 的第一步标量分子和分母，说明不显式使用转置是否足以避免 BiCG 的零分母故障。

</div>

<div data-mb-exercise="ch250-ex05">

设三次残量更新满足 $\|D_0\|_2\le10^{-9}$、$\|A\|_2\le4$，每步 $\|\delta^z_j\|_2\le 2\cdot10^{-9}$、$\|e_j\|_2\le 3\cdot10^{-8}$、$\|\delta^g_j\|_2\le10^{-9}$，三步 $|\widehat\alpha_j|$ 分别为1、2、4。计算残量差额上界；若递推残量范数为 $10^{-7}$，判断是否能认证真实残量低于 $3\cdot10^{-7}$。

</div>

[本章习题解答](SOLUTIONS.md#第二百五十章)
