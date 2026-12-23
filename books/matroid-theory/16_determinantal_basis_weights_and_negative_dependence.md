# 第十六章　随机选取一个基时，两列为什么相互排斥

给拟阵的元素各赋一个正权重，可以按权重乘积抽取一组基。第十一章的全幺模情形有一个简洁的行列式生成式；这里不只用它数基，还对权重求导，读出某一列以及两列同时被选中的概率。结果里会出现一个平方：两列在适合这些权重的内积里越相近，互相排斥就越明显。这个平方也把概率计算和生成多项式的几何联系起来。

## 16.1 行列式给出怎样的基分布

令 $A$ 是满行秩的实 $r$ 行矩阵，$r\ge1$，列为 $a_e$，由有限集 $E$ 标号。设 $A_B$ 取 $B\subseteq E$ 中的列。对变量 $z=(z_e)$，记
$$
M(z)=\sum_{e\in E}z_e a_ea_e^{\mathsf T},\qquad
Z_A(z)=\det M(z)=\sum_{|B|=r}\det(A_B)^2\prod_{e\in B}z_e .
\tag{16.1}
$$
最后一式是对 $A\operatorname{diag}(z) A^{\mathsf T}$ 使用 Cauchy–Binet。只有列拟阵的基有非零系数。若 $A$ 全幺模，非零的基系数都是 $1$；任意实表示只保证得到带行列式平方权的分布，不保证所有基有相同系数。

固定正权重 $w_e>0$。$M(w)$ 正定，因为对非零实 $v$，满行秩保证至少一个 $a_e^{\mathsf T}v$ 非零。对基定义
$$
\Pr(B)=\frac{\det(A_B)^2\prod_{e\in B} w_e}{Z_A(w)}.
$$
令 $I_e=\mathbf1_{\{e\in B\}}$。单项式是多重仿射的，即每一变量指数至多一，故 $w_e\partial_e Z_A/Z_A=\Pr(e\in B)$；对两个不同元素，$w_e w_f\partial_e\partial_f Z_A/Z_A=\Pr(e,f\in B)$。相减得到
$$
\operatorname{Cov}(I_e,I_f)=w_ew_f\,\partial_e\partial_f\log Z_A(w)\qquad(e\ne f).
\tag{16.2}
$$

## 16.2 导数的平方与半平面的无根性

**定理 16.1（行列式基分布的负相关）。** 在上述假设下，
$$
\Pr(e\in B)=w_e\,a_e^{\mathsf T}M(w)^{-1}a_e,\qquad
\operatorname{Cov}(I_e,I_f)
 =-w_e w_f\bigl(a_e^{\mathsf T}M(w)^{-1}a_f\bigr)^2\quad(e\ne f).
\tag{16.3}
$$
而且 $\log Z_A$ 在正权重区域上是凹函数。

**证明。** 对可逆实矩阵 $M$ 与方向 $H$，由 $\det(M+tH)=\det M\det(I+tM^{-1}H)$，以及后一行列式的一次项是 $t\operatorname{Tr}(M^{-1}H)$，得到 $\frac{\mathrm d}{\mathrm dt}\log\det(M+tH)|_{t=0}=\operatorname{Tr}(M^{-1}H)$（这里 $M$ 正定）。固定一个元素的变化方向为 $a_ea_e^{\mathsf T}$，给 $\partial_e\log Z_A=a_e^{\mathsf T}M^{-1}a_e$。再用恒等式 $M M^{-1}=I$ 求导，得 $\partial_f M^{-1}=-M^{-1}a_fa_f^{\mathsf T}M^{-1}$，所以混合导数恰为 $-\bigl(a_e^{\mathsf T}M^{-1}a_f\bigr)^2$，与 (16.2) 合起即证概率公式。

为看出凹性，不能仅检查混合偏导非正。记任意实权重方向为 $(h_e)$，$H=\sum_e h_ea_ea_e^{\mathsf T}$。沿这一方向的二阶导数为
$$
-\operatorname{Tr}(M^{-1}HM^{-1}H)
=-\operatorname{Tr}\left((M^{-1/2}HM^{-1/2})^2\right)\le0.
$$
因为括号内为实对称矩阵，其平方的迹是各实特征值平方之和。每条留在正权重区域的直线都得到凹函数，所以全域凹。$\square$

**命题 16.2（实稳定性）。** $Z_A$ 的系数为实数，且所有 $\operatorname{Im}z_e>0$ 时 $Z_A(z)\ne0$；这样的实多项式称为实稳定。

**证明。** 若 $M(z)v=0$ 对某个 $0\ne v\in\mathbb C^r$，则
$$
0=\operatorname{Im}(v^*M(z)v)
=\sum_e\operatorname{Im}(z_e)\,|a_e^{\mathsf T}v|^2.
$$
各权严格为正，所以每个 $a_e^{\mathsf T}v=0$。实矩阵满行秩在复数域依然满行秩，故 $v=0$，矛盾。于是 $M(z)$ 可逆。$\square$

负相关只描述两个元素同时被选的倾向，并不表示它们不能一起被选。下一章会用同一矩阵给出任意固定子集全部入选的概率。

## 习题

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 令三列为 $(1,0)^{\mathsf T},(0,1)^{\mathsf T},(1,1)^{\mathsf T}$，权重均为一。由直接枚举与公式 (16.3) 分别计算前两列的入选概率和协方差。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 在秩一时，允许某些列为零。写出 $Z_A$、各元素的入选概率与任意两元素的协方差，并说明零列如何体现。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 设 $A$ 是两个满行秩矩阵的块对角直和，按两列集分组。证明两个块各自选出的基是独立的，并用 (16.3) 核对跨块协方差。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 判定对固定实方向 $(h_e)$，$\log Z_A(w+th)$ 二阶导数何时为零。举例说明，即使 $Z_A$ 非常数，仍可能存在非零方向使这项为零。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 将练习 16.1 的末列改成 $(1,2)^{\mathsf T}$，仍取等权。列拟阵有没有变？三个基的概率是否不变？用这个例子说明区分“拟阵的基”与“表示给每个基的权”的必要性。

</div>

[查看本章题解](SOLUTIONS.md#第十六章)
