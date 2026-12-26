# 第一百二十一章　独立加权样本的双标量预解式：唯一正解与两侧秩瓶颈

上一章用高斯矩阵的双侧酉不变性求出了可分离协方差的整体谱矩。如果样本各列具有不同正权重且条目不服从高斯分布，就不能随意改换坐标基来使用前一证明。本章从独立列出发建立两个耦合的负轴标量方程，并证明其解存在、唯一；由这些方程还可以计算任意两侧总体谱的零原子，解释何时变量方向秩不足、何时有效样本数不足。

## 121.1　独立加权列模型与留一列近似

设 $p/n\to\gamma\in(0,\infty)$，$A_p\succeq0$ 为确定变量总体矩阵，$\|A_p\|\le M_A$、经验谱收敛于 $H_A$。取确定样本权重 $b_{j,n}\in[0,M_B]$，其经验测度 $H_{B,n}=n^{-1}\sum_{j=1}^n\delta_{b_{j,n}}$ 弱收敛于 $H_B$。令 $\xi_j$ 为 $p$ 维独立条目向量，所有列与所有条目独立，均值零、二阶绝对矩一、四阶绝对矩统一有界，与第一百一十四章条件相同。定义
$$
y_j=A_p^{1/2}\xi_j/\sqrt n,\qquad
S_n=\sum_{j=1}^n b_{j,n} y_j y_j^* .
$$
这等价于上一章 $B_n$ 为确定非负对角矩阵的情形，但此处没有高斯假设。一般非对角 $B_n$ 会引入列间耦合，以下留一列推导不直接覆盖。

固定 $s>0$，记
$$
R=(S_n+sI)^{-1},\quad
R_j=(S_n-b_{j,n}y_j y_j^*+sI)^{-1},\quad
q_j=y_j^*R_jy_j,\qquad
d_n=\frac1n\mathbb E\operatorname{Tr}(A_p R).
$$
此时 $0\le d_n\le (p/n)M_A/s$，而秩一公式变成
$$
y_j^*R=\frac{y_j^*R_j}{1+b_{j,n}q_j}.
\tag{121.1}
$$

**引理 121.1（加权留列二次型共同近似）。** 对本章模型，$\mathbb E|q_j-d_n|=O(n^{-1/2})$，常数一致于所有列。

**证明。** 给定独立的 $R_j$，由 (114.2) 得 $q_j$ 与 $n^{-1}\operatorname{Tr}(A_p R_j)$ 的条件平均绝对误差为 $O(n^{-1/2})$。加上权重为 $b_{j,n}$ 的当前列，$R_j-R$ 为非负秩至多一矩阵，秩一更新等价于添加列 $\sqrt{b_{j,n}}y_j$，故引理 114.3 的迹减量界仍为 $1/s$，与权重具体数值无关。因 $\|A_p\|\le M_A$，加权迹除以 $n$ 后的误差不超过 $M_A/(ns)$。最后对 $(1/n)\operatorname{Tr}(A_p R)$ 应用有界差异，替换任一独立列导致变化至多 $2M_A/(ns)$，因对应共同背景增量的非负迹至多 $1/s$。如引理 115.1 的证明，指数尾界积分给其与期望 $d_n$ 的绝对误差为 $O(n^{-1/2})$。合并三种误差即得结论。证毕。

## 121.2　两个标量决定加权确定性等价

定义确定样本端标量
$$
c_n=\frac1n\sum_{j=1}^n\frac{b_{j,n}}{1+b_{j,n}d_n}.
$$
有 $0\le c_n\le M_B$，与 $d_n$ 一起构成有界的确定标量对。

**定理 121.2（可分离独立加权列的确定性等价）。** 对任意确定矩阵族 $D_p$，$\sup_p\|D_p\|<\infty$，有
$$
\operatorname{tr}_p D_p R-
\operatorname{tr}_p D_p(sI+c_n A_p)^{-1}\longrightarrow0
\tag{121.2}
$$
几乎必然，且两项期望差为 $O(n^{-1/2})$。

**证明。** 对任意确定有界矩阵 $C_p$，从 $I=sR+\sum_j b_{j,n}y_j y_j^*R$ 取加权迹并平均，使用 (121.1)：
$$
\operatorname{tr}_p C_p
=s\operatorname{tr}_p(C_p\mathbb ER)+
\frac1p\sum_j b_{j,n}\mathbb E\frac{y_j^*R_j C_p y_j}{1+b_{j,n}q_j}.
$$
给定 $R_j$，将二次型替换为 $a_j=n^{-1}\operatorname{Tr}(A_p R_jC_p)$，由 (114.2) 其平均绝对误差为 $O(n^{-1/2})$，且 $|a_j|\le (p/n)M_A\|C_p\|/s$。因分母恒不小于一、$b_{j,n}\le M_B$，引理 121.1 给
$$
\mathbb E\left|
\frac{b_{j,n}y_j^*R_j C_p y_j}{1+b_{j,n}q_j}
-\frac{b_{j,n}a_j}{1+b_{j,n}d_n}
\right|
\le M_B\mathbb E|y_j^*R_j C_p y_j-a_j|
+M_B^2\mathbb E(|a_j||q_j-d_n|)
=O(n^{-1/2}).
$$
再把 $R_j$ 换成 $R$，每个 $a_j$ 的绝对变化至多 $M_A\|C_p\|/(ns)$，因为 $R_j-R$ 非负且迹有界。求和并除以 $p$ 后得到
$$
\operatorname{tr}_p C_p=
\operatorname{tr}_p[C_p(sI+c_n A_p)\mathbb ER]+O(n^{-1/2}).
$$
误差一致于范数有界的 $C_p$。取 $C_p=D_p(sI+c_n A_p)^{-1}$，其范数至多 $\|D_p\|/s$，即得到 (121.2) 的期望形式。最后在加权归一化迹 $\operatorname{tr}_pD_pR$ 中更换任何一列，变化绝对值至多 $2\|D_p\|/(ps)$，由有界差异浓缩（实虚部分别）与 Borel–Cantelli，随机迹与其期望之差几乎必然趋零，得 (121.2)。证毕。

## 121.3　正耦合方程的存在、唯一性与整体谱

**定理 121.3（耦合正标量及整体谱）。** 每个固定 $s>0$，存在唯一非负解 $(d_s,c_s)$ 满足
$$
d_s=\gamma\int\frac{a}{s+c_s a}\,dH_A(a),\qquad
c_s=\int\frac{b}{1+b d_s}\,dH_B(b).
\tag{121.3}
$$
$S_n$ 的经验谱几乎必然弱收敛于确定概率测度 $\nu$，其负轴 Stieltjes 变换满足
$$
m_\nu(-s)=\int\frac1{s+c_s a}\,dH_A(a).
\tag{121.4}
$$
该 $\nu$ 与上一章同样两侧总体谱和长宽比的高斯可分离模型极限一致。

**证明。** 先证明存在。$d_n,c_n$ 都有确定有界区间，取任一收敛子列 $(d_n,c_n)\to(d,c)$。把 (121.2) 的期望形式应用于 $D_p=A_p$，乘 $p/n$，得到
$$
d_n=\frac pn\int\frac{a}{s+c_n a}\,dH_{A,p}(a)+O(n^{-1/2}).
$$
再用 $c_n$ 的定义与两总体测度的弱收敛，因为被积函数在有界变量区间连续且分母分别被 $s,1$ 统一控制，两式同时取极限，给 (121.3)。

其次证明唯一性。若 $H_A=\delta_0$，则必有 $d=0,c=\int b\,dH_B$；若 $H_B=\delta_0$，则 $c=0,d=\gamma s^{-1}\int a\,dH_A$；这两种退化情况都唯一。否则任一非负解必有 $d,c>0$。设 $(d_1,c_1),(d_2,c_2)$ 两解不同，第一式与第二式分别相减，得到
$$
\begin{aligned}
d_1-d_2&=-(c_1-c_2)P_{12},&
P_{12}&=\gamma\int\frac{a^2}{(s+c_1 a)(s+c_2 a)}\,dH_A,\\
c_1-c_2&=-(d_1-d_2)Q_{12},&
Q_{12}&=\int\frac{b^2}{(1+b d_1)(1+b d_2)}\,dH_B .
\end{aligned}
$$
若 $d_1=d_2$，第二式立即给 $c_1=c_2$，矛盾；否则两个相减等式要求 $P_{12}Q_{12}=1$。令
$$
P_{ii}=\gamma\int\frac{a^2}{(s+c_i a)^2}dH_A,\qquad
Q_{ii}=\int\frac{b^2}{(1+b d_i)^2}dH_B .
$$
因为 $s>0$ 且两个总体谱都有正质量在正轴上，逐点比较积分给
$P_{ii}<d_i/c_i$、$Q_{ii}<c_i/d_i$。由 Cauchy–Schwarz，
$$
P_{12}Q_{12}\le\sqrt{P_{11}Q_{11}P_{22}Q_{22}}<1,
$$
矛盾。因此解唯一，所有标量对的子列极限都必须等于 $(d_s,c_s)$，故全序列收敛。

在 (121.2) 中令 $D_p=I$，用 $\|A_p\|\le M_A$ 与 $H_{A,p}$ 的弱极限，得到负轴实际迹几乎必然趋于式 (121.4) 的右端。对所有正有理 $s$ 取可数交后，使用与定理 114.4 相同的紧性估计：经验谱尾质量 $\nu_n([s,\infty))\le2(1-s\operatorname{tr}_pR)$，而
$$
1-s\int\frac1{s+c_s a}dH_A(a)
=\int\frac{c_s a}{s+c_s a}dH_A(a)\le M_A M_B/s,
$$
因为 $c_s\le\int b\,dH_B\le M_B$。所以当固定大整数 $s$ 后令 $n$ 增大，尾质量最终可任意小，得经验谱一致紧。由负轴解析变换的唯一性识别所有弱子列极限，获得整体谱结论。对于高斯模型，确定的样本端总体可酉对角化而不改变标准复高斯律，因此相同两总体谱的高斯模型满足这些耦合方程，其整体谱极限唯一。由此非高斯加权列模型的弱谱极限与上一章的高斯可分离谱一致。证毕。

例如若样本权重恒一，$c_s=1/(1+d_s)$，(121.3) 就退化为第一百一十五章的单标量方程；若某些样本列权重为零，其分母仍然合法，且样本数归一化依然是总列数 $n$。这里的整体谱普适性没有给出一般非高斯非对角样本端协方差的结论，也没有直接保证无界谱矩测试的收敛。

## 121.4　任意两端总体谱下的零原子

设 $r_A=1-H_A(\{0\})$、$r_B=1-H_B(\{0\})$ 分别为两端极限总体谱的非零质量。

**定理 121.4（两侧秩瓶颈的零原子）。** 样本整体极限谱 $\nu$ 与伴随谱 $\underline\nu$ 分别满足
$$
\nu(\{0\})=\max(1-r_A,1-r_B/\gamma),\qquad
\underline\nu(\{0\})=\max(1-\gamma r_A,1-r_B).
\tag{121.5}
$$

**证明。** 若任一总体极限为 $\delta_0$，(121.3)–(121.4) 直接给 $m_\nu(-s)=1/s$、$\nu=\delta_0$；伴随谱也由维数关系为 $\delta_0$。故以下假定 $r_A,r_B>0$。对 $s>0$ 令
$$
u_s=s\,m_\nu(-s)=\int\frac{s}{s+c_s a}dH_A,\qquad
\widetilde u_s=\int\frac1{1+b d_s}dH_B.
$$
由 (121.3) 乘积关系，
$$
1-u_s=\frac{c_s d_s}{\gamma},\qquad
1-\widetilde u_s=c_s d_s.
\tag{121.6}
$$
故 $\widetilde u_s=1-\gamma+\gamma u_s$，与两侧归一化 Gram 谱的维数关系吻合。由于 $u_s=\int s/(s+x)d\nu(x)$，支配收敛给 $u_s\to q=\nu(\{0\})$；由线性关系，同时 $\widetilde u_s\to\tilde q=1-\gamma+\gamma q=\underline\nu(\{0\})$。而 $u_s\ge H_A(\{0\})=1-r_A$、$\widetilde u_s\ge H_B(\{0\})=1-r_B$，所以
$$
q\ge1-r_A,\qquad q\ge1-r_B/\gamma .
$$

反过来，假设 $\tilde q>1-r_B$。因为 $\widetilde u_s$ 是 $d_s$ 的函数，若 $d_s$ 沿某个 $s\downarrow0$ 子列趋于无穷，则由支配收敛，该子列 $\widetilde u_s\to H_B(\{0\})=1-r_B$，与假设矛盾。因此 $d_s$ 最终一致有界。由 (121.3)，$c_s=\int b/(1+b d_s)dH_B$ 最终有严格正常数下界，因 $r_B>0$。于是 $u_s=\int s/(s+c_s a)dH_A\to H_A(\{0\})=1-r_A$，仍由支配收敛。此情形中 $q=1-r_A$。若 $\tilde q$ 并不严格大于 $1-r_B$，则结合之前的下界必有 $\tilde q=1-r_B$，由维数关系得 $q=1-r_B/\gamma$。两种情况结合之前两个下界，推出 $q$ 恰为其最大值，再代入 $\tilde q=1-\gamma+\gamma q$ 得到伴随公式。证毕。

该结论并未要求两侧有限矩阵真的有对应数量的严格零总体特征值；原始总体谱的极限原子可能由小特征值聚集造成。由整体谱方程得到的最大值同时覆盖这种情形。

## 习题

[查看本章题解](SOLUTIONS.md#第一百二十一章)

<div data-mb-exercise="ch121-ex01">

**习题 121.1。** 取 $H_A=\delta_1$、$H_B=\delta_1$、$\gamma=1$、$s=1$。求 $d_s,c_s$ 两个耦合标量与 $m_\nu(-1)$，并同 MP 参数一的变换核对。

</div>

<div data-mb-exercise="ch121-ex02">

**习题 121.2。** 假定 $H_A=\delta_2$、$H_B=\delta_3$、$\gamma=1/2$、$s=6$。将 (121.3) 化为关于 $d_s$ 的二次方程，求唯一非负解及 $m_\nu(-6)$。

</div>

<div data-mb-exercise="ch121-ex03">

**习题 121.3。** 在唯一性证明中，解释何以当 $r_A,r_B>0,s>0$ 时有严格不等式 $P_{ii}<d_i/c_i$ 及 $Q_{ii}<c_i/d_i$。为什么不能把严格不等式简单替换为等号？

</div>

<div data-mb-exercise="ch121-ex04">

**习题 121.4。** 设 $H_A=\frac13\delta_0+\frac23\delta_1$、$H_B=\frac12\delta_0+\frac12\delta_3$，分别在 $\gamma=1/2$ 与 $\gamma=2$ 时计算样本及伴随谱的零原子，并辨认主导的秩瓶颈。

</div>

<div data-mb-exercise="ch121-ex05">

**习题 121.5。** 若把全部样本权重同时乘以 $k>0$，形式上等效为将 $H_B$ 作尺度 $k$ 的推前。利用 (121.3) 证明新的 $d_s,c_s$ 如何用旧模型在 $s/k$ 下的标量表示，并核对新的整体极限谱是旧谱的尺度变换。

</div>
