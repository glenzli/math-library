# 第十三章　按度数标记与条件高斯极限

只看几处标签时，Prüfer 字里的占位数近似彼此独立；把叶和二度顶点都数完时，这个近似却会给出错误的波动。原因是整棵树已经用完了固定数目的字位，一个盒子的纸条不能凭空增减。本章利用带标记的系数公式记录各类顶点，再把系数提取写为圆周积分。这样可以保留总数约束，求出叶数和有限组度数计数的联合极限。

## 13.1　两个独立的标记：纸条与顶点类型

在 $[n]$ 上均匀选树，设 $C_j=\deg(j)-1$，$N_r=\#\{j:C_j=r\}$。取有限的非空集合 $J\subseteq\mathbb Z_{\ge0}$，用变量 $u_r$ 标出 $r\in J$ 型的盒。设纸条总数 $m=n-2$。一个盒收 $k$ 张纸条贡献 $z^k/k!$，若 $k\in J$ 再乘 $u_k$。把 $m$ 个带编号字位分给 $n$ 个盒后乘 $m!$，除以所有 $n^m$ 个字，得到
$$
\mathbb E\prod_{r\in J}u_r^{N_r}
=\frac{m!}{n^m}[z^m]
\left(e^z+\sum_{r\in J}(u_r-1)\frac{z^r}{r!}\right)^n.
\tag{13.1}
$$
这里 $z$ 的次数记录的是纸条数，$u_r$ 的次数记录的是某种盒的数目，两个次数互不替代。

引入独立的 Poisson 变量 $X_1,\ldots,X_n$，参数均为 $1$，记 $S_n=\sum_j X_j$。给定 $S_n=m$ 时，占位向量 $(X_j)_j$ 与 $(C_j)_j$ 同分布：对 $\sum_j x_j=m$，联合概率为 $e^{-n}/\prod_j x_j!$，而 $\mathbb P(S_n=m)=e^{-n}n^m/m!$，所以条件概率恰为 $m!/(n^m\prod_j x_j!)$。这使得计算只需用一个盒的特征函数，但不会丢掉总数条件。

## 13.2　保留一个整数条件的联合极限

记 $p_r=e^{-1}/r!$、$v_r=p_r(r-1)$（$r\in J$），把 $p=(p_r)_{r\in J}$ 和 $v=(v_r)_{r\in J}$ 看作向量。令 $Q$ 是单盒指示向量的协方差矩阵，
$$
Q_{rs}=p_r\mathbf 1_{\{r=s\}}-p_rp_s .
$$
因为 $X$ 在 $\{X=r\}$ 为 $r$，指示变量与 $X$ 的协方差是 $v_r$；而 $\operatorname{Var}X=1$。

**定理 13.1（有限组度数计数的联合极限）。** 向量
$$
\left(\frac{N_r-np_r}{\sqrt n}\right)_{r\in J}
\quad\text{依分布趋于}\quad
\mathcal N(0,\Sigma),\qquad \Sigma=Q-vv^{\mathsf T}.
\tag{13.2}
$$
有限集合 $J$ 固定，不随 $n$ 增长。矩阵 $\Sigma$ 正定。可以把 $np_r$ 换成 $\mathbb E N_r$。

**证明。** 令 $Y=(\mathbf 1_{\{X=r\}}-p_r)_{r\in J}$，$X$ 为一盒的 Poisson 变量。记
$$
\phi(a,\theta)=\mathbb E e^{i a\cdot Y+i\theta(X-1)}.
$$
固定实向量 $t$。对整数 $k$ 有 $(2\pi)^{-1}\int_{-\pi}^{\pi}e^{i\theta k}\,d\theta=\mathbf 1_{\{k=0\}}$。将它用于 $k=S_n-(n-2)$，并利用独立性，得 (13.2) 左侧向量在 $t$ 处的特征函数
$$
\frac{\displaystyle\int_{-\pi}^{\pi}e^{2i\theta}\phi(t/\sqrt n,\theta)^n\,d\theta}
{\displaystyle\int_{-\pi}^{\pi}e^{2i\theta}\phi(0,\theta)^n\,d\theta}.
\tag{13.3}
$$
分母等于 $2\pi\mathbb P(S_n=n-2)>0$。

取 $\theta=y/\sqrt n$。对每个固定 $y$，实变量 $t\cdot Y+y(X-1)$ 的均值为零、方差为 $t^{\mathsf T}Qt+2y\,t\cdot v+y^2$，且三阶绝对矩有限。指数函数的二阶 Taylor 展开给
$$
\phi(t/\sqrt n,y/\sqrt n)^n
\longrightarrow \exp\left(-\frac{t^{\mathsf T}Qt+2y\,t\cdot v+y^2}{2}\right).
\tag{13.4}
$$

还须确保主区以外的积分不会留下另一项。取两个相邻非负整数 $k,k+1$ 都不属于 $J$，令 $c=\mathbb P(X=k)\mathbb P(X=k+1)>0$。这两处的 $Y$ 值完全相同。用独立副本把 $|\phi|^2$ 写成两个相位差的余弦期望，则所有 $1-\cos$ 项非负，仅保留这两个取值的两种次序就有
$$
1-|\phi(a,\theta)|^2\ge 2c(1-\cos\theta)\ge \frac{4c}{\pi^2}\theta^2,\qquad |\theta|\le\pi.
$$
后一个不等式来自 $\sin s\ge 2s/\pi$ 在 $0\le s\le\pi/2$ 上成立。由 $1-h\le e^{-h}$ 得 $|\phi(t/\sqrt n,y/\sqrt n)|^n\le e^{-2cy^2/\pi^2}$，在积分范围内与 $n$ 无关。变换后的两个积分在区间外置零，分别乘去 $1/\sqrt n$，支配收敛就适用。令 $b=t\cdot v$。对 (13.4) 用 $y^2+2by=(y+b)^2-b^2$ 完成平方，分子与分母的高斯积分公因子消去，(13.3) 的极限是
$$
\exp\left(-\frac{t^{\mathsf T}Qt-b^2}{2}\right).
$$
它是协方差 $\Sigma$ 的高斯特征函数；由特征函数连续性定理得到联合收敛。

最后，$t^{\mathsf T}\Sigma t=\operatorname{Var}(t\cdot Y-b(X-1))$。若此方差为零，该零均值变量在每个 Poisson 取值处都为零。比较 $k,k+1$ 先得 $b=0$，再比较 $k$ 和每个 $r\in J$ 得 $t_r=0$。故矩阵正定。单个盒为二项分布，固定 $r$ 时
$$
\mathbb P(C_j=r)=\binom{n-2}{r}n^{-r}(1-1/n)^{n-2-r}=p_r+O(n^{-1}),
$$
因为前一个因子为 $(1+O(n^{-1}))/r!$，后一个为 $e^{-1}(1+O(n^{-1}))$。所以以实际均值居中仅相差 $O(1/\sqrt n)$，极限不变。$\square$

## 13.3　叶数少掉的方差从哪里来

取 $J=\{0\}$，设 $p=e^{-1}$。单盒不受约束时，指标方差为 $p(1-p)$。给定全体盒的总占位后，叶数的极限方差系数是
$$
p(1-p)-(-p)^2=p-2p^2.
$$
这与命题 11.3 的直接计算相同。一般地，$vv^{\mathsf T}$ 扣掉的是与总占位方向同向的线性波动，而不是把每个计数都改成一个彼此独立的量。特别地，与总占位方向正交的线性组合，仍保留未条件化时的极限方差。

## 练习

<div data-mb-exercise="ch13-ex01">

**练习 13.1（两个标记一起数）。** 在五点均匀带标号树中，求 $\mathbb E[u^{N_0}w^{N_1}]$；用 (13.1) 和枚举长度为三的 Prüfer 字的重复类型各算一次。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2（均值不必只写首项）。** 写出 $n\ge3$ 时二度顶点数 $\mathbb E N_1$ 的精确值，并证明 $\mathbb E N_1=np+p/2+O(n^{-1})$，其中 $p=e^{-1}$。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3（叶和二度的差）。** 求 $J=\{0,1\}$ 时 $\Sigma$ 的各项，进而给出 $(N_0-N_1)/\sqrt n$ 的极限分布。解释为什么无需另外减均值的首项。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4（总数偏移一个波动尺度）。** 改为把 $n+\ell_n$ 个带编号的纸条均匀独立投进 $n$ 个盒，其中 $\ell_n$ 是整数且 $\ell_n/\sqrt n\to\lambda\in\mathbb R$。沿 (13.3) 的推导，求以 $np_r$ 居中的同一向量的极限均值和协方差。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5（哪种组合不丢方差）。** 取 $J=\{0,2\}$，证明 $N_0+2N_2$ 的线性组合在条件化后保留独立 Poisson 盒模型的极限方差系数。求其合适中心、极限分布及方差系数。

</div>

[查看本章题解](SOLUTIONS.md#第十三章)
