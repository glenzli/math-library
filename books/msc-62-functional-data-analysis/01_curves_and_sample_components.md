# 第一章　一批曲线的主成分怎样由 Gram 矩阵读出

把三次实验的响应画在同一张图上，一条可能总体偏高，一条总体偏低，还有一条起得慢却较早回到基线。研究者希望用一两个共同的形状表达这些差别。若在每个采样点单独计算方差，就看不到一段升高与另一段回落是否经常同时出现。先把整条曲线当作一个向量，求出哪些形状合起来最能解释这批变化。

## 1.1　观测是一条平方可积曲线

全章使用实 Hilbert 空间 $H=L^2([0,1])$，内积和范数为

$$
\langle f,g\rangle=\int_0^1 f(t)g(t)\,\mathrm dt,\qquad
\|f\|^2=\langle f,f\rangle .
$$

这里的元素是平方可积函数按几乎处处相等取等价类。交换两个代表函数在一个孤立点的值，不会改变它们代表的元素，也不会改变任何内积。本章的观测是整条 $L^2$ 曲线。若实际数据只含有限网格上的数，需先另行指定如何把这些数对应到曲线。

**定义 1.1（样本均值与协方差算子）。** 给定正整数 $n$ 和曲线 $x_1,\ldots,x_n\in H$。令

$$
\bar x=\frac1n\sum_{i=1}^n x_i,\qquad
v_i=x_i-\bar x,\qquad
Cf=\frac1n\sum_{i=1}^n\langle v_i,f\rangle v_i\quad(f\in H).
$$

本章固定分母为 $n$，所以 $\langle Cf,f\rangle=n^{-1}\sum_i\langle v_i,f\rangle^2$ 是这批曲线在方向 $f$ 的**经验二阶矩**。由于 $\sum_i v_i=0$，它也等于中心化投影分数的经验方差。若它用于无偏估计总体协方差，分母为何改变留到[第二章](02_random_curves_and_covariance.md)讨论。

**命题 1.2（正性、秩和全部活动方向）。** 设 $V=\operatorname{span}\{v_1,\ldots,v_n\}$。则 $C$ 是有界正自伴算子，$\ker C=V^\perp$，$\operatorname{ran}C=V$。特别地 $r=\dim V\le n-1$。在 $V$ 上，$C$ 有一组正交归一的特征向量 $e_1,\ldots,e_r$ 和正特征值 $\lambda_1\ge\cdots\ge\lambda_r>0$。有

$$
\sum_{j=1}^r\lambda_j=\frac1n\sum_{i=1}^n\|v_i\|^2.
\tag{1.1}
$$

$r=0$ 时两侧均为零。

**证明。** 逐项用 Cauchy–Schwarz 得 $\|Cf\|\le(n^{-1}\sum_i\|v_i\|^2)\|f\|$。内积展开为 $\langle Cf,g\rangle=n^{-1}\sum_i\langle f,v_i\rangle\langle g,v_i\rangle$，所以算子自伴且非负。若 $Cf=0$，则 $\langle Cf,f\rangle=0$，其中每个平方必为零，因而 $f\in V^\perp$。反向由定义成立。$C$ 的值都在 $V$，且限制到有限维的 $V$ 时是单射，因此限制在 $V$ 上满射。$\sum_i v_i=0$ 给出秩界。对 $C|_V$ 用有限实对称矩阵的正交对角化，核的结论排除零特征值。最后按 $j$ 求和 $\lambda_j=\langle Ce_j,e_j\rangle$，在 $V$ 中展开每个 $v_i$ 的范数平方，得到式（1.1）。$\square$

方差较大的特征方向可记录较多的样本波动。虽然 $C$ 作用在无穷维空间，所有这些正特征方向只由有限个 $v_i$ 生成。

## 1.2　从曲线间的内积恢复这些方向

定义线性映射 $A:\mathbb R^n\to H$ 为 $Aw=n^{-1/2}\sum_i w_i v_i$，其伴随满足 $(A^\ast f)_i=n^{-1/2}\langle v_i,f\rangle$。据此得到

$$
C=AA^\ast,\qquad G=A^\ast A,\qquad
G_{ij}=\frac{\langle v_i,v_j\rangle}{n}.
$$

$G$ 是一张 $n\times n$ 的 Gram 矩阵。由于 $A\mathbf1=0$，其中 $\mathbf1\in\mathbb R^n$ 的各分量是 $1$，$G$ 至少有一个零方向。

**命题 1.3（正谱和分数）。** $C$ 与 $G$ 的正特征值及其重数相同。若 $G w=\lambda w$、$\lambda>0$、$\|w\|_2=1$，则 $e=Aw/\sqrt{\lambda}$ 是一个单位的 $C$ 特征向量。它在样本上的分数向量为 $(\langle v_i,e\rangle)_{i=1}^n=\sqrt{n\lambda}\,w$。

**证明。** $C Aw=A G w=\lambda Aw$，且 $\|Aw\|^2=w^\top G w=\lambda$。反向若 $Ce=\lambda e$ 且 $\|e\|=1$，取 $w=A^\ast e/\sqrt{\lambda}$。有 $\|A^\ast e\|_2^2=\langle Ce,e\rangle=\lambda$，且 $G A^\ast e=A^\ast Ce=\lambda A^\ast e$。两个构造在各自的 $\lambda$ 特征空间上互逆，于是重数相同。把 $e=Aw/\sqrt\lambda$ 代入 $A^\ast e$，再乘以 $\sqrt n$ 即得分数公式。$\square$

**例题 1.4（常量形状与倾斜形状）。** 取 $u(t)=1$、$w(t)=\sqrt{12}(t-1/2)$。积分直接给出 $\|u\|=\|w\|=1$、$\langle u,w\rangle=0$。观测

$$
x_1=2u+w,\qquad x_2=-2u+w,\qquad x_3=-2w.
$$

样本均值为零。在这两个方向上的分数分别是 $(2,-2,0)$ 和 $(1,1,-2)$，分数的乘积和为零。故 $Cu=(8/3)u$，$Cw=2w$。也可以计算

$$
G=\frac13
\begin{pmatrix}
5&-3&-2\\
-3&5&-2\\
-2&-2&4
\end{pmatrix}.
$$

向量 $(1,-1,0)^\top$，$(1,1,-2)^\top$ 和 $(1,1,1)^\top$ 分别对应 $8/3,2,0$。将前两个向量归一化后代入命题 1.3，得到的曲线方向分别是 $u,w$。零特征值只说明三个样本分数之间有一条线性关系，零方向不适用除以 $\sqrt{\lambda}$ 的恢复公式。

## 1.3　用有限个形状逼近整批曲线

对有限维子空间 $E\subset H$，记 $P_E$ 为正交投影。给定 $E$ 时，用 $\bar x+P_Ev_i$ 逼近第 $i$ 条曲线。每条曲线使用同一个方向空间 $E$，在空间内可以取各自的分数。

**定理 1.5（最优有限维重构）。** 固定非负整数 $q$。在全部 $q$ 维子空间 $E\subset H$ 中，

$$
\min_{\dim E=q}\frac1n\sum_{i=1}^n\|v_i-P_Ev_i\|^2
=\sum_{j>q}^{r}\lambda_j .
$$

当 $q\le r$ 时，前 $q$ 个正特征方向张成的空间给出一个最优解。若 $q>r$，任何包含 $V$ 的 $q$ 维空间都给出零误差。若 $1\le q\le r$ 且 $\lambda_q>\lambda_{q+1}$（令 $\lambda_{r+1}=0$），最优的子空间唯一。

**证明。** 对正交投影使用勾股定理，最小化余项等价于最大化 $n^{-1}\sum_i\|P_Ev_i\|^2$。设 $f_1,\ldots,f_q$ 是 $E$ 的标准正交基，展开得

$$
\frac1n\sum_i\|P_Ev_i\|^2
=\sum_{k=1}^q\langle Cf_k,f_k\rangle
=\sum_{j=1}^r\lambda_j a_j,\qquad
a_j=\|P_Ee_j\|^2.
$$

每个 $a_j$ 介于 $0$ 和 $1$。此外 $\sum_j a_j=\sum_k\|P_Vf_k\|^2\le q$。当 $1\le q\le r$，第 $q$ 个位置之后的总权重 $\sum_{j>q}a_j$ 至多是前 $q$ 个位置的空余额 $\sum_{j=1}^q(1-a_j)$。用 $\lambda_{q+1}$ 统一控制后面的特征值，得到

$$
\sum_{j=1}^q\lambda_j-\sum_{j=1}^r\lambda_j a_j
\ge\sum_{j=1}^q(\lambda_j-\lambda_{q+1})(1-a_j)\ge0 .
$$

取前 $q$ 个特征方向恰好达到等号，再用式（1.1）得到最小误差。若 $\lambda_q>\lambda_{q+1}$，等号迫使 $a_j=1$ 对 $j\le q$ 成立。由勾股定理，这些 $e_j$ 都属于 $E$，而 $E$ 的维数正好是 $q$，故子空间唯一。$q=0$ 时投影为零，结论就是式（1.1）。$q>r$ 时可向 $V$ 添入正交的方向，含 $V$ 的子空间投影保留所有 $v_i$，故误差为零。$\square$

例 1.4 若只保留一个方向，最优形状为 $u$，三条曲线的余项依次为 $w,w,-2w$。平均剩余能量为 $(1+1+4)/3=2$，恰是第二个特征值。若两个方向的方差相同，平均重构误差仍能确定，单独报告某一个方向就须考虑方向不唯一。

## 习题

<div data-mb-exercise="fda-01-01">

**1.1　相反的两条曲线。** 设 $u,w$ 是两个正交单位曲线，样本为 $u+w,-u-w$。求经验协方差的正特征值、单位方向及两个分数，再求一维重构的最小平均误差。

</div>

<div data-mb-exercise="fda-01-02">

**1.2　加一条零曲线。** 在例 1.4 的三个观测后加上第四个观测 $x_4=0$。求新的样本均值、正特征值与保留一个方向后的平均剩余能量。分母固定用样本数。

</div>

<div data-mb-exercise="fda-01-03">

**1.3　两种形状同样明显。** 设正交单位曲线为 $u,w$，样本恰是 $u,-u,w,-w$。求所有最优的一维重构子空间。说明选到其中一个方向是否足以确认另一条方向几乎没有波动。

</div>

<div data-mb-exercise="fda-01-04">

**1.4　有限网格给不出全部曲线。** 给定任意有限个采样点 $t_1,\ldots,t_m\in[0,1]$。构造两组由连续函数组成的曲线样本，它们在所有采样点上的读数均为零，但一组经验协方差为零，另一组有一个正特征值 $1$。每组只用两条曲线。

</div>

<div data-mb-exercise="fda-01-05">

**1.5　给曲线不同的权。** 设 $w_i>0$ 且 $\sum_i w_i=1$。以 $\bar x_w=\sum_iw_ix_i$ 居中，以这些权重定义协方差。找出相应的 Gram 矩阵与一个零向量。再用样本 $0,2u$（$\|u\|=1$）、权重 $1/4,3/4$ 算出唯一正特征值。

</div>
