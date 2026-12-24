# 第七十二章　反向超收缩与穿越零指数的幂平均

第70章证明噪声算子可以在大于一的指数之间产生超收缩不等式。对于正函数，当幂指数降到一以下时，能否得到方向相反的估计？这一问题对于小事件的联合概率下界尤其重要。本章沿用 Gross 半群微分，但改变指数随时间的方向，利用负幂能量的符号，建立穿越零指数的反向超收缩，并证明常数阈值仍然最优。

## 72.1 正函数的广义幂平均

在均匀布尔立方体 $\Omega_n=\{-1,1\}^n$ 上工作，假设 $n\ge1$。对严格正函数 $f$ 和任意实指数 $r$，定义

$$
M_r(f)=
\begin{cases}
(\mathbb E f^r)^{1/r},&r\ne0,\\
\exp(\mathbb E\log f),&r=0.
\end{cases}
$$

虽然 $r>0$ 时和通常的 $L^r$ 表达一致，但当 $r<1$ 时不把它当成 Banach 范数。特别地负幂平均只先对严格正函数定义。$M_r$ 关于 $r$ 在零处连续：$\log\mathbb E e^{r\log f}=r\mathbb E\log f+O(r^2)$，除以 $r$ 后取极限得到 $\log M_0(f)$。有限空间保证此展开合法。

沿用第70章噪声半群 $P_t=T_{e^{-t}}$、生成元 $L$、Dirichlet 双线性形式 $\mathcal E(a,b)=\mathbb E[aLb]$。正性使 $P_t f>0$，且 $\mathbb E P_t f=\mathbb E f$。对固定 $r<1$，有

$$
M_r(P_tf)\ge M_r(f).
$$

若 $0<r<1$，由条件 Jensen 的凹性得 $(P_tf)^r\ge P_t(f^r)$；若 $r<0$，凸性给 $(P_tf)^r\le P_t(f^r)$，但最后取 $1/r$ 次幂会反向；若 $r=0$，对凹函数 $\log$ 使用 Jensen。再取期望即可得到统一结论。

## 72.2 小于一的指数能量估计

对任意 $r<1$ 且 $r\ne0$，$a,b>0$，由第70章中同样的积分 Cauchy–Schwarz 估计（此处 $r-1<0$），

$$
\begin{aligned}
(a^{r/2}-b^{r/2})^2
&\le\frac{r^2}{4}(a-b)\frac{a^{r-1}-b^{r-1}}{r-1}\\
&=-\frac{r^2}{4(1-r)}(a-b)(a^{r-1}-b^{r-1}).
\end{aligned}
$$

推导时可令 $a\ge b$，将幂差写为 $(r/2)\int_b^a s^{r/2-1}ds$ 后平方；交换 $a,b$ 不影响结论。因为 $r-1<0$，乘积 $(a-b)(a^{r-1}-b^{r-1})$ 非正，整个右侧非负。逐坐标代入并使用 $D_i$ 中的因子 $1/2$（平方后 $1/4$），得

$$
\mathcal E(u^{r/2},u^{r/2})\le
-\frac{r^2}{4(1-r)}\mathcal E(u^{r-1},u).
$$

结合第63章的对数 Sobolev 不等式，

$$
\operatorname{Ent}(u^r)\le
-\frac{r^2}{2(1-r)}\mathcal E(u^{r-1},u).
$$

此式中 $\mathcal E(u^{r-1},u)\le0$；这个符号与第70章指数大于一时正好相反。

## 72.3 随时间下降的指数

固定 $0<p<1$，令 $u(t)=P_t f$ 及

$$
r(t)=1-(1-p)e^{2t},\qquad r'=-2(1-r).
$$

对所有 $t\ge0$，$r(t)<1$；它在唯一有限时间越过零。只要 $r(t)\ne0$，记 $N(t)=\mathbb Eu(t)^{r(t)}>0$，第70章的逐项微分完全同样适用（有限空间、$u(t)>0$），得到

$$
\frac d{dt}\log M_{r(t)}(u(t))
=\frac{r'}{r^2N}\operatorname{Ent}(u^r)
-\frac{\mathcal E(u^{r-1},u)}{N}.
$$

乘 72.2 的熵不等式以负系数 $r'/(r^2N)$，方向反转。因此第一项不小于 $\mathcal E(u^{r-1},u)/N$，与第二项抵消，从而该导数非负。

需要处理 $r(t)=0$ 的时刻。$u(t)$ 在有限时间邻域内保持统一的正下界和有限上界，于是 72.1 的零指数连续性展开在该邻域中一致成立；$M_{r(t)}(u(t))$ 连续通过零点。既然在零点两侧各自非减，跨越该点仍非减。因此

$$
M_{1-(1-p)e^{2t}}(P_tf)\ge M_p(f)\qquad(t\ge0).
$$

## 72.4 最优反向超收缩阈值

**定理 72.1。** 设 $0<p<1$，$q\le p$ 为有限实数，$0\le\rho\le1$。对严格正的实函数 $f$，有

$$
M_q(T_\rho f)\ge M_p(f)\quad\text{对所有 }f>0
\quad\Longleftrightarrow\quad
\rho\le\sqrt{\frac{1-p}{1-q}}.
$$

**证明（充分性）。** 固定 $q$，取 $t_0\ge0$ 使 $1-(1-p)e^{2t_0}=q$，即 $e^{-t_0}=\sqrt{(1-p)/(1-q)}$。若 $0<\rho\le e^{-t_0}$，令 $t=-\log\rho\ge t_0$，由上一节及固定指数 $q<1$ 的噪声平均不减性，

$$
M_q(P_t f)=M_q(P_{t-t_0}P_{t_0}f)\ge M_q(P_{t_0}f)\ge M_p(f).
$$

若 $\rho=0$，输出为常数 $\mathbb Ef$，而 $M_p(f)\le\mathbb Ef$（凹幂 Jensen）。

**证明（必要性）。** 因 $n\ge1$，令 $f_\epsilon=1+\epsilon x_1$，$0<\epsilon<1$。对任何固定实 $r\ne0$，两点 Taylor 展开给

$$
M_r(f_\epsilon)=1+\frac{r-1}{2}\epsilon^2+o(\epsilon^2).
$$

$r=0$ 时 $M_0(f_\epsilon)=\sqrt{1-\epsilon^2}=1-\epsilon^2/2+o(\epsilon^2)$，同一展开成立。噪声将 $\epsilon$ 替为 $\rho\epsilon$。若不等式对全体严格正函数成立，比较二次项得到 $(q-1)\rho^2\ge p-1$，即 $(1-q)\rho^2\le1-p$，得阈值的必要性。

另外若 $f\ge0$ 不恒零、$\rho<1$，则 $T_\rho f$ 在有限立方体上严格正，因为从任意输入到任意输出的噪声转移概率都正。将定理用于 $f+\epsilon$ 并令 $\epsilon\downarrow0$：左侧各实指数的平均对严格正输出连续，右侧的 $p>0$ 次幂平均对非负输入也连续，故定理在这些条件下可推广至非负函数。这将直接用于下一章的小集合指示函数。

## 72.5 习题

<div data-mb-exercise="ch72-ex01">

证明广义幂平均在零指数处连续，并用条件 Jensen 证明固定 $r<1$ 时 $M_r(P_tf)\ge M_r(f)$，分别处理正、负及零指数。

</div>

<div data-mb-exercise="ch72-ex02">

从有限差分的幂函数估计与对数 Sobolev 不等式导出 $r<1$、$r\ne0$ 时的熵能量界，解释右侧为什么非负。

</div>

<div data-mb-exercise="ch72-ex03">

利用随时间下降的指数 $r(t)$ 对幂平均求导，证明其非减，并详细处理穿过零指数的连续性。

</div>

<div data-mb-exercise="ch72-ex04">

证明定理 72.1 的全部必要性和充分性，写出 $p=1/2,q=-1$ 时的最大允许参数。

</div>

<div data-mb-exercise="ch72-ex05">

令 $f$ 为非空集合的指示函数，解释定理如何推广至此。取 $p=1/2,q=0$ 及满足定理的 $\rho<1$，证明噪声后各点取值的几何平均不小于原集合质量的平方。

</div>

[本章习题解答](SOLUTIONS.md#第七十二章)
