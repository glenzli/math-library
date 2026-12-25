# 第一百四十四章 变系数有理复合的特征增长与结式证书

第138章证明固定有理映射的复合特征按其次数放大。有理映射若随基点变化，其球面势函数不再具有一致的简单有界性，分子分母在特殊基点还可能出现共同零点。本章使用齐次多项式的结式，从圆周与局部赋值两方面同时控制误差，得到变系数版本的次数定律。结式的非零性记录泛型互素条件，也能把特殊点的公共零点损失变为可估计的误差。

## 144.1 齐次结式及两个 Bézout 恒等式

设 $K$ 为复平面上亚纯函数的域。给定 $P,Q\in K[w]$，$Q\ne0$，在 $K[w]$ 中互素，且 $d=\max(\deg P,\deg Q)\ge1$。定义齐次形式
$$
F(X,Y)=Y^dP(X/Y),\qquad G(X,Y)=Y^dQ(X/Y).
$$
它们为 $d$ 次齐次多项式，且在 $K[X,Y]$ 中互素：有限坐标的共同因子会给 $P,Q$ 的共同因子；若共同因子为 $Y$，则两个最高次数都低于 $d$，与定义矛盾。这里使用 $P$ 非零（否则互素迫使 $Q$ 常数，不能有 $d\ge1$）。

记 $\mathcal H_j$ 为 $K$ 上 $j$ 次齐次二元多项式的空间，考虑线性映射
$$
M:\mathcal H_{d-1}\times\mathcal H_{d-1}\to\mathcal H_{2d-1},
\qquad M(U,V)=UF+VG.
$$
两侧维数均为 $2d$。若 $UF=-VG$，互素性使 $G$ 整除 $U$；次数界迫使 $U=0$，再得 $V=0$。故 $M$ 可逆。取按单项式排序的矩阵，令 $\mathcal R=\det M\in K\setminus\{0\}$，即一个齐次结式（符号依基排序而定）。对 $\mathcal H_{2d-1}$ 中的两个端点单项式 $X^{2d-1},Y^{2d-1}$ 施用伴随矩阵 $\operatorname{adj}M$，得到
$$
\begin{aligned}
\mathcal R X^{2d-1}&=U_1F+V_1G,\\
\mathcal R Y^{2d-1}&=U_2F+V_2G,
\end{aligned}
$$
其中 $U_1,V_1,U_2,V_2$ 都是 $d-1$ 次齐次形式，其系数是原系数的次数至多 $2d-1$ 的多项式。因为伴随矩阵由 $(2d-1)$ 阶余子式组成，这个构造不会引入除以结式所致的额外分母。结式自身亦为原系数的次数 $2d$ 的多项式。

将 $P,Q$ 的非零系数统一列作 $c_1,\ldots,c_M$，定义增长账本 $H_c(r)=\sum_{\ell=1}^M T(r,c_\ell)$。这里的 $H_c$ 是非负实函数，而系数域仍为 $K$。第132章的特征加乘除不等式给
$$
T(r,\mathcal R)+T(r,1/\mathcal R)\le C_d H_c(r)+O(1).
$$
相同的多项式运算也控制四个伴随形式的系数。$d$ 固定时系数个数由 $2(d+1)$ 控制，因此常数可以取只依赖次数，固定系数函数在原点的规范化常数吸入 $O(1)$。

## 144.2 圆周对数大小的双侧界

设 $f$ 为复平面亚纯函数，$Q(f)$ 不恒为零，记 $h=P(f)/Q(f)$。在不落于零极点的普通基点处，令
$$
M_c(z)=\max(1,|c_1(z)|,\ldots,|c_M(z)|),\qquad W=\max(1,|f(z)|).
$$
$F(f,1)=P(f),G(f,1)=Q(f)$。直接的多项式上界给
$$
\max(|P(f)|,|Q(f)|)\le(d+1)M_c W^d.
$$
而第1节的两个 Bézout 式，取 $X=f,Y=1$，选择模为 $W$ 的那个坐标，结合伴随系数界得
$$
|\mathcal R| W^{2d-1}\le C_d M_c^{2d-1}W^{d-1}\max(|P(f)|,|Q(f)|).
$$
除以 $W^{d-1}$，得到下界
$$
C_d^{-1}|\mathcal R|M_c^{-(2d-1)}W^d
\le\max(|P(f)|,|Q(f)|).
$$
故两侧取对数并在圆周积分，记 $\langle\cdot\rangle_r$ 为圆周均值，
$$
\left|\left\langle\log\max(|P(f)|,|Q(f)|)\right\rangle_r-d\,m(r,f)\right|
\le C_d\sum_{\ell=1}^M m(r,c_\ell)+m(r,1/\mathcal R)+O(1).
$$
例如下界用 $\log|\mathcal R|\ge-\log^+|1/\mathcal R|$；上界用 $\langle\log M_c\rangle_r\le\sum_\ell m(r,c_\ell)$。零极点位于圆周有限个点，只形成可积对数奇性，不妨在其余满测度部分使用上述点态估计。于是右端为 $O(H_c(r)+1)$，其中常数独立于 $r$。

这个均值还不是 $m(r,h)$，因为仍须扣掉分母的对数平均；同一个分子分母公共因子也会在极点计数中消掉。下面独立估计这个局部账本。

## 144.3 共同赋值的精确账本

对非零亚纯函数 $u$，记 $\operatorname{ord}_\zeta u$ 为在 $\zeta$ 的带符号零阶（极点为负）。对于 $u\equiv0$ 约定赋值为 $+\infty$。定义原点 Laurent 首非零系数 $q_0$ 为 $Q(f)$ 的首系数。设
$$
\ell_\zeta=\min(\operatorname{ord}_\zeta P(f),\operatorname{ord}_\zeta Q(f)),\qquad
m_\zeta=\min(0,\operatorname{ord}_\zeta f).
$$
当 $r\ge1$，记加权有符号求和
$$
\mathfrak N_r(v)=v_0\log r+\sum_{0<|\zeta|<r}v_\zeta\log(r/|\zeta|).
$$
对于局部有限支持的赋值表这是有限和。因为 $h$ 的极阶在 $\zeta$ 恰为 $\operatorname{ord}_\zeta Q(f)-\ell_\zeta$，而
$$
m(r,h)=\left\langle\log\max(|P(f)|,|Q(f)|)-\log|Q(f)|\right\rangle_r,
$$
对 $Q(f)$ 用第132章 Jensen 公式可消掉分母全部带符号赋值，得到
$$
\boxed{T(r,h)=\left\langle\log\max(|P(f)|,|Q(f)|)\right\rangle_r-\log|q_0|-\mathfrak N_r(\ell).}
$$
此式也允许 $P(f)\equiv0$：此时比值为零、$\ell_\zeta=\operatorname{ord}_\zeta Q(f)$，Jensen 公式使右侧恰为零。又 $N(r,f)=-\mathfrak N_r(m)$，故欲补全次数定律只需控制 $\ell_\zeta-dm_\zeta$ 的积分计数。

在固定基点 $\zeta$ 取局部参数 $t=z-\zeta$，置
$$
X=t^{-m_\zeta}f,\qquad Y=t^{-m_\zeta}.
$$
这对全纯函数至少一项在 $t=0$ 非零；由齐次性，$\ell_\zeta-dm_\zeta=\min(\operatorname{ord}_\zeta F(X,Y),\operatorname{ord}_\zeta G(X,Y))=:L_\zeta$。令
$$
b_\zeta=\max(0,-\operatorname{ord}_\zeta c_1,\ldots,-\operatorname{ord}_\zeta c_M).
$$
显然 $L_\zeta\ge-b_\zeta$，因为 $X,Y$ 全纯，系数的极阶至多 $b_\zeta$。对第1节两式，取在 $\zeta$ 非零的坐标，左侧的赋值恰为 $\operatorname{ord}_\zeta\mathcal R$。右侧伴随系数的赋值至少 $-(2d-1)b_\zeta$，因此右侧赋值至少 $L_\zeta-(2d-1)b_\zeta$。得到
$$
-b_\zeta\le L_\zeta\le\operatorname{ord}_\zeta\mathcal R+(2d-1)b_\zeta,
\qquad
|L_\zeta|\le|\operatorname{ord}_\zeta\mathcal R|+2d b_\zeta.
$$
特别所有非零 $L_\zeta$ 都局限于系数的极点或结式的零极点，不会因 $f$ 具有很多极点就引入无法控制的额外项。对绝对值用上面的加权求和，
$$
|\mathfrak N_r(\ell-dm)|
\le N(r,\mathcal R)+N(r,1/\mathcal R)+2d\sum_\ell N(r,c_\ell)
=O(H_c(r)+1).
$$
$r\ge1$ 保证所有计数权非负。结合圆周估计与精确账本，得到变系数有理特征定律（Valiron–Mohon'ko 型恒等式）
$$
\boxed{T(r,P(f)/Q(f))=dT(r,f)+O(H_c(r)+1).}
$$
所有余项在 $r\ge1$ 上统一，并没有要求 $f$ 有限阶。$P,Q$ 必须先在系数域约分，否则形式次数会把共同因子当成实际复合增长。

## 144.4 小系数与有理系数

若全部 $T(r,c_\ell)=o(T(r,f))$ 且 $T(r,f)\to\infty$，则上式给 $T(r,h)/T(r,f)\to d$；若系数为常数则恢复第138章的 $O(1)$ 余项。如果系数全为基点有理函数 $c_\ell\in\mathbb C(z)$，第132章给 $H_c(r)=O(\log r)$，故
$$
T(r,P(f)/Q(f))=dT(r,f)+O(\log r).
$$
特别，若超越亚纯函数 $f$ 满足一个在 $\mathbb C(z)[w]$ 中非零的多项式等式 $P(f)=0$，那么 $P$ 不可能是非零常数；令 $Q=1$、$d=\deg P\ge1$，上式给 $0=dT(r,f)+O(\log r)$，即 $T(r,f)=O(\log r)$，由第133章的增长判据推出 $f$ 有理，矛盾。这又给出复平面上超越亚纯函数不能代数依赖于基点有理函数的独立增长证明。

## 习题

<div data-mb-exercise="ch144-ex01">

证明齐次 Sylvester 映射可逆，写出伴随矩阵给的两个 Bézout 恒等式及次数界。

</div>
<div data-mb-exercise="ch144-ex02">

推导两条圆周点态界及对数均值误差，说明结式零点位于圆周为何不妨碍积分。

</div>
<div data-mb-exercise="ch144-ex03">

从 Jensen 公式推导比值特征的共同赋值账本，证明局部公共阶偏差的双侧界及其积分总控制。

</div>
<div data-mb-exercise="ch144-ex04">

合并证明变系数有理增长定律，包括 $P(f)\equiv0$ 情形，解释为什么在系数域互素性不可省去。

</div>
<div data-mb-exercise="ch144-ex05">

证明基点有理系数的增长余项为 $O(\log r)$，并推出全平面超越亚纯函数不能满足非零的基点有理系数多项式方程。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十四章)
