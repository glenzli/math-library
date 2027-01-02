# 第一百四十四章 变系数有理复合的 Nevanlinna 特征与结式

第138章建立了固定有理映射复合的 Nevanlinna 特征乘法公式。对于系数依赖自变量的有理映射，相应球面势函数不再具有统一的有界性，且分子、分母在特殊点可能发生消去。本章利用齐次多项式结式，分别估计圆周均值及局部共同赋值的偏差，得到变系数情形下的特征增长公式。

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
映射的定义域与值域维数均为 $2d$。若 $UF=-VG$，由互素性知 $G$ 整除 $U$；次数限制推出 $U=0$，进而 $V=0$，故 $M$ 可逆。取单项式基下的矩阵，记 $\mathcal R=\det M\in K\setminus\{0\}$，即齐次结式（符号取决于基的排序）。对 $\mathcal H_{2d-1}$ 中的两个单项式 $X^{2d-1},Y^{2d-1}$ 施用伴随矩阵 $\operatorname{adj}M$，得到
$$
\begin{aligned}
\mathcal R X^{2d-1}&=U_1F+V_1G,\\
\mathcal R Y^{2d-1}&=U_2F+V_2G,
\end{aligned}
$$
其中 $U_1,V_1,U_2,V_2$ 都是 $d-1$ 次齐次形式，其系数是原系数的次数至多 $2d-1$ 的多项式。因为伴随矩阵由 $(2d-1)$ 阶余子式组成，这个构造不会引入除以结式所致的额外分母。结式自身亦为原系数的次数 $2d$ 的多项式。

将 $P,Q$ 的非零系数记为 $c_1,\ldots,c_M$，定义系数的总特征函数 $H_c(r)=\sum_{\ell=1}^M T(r,c_\ell)$。其中 $H_c$ 为非负实函数，系数域仍为 $K$。由第132章特征函数的加法、乘法与倒数估计，有
$$
T(r,\mathcal R)+T(r,1/\mathcal R)\le C_d H_c(r)+O(1).
$$
相同的多项式运算给出四个伴随形式的系数的特征上界。固定 $d$ 时系数个数不超过 $2(d+1)$，故相应乘法常数仅依赖于次数；各固定系数函数在原点的归一化常数包含在 $O(1)$ 内。

这里还用到多项式环 $K[X,Y]$ 为唯一分解整环，两个齐次形式的任一公因子可选为齐次的。事实上，非零齐次多项式分解为两个非零多项式时，最低及最高非零齐次部分的次数分别相加（整环中其乘积均非零），所以每个因子的最低、最高次数必相等。公因子去齐次若为常数，则该因子只能为某次 $Y$ 的常数倍；否则给出 $P,Q$ 的非常数公因子。这证明上文齐次互素性的完整代数依据。

## 144.2 圆周对数均值的双侧估计

设 $f$ 为复平面亚纯函数，$Q(f)$ 不恒为零，记 $h=P(f)/Q(f)$。在避开系数的极点、结式的零极点、$f$ 的极点及非恒零的 $P(f),Q(f)$ 的零极点的普通基点处（允许 $P(f)\equiv0$），令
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
下界估计利用 $\log|\mathcal R|\ge-\log^+|1/\mathcal R|$；上界估计利用 $\langle\log M_c\rangle_r\le\sum_\ell m(r,c_\ell)$。圆周上的零极点只有有限个，仅产生可积的对数奇性，故上述点态估计几乎处处成立。因而右端为 $O(H_c(r)+1)$，其中常数与 $r$ 无关。

上述均值尚不同于 $m(r,h)$，后者还需减去分母的对数均值；分子分母在共同零极点处的消去同时影响极点计数。下一节将估计相应赋值的积分和。

对于非恒零亚纯函数 $u$，若圆周经过零或极点 $\zeta=re^{i\theta_0}$，在该点附近写 $u(z)=c(z-\zeta)^k(1+O(z-\zeta))$，其中 $c\ne0$、$k\in\mathbb Z$。由于 $|re^{i\theta}-\zeta|\asymp|\theta-\theta_0|$，$\log|u(re^{i\theta})|$ 的绝对值由常数加 $|k|\,|\log|\theta-\theta_0||$ 控制，故可积。分子、分母不恒零者的有限个此类奇点不影响估计；若分子恒为零，则对数最大值为分母模的对数，仍可积。

## 144.3 共同赋值的积分恒等式及误差估计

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
该式亦适用于 $P(f)\equiv0$：此时比值恒为零、$\ell_\zeta=\operatorname{ord}_\zeta Q(f)$，由 Jensen 公式可知右端等于零。又 $N(r,f)=-\mathfrak N_r(m)$，故证明次数增长定律的剩余步骤是估计 $\ell_\zeta-dm_\zeta$ 的积分计数。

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
特别地，只有在系数极点或结式零极点处，$L_\zeta$ 才可能非零；原函数 $f$ 的极点计数不会产生此外的误差项。以其绝对值估计相应的加权和，
$$
|\mathfrak N_r(\ell-dm)|
\le N(r,\mathcal R)+N(r,1/\mathcal R)+2d\sum_\ell N(r,c_\ell)
=O(H_c(r)+1).
$$
条件 $r\ge1$ 保证所有计数权非负。合并圆周均值估计与赋值积分恒等式，得到变系数有理复合的 Valiron–Mohon'ko 型特征公式：
$$
\boxed{T(r,P(f)/Q(f))=dT(r,f)+O(H_c(r)+1).}
$$
上述余项在 $r\ge1$ 上统一，且不要求 $f$ 为有限阶。使用该公式前须将 $P,Q$ 在系数域中约分，否则形式次数未必等于实际的有理映射次数。

当 $f\equiv0$ 时约定 $\operatorname{ord}_\zeta f=+\infty$，故 $m_\zeta=0$，局部归一化坐标恰为 $(0,1)$。同时依据第132章采用 $T(r,0)=0$、$\log^+0=0$，所以包括零函数在内的常值情形在 $Q(f)\not\equiv0$ 的前提下也满足上述公式。

## 144.4 小系数与有理系数

若全部 $T(r,c_\ell)=o(T(r,f))$ 且 $T(r,f)\to\infty$，则上式给 $T(r,h)/T(r,f)\to d$；若系数为常数则恢复第138章的 $O(1)$ 余项。如果系数全为基点有理函数 $c_\ell\in\mathbb C(z)$，第132章给 $H_c(r)=O(\log r)$，故
$$
T(r,P(f)/Q(f))=dT(r,f)+O(\log r).
$$
特别地，若超越亚纯函数 $f$ 满足某个非零的 $\mathbb C(z)[w]$ 中的多项式方程 $P(f)=0$，则 $P$ 不能为非零常数。令 $Q=1$、$d=\deg P\ge1$，由上式得 $0=dT(r,f)+O(\log r)$，即 $T(r,f)=O(\log r)$。第133章的有理性判据推出 $f$ 为有理函数，矛盾。因此全平面超越亚纯函数在基域有理函数域上必为超越元。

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
