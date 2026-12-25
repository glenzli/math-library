# 第一百一十八章 对数凹概率的风险率、Cheeger 常数与典型尾部的谱隙

上一章给出一维 Poincaré 谱隙的必要充分条件。实际应用中，密度常有明确的对数凹性，此时尾积分与点密度之比具有单调性，使中位点处一个简单常数即可控制整个分布的谱隙。本章证明这条风险率路径，连接 Cheeger 型一级不等式，并利用上一章的精确判据比较不同尾部及端点退化的分布。

## 118.1 对数凹性导致左右风险率单调

设 $\mu(dx)=\rho(x)dx$ 是开区间 $(a,b)$ 上严格正连续概率密度，允许无限端点，并假定 $\log\rho$ 为凹函数（区间外取密度零）。记
$$
F(x)=\int_a^x \rho(u)du,\qquad T(x)=\int_x^b \rho(u)du=1-F(x).
$$
右风险率 $h_+(x)=\rho(x)/T(x)$ 与左反向风险率 $h_-(x)=\rho(x)/F(x)$ 均处处为有限正数。

若固定 $t\ge0$，只要 $x,x+t$ 在区间内，$\log\rho(x+t)-\log\rho(x)$ 关于 $x$ 非增。这是凹函数的等长增量单调性：凹函数在紧子区间局部绝对连续，其几乎处处导数非增，故等长积分随区间右移不增。如果 $x+t\ge b$，将该比值 $\rho(x+t)/\rho(x)$ 规定为零，也保持这一单调性。由
$$
\frac{T(x)}{\rho(x)}=\int_0^\infty\frac{\rho(x+t)}{\rho(x)}dt
$$
可知左边非增，故 $h_+$ 非减。反射坐标证明 $h_-$ 非增。这个论证不需要势函数二阶可微，Laplace 密度尖点及区间上的均匀密度都可覆盖。

若 $m$ 为中位点，令 $h_*=2\rho(m)$，则 $T(m)=F(m)=1/2$，故
$$
\rho(x)\ge h_* T(x)\quad(x\ge m),\qquad
\rho(x)\ge h_* F(x)\quad(x\le m).
$$
中位点左右的风险率均由一个正数控制。于是对 $r\ge0$，只要 $m+r$ 位于区间内，
$$
\frac d{dr}\log T(m+r)=-h_+(m+r)\le-h_*,
$$
积分给 $T(m+r)\le\tfrac12e^{-h_*r}$，超出支撑时尾为零仍成立。反向同理，得到 $\mu(|X-m|\ge r)\le e^{-h_*r}$。这是一维坐标关于中位点的尾界，不是所有维度 Lipschitz 函数的高斯集中结论。

## 118.2 Cheeger 一级不等式及 Poincaré 界

对固定 $g$ 局部绝对连续且 $g(m)=0$，在右侧 $|g(x)|\le\int_m^x |g'(t)|dt$。乘 $\rho$ 积分并交换非负项，
$$
\int_m^b |g(x)|\rho(x)dx
\le \int_m^b |g'(t)|T(t)dt
\le h_*^{-1}\int_m^b |g'(t)|\rho(t)dt.
$$
左侧用 $F(t)$ 得相同结论，合并得到
$$
\boxed{\int|f-f(m)|d\mu\le h_*^{-1}\int|f'|d\mu}
$$
对局部绝对连续函数成立，只要右端有限；右端无穷时不等式自动成立。现在设 $f\in L^2(\mu)$ 及其一阶能量有限，令 $g=f-f(m)$，对 $g^2$ 使用一级不等式（它在中位点为零，其局部绝对连续，且导数为 $2gg'$）。Cauchy–Schwarz 给
$$
\int g^2d\mu\le\frac2{h_*}\int |g||g'|d\mu
\le\frac2{h_*}\left(\int g^2d\mu\right)^{1/2}
\left(\int |g'|^2d\mu\right)^{1/2}.
$$
非零时除以平方根并平方，零时平凡，得到
$$
\operatorname{Var}_\mu f\le\int g^2d\mu\le \frac4{h_*^2}\int|f'|^2d\mu
=\frac1{\rho(m)^2}\int|f'|^2d\mu .
$$
所以 $C_P\le4/h_*^2$，一维对数凹分布必具有谱隙。该结论不用 Hessian 正下界；特别双边指数密度并非处处正曲率，却仍满足此界。

这里的 $h_*$ 也确实是由区间边界定义的 Cheeger 常数。对有限个不交开区间之并 $E\subset(a,b)$，忽略零长度空隙（以概率零测集为等价），定义加权边界量为内部边界端点的 $\rho$ 值之和（支撑的两个端点不计）。$E$ 或其相对补集的代表之一不含中位点于内部，选之为 $A$。其位于中位点右侧的每个分量 $(u,v)$ 的体积至多 $T(u)$，而左端 $u\ge m$ 为内部边界且 $\rho(u)\ge h_*T(u)$；左侧分量用右端 $v\le m$ 与 $F(v)$。这些端点可各不重复地计入边界，故边界量至少 $h_*\mu(A)\ge h_*\min\{\mu(E),1-\mu(E)\}$。半区间 $E=(a,m)$ 的边界量为 $\rho(m)$、质量 $1/2$，使商恰等于 $h_*$。因此在这类集合上的最优 Cheeger 常数为 $h_*$；本文一级不等式是通过风险率和 Fubini 直接证明的，不依赖先把有限区间的集合不等式扩展到任意周长集合。

## 118.3 与 Muckenhoupt 判据的定量核对

对 $x>m$，由 $\rho(t)\ge h_* T(t)$ 得
$$
\int_m^x\frac{dt}{\rho(t)}\le\frac1{h_*}\int_m^x\frac{dt}{T(t)} .
$$
同时 $(1/T)'=\rho/T^2\ge h_*/T$，所以
$$
T(x)\int_m^x\frac{dt}{\rho(t)}
\le\frac{T(x)}{h_*^2}\left(\frac1{T(x)}-\frac1{T(m)}\right)
=\frac{1-2T(x)}{h_*^2}\le h_*^{-2}.
$$
左侧反射同样给 $B_-\le h_*^{-2}$，故上一章的 $C_P\le4B_*$ 也导出 $4/h_*^2$。这是两种证明的同一常数一致性核对，但一般不能从 $B_*\le h_*^{-2}$ 就宣称两者相等。对双边指数概率 $\rho(m)=1/2$，$h_*=1,B_*=1,C_P=4$，这些上界在该例均达到；风险率法的一般因子四因此不能去掉。

## 118.4 拉伸指数尾与幂尾的精确判别

对任意 $q>0$，设 $\rho_q(x)=Z_q^{-1}e^{-|x|^q}$，其中归一化常数有限。当 $q\ge1$ 时，$-|x|^q$ 凹，上一节已保证谱隙；当 $0<q<1$ 时，应由尾判据决定，而不是仅由“不对数凹”下结论。

中位为零，右侧
$$
V(x)W(x)=
\left(\int_x^\infty e^{-t^q}dt\right)
\left(\int_0^x e^{t^q}dt\right).
$$
归一化因子抵消。通过 L'Hôpital 法则分别求两积分渐近（前者趋零，后者趋无穷）：
$$
\int_x^\infty e^{-t^q}dt\sim \frac{x^{1-q}}{q}e^{-x^q},\qquad
\int_0^x e^{t^q}dt\sim \frac{x^{1-q}}{q}e^{x^q}.
$$
例如对第一个候选渐近式求导，结果为 $e^{-x^q}[-1+(1-q)x^{-q}/q]$，原积分导数为 $-e^{-x^q}$，比值趋一；对第二个候选求导，类似为 $e^{x^q}[1+(1-q)x^{-q}/q]$。于是
$$
V(x)W(x)\sim q^{-2}x^{2(1-q)}.
$$
表达式在有限 $x$ 上连续、且 $x\downarrow0$ 时趋零，所以其上确界有限当且仅当 $q\ge1$。上一章判据给
$$
\boxed{\rho_q\text{ 具有有限 Poincaré 常数}\ \Longleftrightarrow\ q\ge1.}
$$
这里 $q=1$ 是真正的尾部临界点。

再看幂尾 $\rho(x)=C(1+|x|)^{-\alpha}$，$\alpha>1$ 确保归一化有限、中位零。对 $x>0$，直接积分
$$
V(x)W(x)=
\frac{(1+x)^{1-\alpha}}{\alpha-1}\,
\frac{(1+x)^{\alpha+1}-1}{\alpha+1}
\sim \frac{x^2}{(\alpha-1)(\alpha+1)}.
$$
所以无论有限的 $\alpha$ 多大，仍没有有限 Poincaré 常数。即使该分布的方差有限，甚至有很多有限高阶矩，也不够推出谱隙。与第116章的谱隙指数集中相对照，这说明控制所有函数的方差不是只控制坐标函数有限方差。

## 118.5 有限支撑与端点退化

尾部障碍并非指密度必须全局有正下界。例如在 $(0,1)$ 上的 Beta 密度
$$
\rho(x)=C x^{\alpha-1}(1-x)^{\gamma-1},\quad \alpha,\gamma>0
$$
具有连续正内部密度，但端点可趋零或发散，且有时不对数凹。设中位点 $m\in(0,1)$。靠近零端，$\int_0^x\rho(t)dt\asymp x^\alpha$，而倒密度 $\rho(t)^{-1}\asymp t^{1-\alpha}$。因此
$$
\int_x^m\frac{dt}{\rho(t)}=
\begin{cases}
O(1),&0<\alpha<2,\\
O(1+|\log x|),&\alpha=2,\\
O(x^{2-\alpha}),&\alpha>2 .
\end{cases}
$$
两者的乘积在每种情形都趋零（分别为 $O(x^\alpha)$、$O(x^2(1+|\log x|))$、$O(x^2)$）。故在零端 $B_-$ 无发散；中位点附近倒密度局部有界，亦无障碍。对右端用 $u=1-x$ 并将 $\alpha$ 换为 $\gamma$，同样得到 $B_+<\infty$。因此对所有 $\alpha,\gamma>0$，Beta 概率均具有有限环境梯度 Poincaré 常数。它的精确常数未由此确定，但必要充分判据足以在没有统一正曲率乃至密度在端点趋零的情况下证明谱隙。

## 习题

<div data-mb-exercise="ch118-ex01">

从对数凹函数的等长增量单调性证明左右风险率单调，并导出中位点的指数尾界。

</div>
<div data-mb-exercise="ch118-ex02">

证明中位点一级积分不等式及 $C_P\le4/h_*^2$，在有限区间并的加权边界意义下核对 Cheeger 常数。

</div>
<div data-mb-exercise="ch118-ex03">

利用风险率控制 $B_\pm$，并核对双边指数概率的等号情形。

</div>
<div data-mb-exercise="ch118-ex04">

求拉伸指数尾的 Muckenhoupt 乘积渐近，判别何时存在谱隙；再计算幂尾并得其无谱隙结论。

</div>
<div data-mb-exercise="ch118-ex05">

对任意参数的 Beta 密度使用端点渐近证明 $B_\pm$ 均有限，解释该例为何不必具有统一正密度下界。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十八章)
