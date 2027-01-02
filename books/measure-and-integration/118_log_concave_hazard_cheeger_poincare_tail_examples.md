# 第一百一十八章　一维对数凹测度的风险率、Cheeger 不等式与谱隙

上一章给出一维 Poincaré 不等式的充要条件。本章利用对数凹密度的风险率单调性，由中位点处的密度得到 Cheeger 不等式和 Poincaré 常数上界，再应用 Muckenhoupt 判据，分析拉伸指数尾、幂尾和端点退化分布。

## 118.1 对数凹密度的风险率单调性

设 $\mu(dx)=\rho(x)dx$ 为开区间 $(a,b)$ 上具有严格正连续密度的概率测度，允许无限端点，并假定 $\log\rho$ 为凹函数（区间外取密度零）。记
$$
F(x)=\int_a^x \rho(u)du,\qquad T(x)=\int_x^b \rho(u)du=1-F(x).
$$
右风险率 $h_+(x)=\rho(x)/T(x)$ 与左反向风险率 $h_-(x)=\rho(x)/F(x)$ 均处处为有限正数。

固定 $t\ge0$，只要 $x,x+t$ 在区间内，$\log\rho(x+t)-\log\rho(x)$ 关于 $x$ 非增。这是凹函数的等长增量单调性：凹函数在紧子区间局部绝对连续，其几乎处处导数非增，故等长区间上的导数积分随区间右移而不增。若 $x+t\ge b$，将该比值 $\rho(x+t)/\rho(x)$ 定义为零，也保持这一单调性。由
$$
\frac{T(x)}{\rho(x)}=\int_0^\infty\frac{\rho(x+t)}{\rho(x)}dt
$$
可知等式左侧单调非增，故 $h_+$ 非减。对坐标作反射可得 $h_-$ 非增。证明不要求势函数二阶可微，因而适用于双边指数密度及有限区间上的均匀密度。

若 $m$ 为中位点，令 $h_*=2\rho(m)$，则 $T(m)=F(m)=1/2$，故
$$
\rho(x)\ge h_* T(x)\quad(x\ge m),\qquad
\rho(x)\ge h_* F(x)\quad(x\le m).
$$
具体地，右半区的右风险率及左半区的左反向风险率均以 $h_*$ 为下界。于是对 $r\ge0$，只要 $m+r$ 位于区间内，
$$
\frac d{dr}\log T(m+r)=-h_+(m+r)\le-h_*,
$$
积分得到 $T(m+r)\le\tfrac12e^{-h_*r}$，超过支撑端点时，尾概率为零，不等式仍成立。左尾同理，得到 $\mu(|X-m|\ge r)\le e^{-h_*r}$。这是关于中位点的一维坐标尾概率估计，不等同于一般积空间的高斯集中不等式。

## 118.2 Cheeger 不等式与 Poincaré 常数上界

设 $g$ 为局部绝对连续函数，且 $g(m)=0$，在右侧 $|g(x)|\le\int_m^x |g'(t)|dt$。乘以 $\rho$ 积分并由 Tonelli 定理交换积分次序，
$$
\int_m^b |g(x)|\rho(x)dx
\le \int_m^b |g'(t)|T(t)dt
\le h_*^{-1}\int_m^b |g'(t)|\rho(t)dt.
$$
左侧用 $F(t)$ 得相同结论，合并得到
$$
\boxed{\int|f-f(m)|d\mu\le h_*^{-1}\int|f'|d\mu}
$$
对局部绝对连续函数成立，只要右端有限；右端无穷时不等式自动成立。进一步设 $f\in L^2(\mu)$ 及其导数的平方积分有限，令 $g=f-f(m)$，对 $g^2$ 应用上述不等式（它在中位点为零，其局部绝对连续，且导数为 $2gg'$）。由 Cauchy–Schwarz 不等式得
$$
\int g^2d\mu\le\frac2{h_*}\int |g||g'|d\mu
\le\frac2{h_*}\left(\int g^2d\mu\right)^{1/2}
\left(\int |g'|^2d\mu\right)^{1/2}.
$$
若该平方积分严格为正，则同除以其平方根并平方；为零时不等式直接成立，得到
$$
\operatorname{Var}_\mu f\le\int g^2d\mu\le \frac4{h_*^2}\int|f'|^2d\mu
=\frac1{\rho(m)^2}\int|f'|^2d\mu .
$$
所以 $C_P\le4/h_*^2$，一维对数凹分布具有正谱隙。该结论无须 Hessian 正下界；特别地，双边指数密度不具有统一严格正的曲率下界，却仍满足此界。

上述 $h_*$ 也是以加权区间边界定义的 Cheeger 常数。对有限个两两不交开区间的并 $E\subset(a,b)$，忽略零长度空隙（以概率零测集为等价），定义加权边界量为内部边界端点的 $\rho$ 值之和（支撑的两个端点不计）。若中位点属于某个原集合分量的内部，则取相对补集的有限开区间并代表；否则取原集合。由此选择一个代表，使中位点不位于其任何分量的内部，记该代表为 $A$。其位于中位点右侧的每个分量 $(u,v)$ 的概率质量至多 $T(u)$，而左端 $u\ge m$ 为内部边界且 $\rho(u)\ge h_*T(u)$；左侧分量采用右端 $v\le m$ 与 $F(v)$。这些端点两两不同，均可计入加权边界，故边界量至少 $h_*\mu(A)\ge h_*\min\{\mu(E),1-\mu(E)\}$。半区间 $E=(a,m)$ 的边界量为 $\rho(m)$、质量 $1/2$，相应边界量与较小一侧概率质量之比等于 $h_*$。因此在这类集合中，对 $0<\mu(E)<1$ 定义边界量除以 $\min\{\mu(E),1-\mu(E)\}$ 的下确界，所得最优 Cheeger 常数为 $h_*$；前述函数形式的不等式由风险率和 Tonelli 定理直接得到，无须将有限区间并上的集合不等式推广至一般有限周长集合。

## 118.3 风险率估计与 Muckenhoupt 判据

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
左侧反射同样给 $B_-\le h_*^{-2}$，故上一章的 $C_P\le4B_*$ 同样给出上界 $4/h_*^2$。然而，一般不能从 $B_*\le h_*^{-2}$ 推出等号成立。对双边指数概率测度 $\rho(m)=1/2$，$h_*=1,B_*=1,C_P=4$，此例表明常数上界达到（$B_*$ 是尾乘积的上确界，未断言有限点取到），因而其中的系数四不能普遍减小。

## 118.4 拉伸指数分布及幂尾分布的谱隙

对任意 $q>0$，设 $\rho_q(x)=Z_q^{-1}e^{-|x|^q}$，其中归一化常数有限。当 $q\ge1$ 时，$-|x|^q$ 凹，由第118.2节可知具有正谱隙；当 $0<q<1$ 时，须应用 Muckenhoupt 判据。

中位为零，右侧
$$
V(x)W(x)=
\left(\int_x^\infty e^{-t^q}dt\right)
\left(\int_0^x e^{t^q}dt\right).
$$
归一化因子抵消。通过 L'Hôpital 法则分别求两个积分的渐近等价式（前者趋零，后者趋无穷）：
$$
\int_x^\infty e^{-t^q}dt\sim \frac{x^{1-q}}{q}e^{-x^q},\qquad
\int_0^x e^{t^q}dt\sim \frac{x^{1-q}}{q}e^{x^q}.
$$
第一个候选渐近式的导数为 $e^{-x^q}[-1+(1-q)x^{-q}/q]$，原积分导数为 $-e^{-x^q}$，导数比趋于一；对第二个候选求导，其导数为 $e^{x^q}[1+(1-q)x^{-q}/q]$。于是
$$
V(x)W(x)\sim q^{-2}x^{2(1-q)}.
$$
表达式在有限的 $x$ 上连续，且 $x\downarrow0$ 时趋零，所以其上确界有限当且仅当 $q\ge1$。由上一章判据得
$$
\boxed{\rho_q\text{ 具有有限 Poincaré 常数}\ \Longleftrightarrow\ q\ge1.}
$$
这里 $q=1$ 是Poincaré 不等式成立的临界指数。

再考虑幂尾密度 $\rho(x)=C(1+|x|)^{-\alpha}$，$\alpha>1$ 保证可归一化，且中位点为零。对 $x>0$，直接积分
$$
V(x)W(x)=
\frac{(1+x)^{1-\alpha}}{\alpha-1}\,
\frac{(1+x)^{\alpha+1}-1}{\alpha+1}
\sim \frac{x^2}{(\alpha-1)(\alpha+1)}.
$$
所以无论 $\alpha$ 如何取值，均不存在有限 Poincaré 常数。即使该分布的方差有限，乃至具有若干阶有限矩，也不足以推出谱隙。因此仅由坐标函数具有有限方差，不能推出适用于整个测试函数类的 Poincaré 不等式。

## 118.5 Beta 分布的端点退化与谱隙

概率密度无须在整个支撑区间上具有严格正的统一下界。例如在 $(0,1)$ 上的 Beta 密度
$$
\rho(x)=C x^{\alpha-1}(1-x)^{\gamma-1},\quad \alpha,\gamma>0
$$
具有内部严格正且连续的密度，但端点可趋零或发散，且未必对数凹。设中位点 $m\in(0,1)$。靠近零端，$\int_0^x\rho(t)dt\asymp x^\alpha$，而倒密度 $\rho(t)^{-1}\asymp t^{1-\alpha}$。因此
$$
\int_x^m\frac{dt}{\rho(t)}=
\begin{cases}
O(1),&0<\alpha<2,\\
O(1+|\log x|),&\alpha=2,\\
O(x^{2-\alpha}),&\alpha>2 .
\end{cases}
$$
两者的乘积在每种情形都趋零（分别为 $O(x^\alpha)$、$O(x^2(1+|\log x|))$、$O(x^2)$）。故在零端 $B_-$ 相应尾部乘积有界；中位点附近倒密度局部有界，相应乘积趋零；其余紧区间连续有界，故 $B_-<\infty$。对右端用 $u=1-x$ 并将 $\alpha$ 换为 $\gamma$，同样得到 $B_+<\infty$。因此对所有 $\alpha,\gamma>0$，Beta 概率均具有有限环境梯度 Poincaré 常数。此判据证明谱隙为正，但未确定最优常数，也不要求统一严格正的曲率下界或密度的正下界。

## 118.6 习题

<div data-mb-exercise="ch118-ex01">

从对数凹函数的等长增量单调性证明左右风险率单调，并导出中位点的指数尾界。

</div>
<div data-mb-exercise="ch118-ex02">

对局部绝对连续函数证明以中位点为基准的 Cheeger 积分不等式及 $C_P\le4/h_*^2$，在有限区间并的加权边界意义下求最优 Cheeger 常数。

</div>
<div data-mb-exercise="ch118-ex03">

利用风险率控制 $B_\pm$，并验证双边指数概率测度取得等号。

</div>
<div data-mb-exercise="ch118-ex04">

求拉伸指数尾的 Muckenhoupt 乘积的渐近等价式，判别何时存在谱隙；再计算幂尾证明其不具有正谱隙。

</div>
<div data-mb-exercise="ch118-ex05">

对任意参数的 Beta 密度使用端点渐近证明 $B_\pm$ 均有限，解释该例为何不必具有统一正密度下界。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十八章)
