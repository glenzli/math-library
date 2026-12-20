# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 半径为 $R/2$ 的球内体积是整个带电球体积的 $1/8$，所以只包住电荷 $Q/8$。$S_R$ 与 $S_{2R}$ 都包住总电荷 $Q$。由高斯律 1.4，
$$
\Phi(R/2)=\frac{Q}{8\varepsilon_0},\qquad
\Phi(R)=\Phi(2R)=\frac{Q}{\varepsilon_0}.
$$
三个通量都为负。由命题 1.5，$e(R/2)=e(R)/2$，$e(2R)=e(R)/4$，且 $e(R)=\rho R/(3\varepsilon_0)<0$，所以三个球面上的场都指向球心。按大小从大到小排列为 $S_R$、$S_{R/2}$、$S_{2R}$。

相同通量不等于相同的法向分量。按命题 1.3，径向分量等于通量除以面积；$S_{2R}$ 的面积是 $S_R$ 的四倍，故场的大小只有后者的四分之一。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 取常数 $k>0$，对 $r>0$ 令 $e(r)=k/r$。则 $\Phi(r)=4\pi kr\to0$，而 $e(r)\to+\infty$。分子趋零不足以判断商，因为分母 $4\pi r^2$ 也在趋零。这个例子只检验该推理，并不满足均匀带电球模型的高斯律。

在本章模型中，$0<r<R$ 时，球内电荷为 $4\pi\rho r^3/3$。故由高斯律 1.4 和命题 1.3，
$$
\Phi(r)=\frac{4\pi\rho}{3\varepsilon_0}r^3,
\qquad
e(r)=\frac{\Phi(r)}{4\pi r^2}=\frac{\rho}{3\varepsilon_0}r.
$$
起作用的是通量按 $r^3$ 缩小，除以面积后还剩一个因子 $r$。于是 $\|\mathbf E(x)\|=|e(|x|)|\to0$，从而 $\mathbf E(x)\to\mathbf 0$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 两段内的 $e$ 都连续。按微积分基本定理，对积分下限求导得到 $-e(r)$；球外的反常积分也可先截成一段有限积分与一个不随 $r$ 变化的尾积分。因此，两段各自在自己的开区间上都满足 $-W'(r)=e(r)$。

左边的积分区间在 $r\uparrow R$ 时缩成一点，而 $e$ 在边界附近有界，故 $W(R^-)=0$。由命题 1.8 的外势公式，
$$
W(R^+)=\frac{Q}{4\pi\varepsilon_0R}
=\frac{\rho R^2}{3\varepsilon_0}.
$$
若只给球内表达式加一个常数 $C$，它的新左极限就是 $C$，所以唯一能接上右侧的选择是 $C=\rho R^2/(3\varepsilon_0)$。再把边界值取成这个共同极限，便得到连续且以无穷远为零点的势。若 $\rho\ne0$，仅重定义 $W(R)$ 改不了原先不等的两个极限。若 $\rho=0$，两段本来就恒为零，只须令 $W(R)=0$，无需修正任何一段。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 先用命题 1.5 排除同侧情形。若 $R\ge2a$，两点都可用内场公式，包括 $R=2a$ 的情形，此时 $e(2a)/e(a)=2$。若 $R\le a$，两点都可用外场公式，包括 $R=a$ 时在界面取匹配值，此时比值为 $1/4$。测得的比值是 $1/2$，所以 $a<R<2a$。

在这个范围内，一个读数用内场，另一个用外场：
$$
b=\frac{\rho a}{3\varepsilon_0},\qquad
\frac b2=\frac{\rho R^3}{3\varepsilon_0(2a)^2}.
$$
第二式除以第一式给出 $1/2=R^3/(4a^3)$。因此
$$
R=2^{1/3}a,\qquad
\rho=\frac{3\varepsilon_0 b}{a},\qquad
Q=\frac{4\pi}{3}\rho R^3=8\pi\varepsilon_0 b a^2.
$$
求出的 $R$ 确实介于 $a$ 与 $2a$ 之间。若两个读数都为零，由于任一正半径处的径向分量都是 $\rho$ 乘以一个严格正的系数，哪怕只有一个读数为零也足以推出 $\rho=0$，进而 $Q=0$。此时任意 $R>0$ 都给出零场，不能由这些读数确定 $R$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 若 $\rho=0$，命题 1.8 给出 $V(r)=0$ 对每个 $r\ge0$ 都成立。故无论 $\lambda$ 取何值，所有有限半径都是解。

若 $\rho\ne0$，则 $V(0)=\rho R^2/(2\varepsilon_0)\ne0$。用命题 1.8 的式 $(1.3)$ 除以 $V(0)$，得
$$
\frac{V(r)}{V(0)}=
\begin{cases}
1-\dfrac{r^2}{3R^2}, & 0\le r\le R,\\[5pt]
\dfrac{2R}{3r}, & r>R.
\end{cases}
$$
内段在 $[0,R]$ 上从 $1$ 严格降到 $2/3$；外段在 $(R,\infty)$ 上严格下降，取值范围为 $(0,2/3)$。分别解两段的等式，得到：
- 若 $2/3\le\lambda\le1$，唯一解是 $r=R\sqrt{3(1-\lambda)}$。其中 $\lambda=2/3$ 给出球面，$\lambda=1$ 给出球心，其余解在球内。
- 若 $0<\lambda<2/3$，唯一解是 $r=2R/(3\lambda)>R$，在球外。
- 若 $\lambda\le0$ 或 $\lambda>1$，没有有限半径解。特别地，$\lambda=0$ 对应的是趋向无穷远时的极限，不是某个有限半径处的值。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 由命题 2.2，所求半径必须满足
$$
\frac{1}{b}=\frac{1}{a}-\frac{D}{kQ}.
$$
有限的 $b>a$ 等价于 $0<1/b<1/a$。由于 $kQ>0$，代入后得到充要条件 $0<D<kQ/a$。在此范围内，右端唯一确定一个正的倒数，故
$$
b=\left(\frac{1}{a}-\frac{D}{kQ}\right)^{-1}
$$
是唯一解，且确实大于 $a$。下端点 $D=0$ 对应 $b\downarrow a$，上端点 $D=kQ/a$ 对应 $b\to\infty$。前者没有正宽度的间隙，后者没有有限的外壳内半径，因此两端点都不能在题设装置中取到。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 用下标 $1,2$ 区分两套装置。由命题 2.4，在各自以外导体为零势的条件下，
$$
V_2(sr)=\frac{\lambda}{2\pi\epsilon_0}\ln\frac{sb}{sr}=V_1(r),
\qquad
E_{2,r}(sr)=\frac{\lambda}{2\pi\epsilon_0 sr}
=\frac{1}{s}E_{1,r}(r).
$$
由命题 2.6，第二套装置每单位长度的能量为
$$
\begin{aligned}
u_{\ell,2}
&=\int_{sa}^{sb}\frac{\epsilon_0}{2}E_{2,r}(\rho)^2\,2\pi\rho\,d\rho\\
&=\int_a^b\frac{\epsilon_0}{2}\frac{E_{1,r}(r)^2}{s^2}\,2\pi s^2 r\,dr
=u_{\ell,1},
\end{aligned}
$$
其中第二步令 $\rho=sr$。当 $s>1$ 时，对应处的场能密度降为原来的 $1/s^2$，但对应薄层每单位长度的体积增为原来的 $s^2$ 倍，二者恰好抵消。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 代入 $b=a+h$，命题 2.2 直接给出
$$
\frac{Ch}{4\pi\epsilon_0 a^2}=\frac{a+h}{a}=1+\frac{h}{a}.
$$
由命题 2.4，同轴的比值为 $h/(a\ln(1+h/a))$。在 $a<r<a+h$ 上有 $1/(a+h)<1/r<1/a$，所以
$$
\frac{h}{a+h}<\int_a^{a+h}\frac{dr}{r}
=\ln(1+h/a)<\frac{h}{a}.
$$
这些量都为正，取倒数并乘 $h/a$ 得
$$
1<\frac{c_\ell h}{2\pi\epsilon_0 a}<1+\frac{h}{a}.
$$
因此两种比值都趋于 $1$；对任意 $h>0$，同轴的比值严格介于 $1$ 与球形比值之间，所以更接近 $1$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 电荷不变且 $\lambda_0>0$，由命题 2.4，势差减半等价于
$$
\ln(b'/a)=\frac12\ln(b/a).
$$
对数严格递增，故唯一解为 $b'=\sqrt{ab}$，它确在 $a$ 与 $b$ 之间。新装置的单位长度电容 $c'_\ell$ 是旧值 $c_\ell$ 的两倍。

保持 $\lambda_0$ 时，由命题 2.6 的 $u_\ell=\lambda_0^2/(2c_\ell)$，新、旧能量之比为 $1/2$。若保持初始势差 $\Delta V_0$，则 $\lambda'=c'_\ell\Delta V_0=2\lambda_0$，而 $u'_\ell=\tfrac12 c'_\ell(\Delta V_0)^2=2u_\ell$。在第二种约束下，单位长度电荷和储能都加倍。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 取半径 $b<r<d$ 的同心高斯球面。它在金属内部，场为零，所以包围总电荷为零。若壳内表面带电 $q_b$，则 $Q+q_b=0$，即 $q_b=-Q$。壳的总电荷为 $P$，故其外表面带电 $P+Q$。

在 $r>d$，沿用命题 2.2 证明中的球对称通量计算，只是包围电荷改为 $Q+P$，得到 $E_r(r)=k(Q+P)/r^2$。该场的径向积分在无穷远收敛，故可以取 $V(\infty)=0$。壳上各点与 $r=d$ 处等势，因此
$$
V_b=\int_d^\infty\frac{k(Q+P)}{r^2}\,dr=\frac{k(Q+P)}{d}.
$$
间隙内的高斯面仍只包围 $Q$，所以间隙场不变，$\Delta V=kQ(1/a-1/b)$。改变 $P$ 会给两导体的电势加上同一个偏移量，不改变它们的差。

先将装置从无电荷充到 $(Q,-Q)$。这一步符合命题 2.6，所做的功为 $\tfrac{kQ^2}{2}(1/a-1/b)$。随后固定 $Q$，从无穷远给壳补充有符号电荷。当已补充 $x$ 时，壳的电势为 $kx/d$，再搬入 $dx$ 所需的功为 $(kx/d)\,dx$。积分从 $0$ 到 $P+Q$，得总储能
$$
U=\frac{kQ^2}{2}\left(\frac{1}{a}-\frac{1}{b}\right)+\frac{k(P+Q)^2}{2d}.
$$
因此保持 $Q$ 时，间隙储能不变，但壳外场的储能随 $(P+Q)^2$ 改变。总储能在 $P=-Q$ 时最小；势差不变并不保证总储能不变。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 的解。** 层内无自由体电荷，故由命题 3.3 和本构关系，场在每一层内恒定。由物理输入 3.2，两段的势降除以各自的厚度，得到
$$
E_1=\frac{4V_\ast}{d},\qquad E_2=\frac{5V_\ast}{2d}.
$$
所以 $D_1=8\varepsilon_\ast V_\ast/d$，$D_2=10\varepsilon_\ast V_\ast/d$。由命题 3.3，界面自由面电荷密度为 $D_2-D_1=2\varepsilon_\ast V_\ast/d$。由命题 3.4，左、右板内侧的密度依次为 $8\varepsilon_\ast V_\ast/d$ 与 $-10\varepsilon_\ast V_\ast/d$。

要保留三个势读数，两层的场值就不能变。去掉界面自由面电荷后，命题 3.3 要求 $\widetilde\varepsilon_2 E_2=D_1$，故
$$
\widetilde\varepsilon_2=\frac{D_1}{E_2}=\frac{16}{5}\varepsilon_\ast.
$$
取此值，给两板内侧配上 $D_1$ 与 $-D_1$ 的自由面电荷密度，即满足命题 3.4 的条件。用原来的场值从右板零势积分，界面势和左板势确实分别为 $5V_\ast$ 和 $9V_\ast$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 的解。** 由命题 3.4，层厚不变时，
$$
V=a\widetilde E_1+b\widetilde E_2=k(aE_1+bE_2)=kV.
$$
因 $V\ne0$，必有 $k=1$。无自由界面电荷，两层有共同的 $D=\sigma=V/S\ne0$，所以两层的场都非零，并且 $E_1/E_2=\varepsilon_2/\varepsilon_1$。保持两层的场值就必须保持这个比值。因此必要条件是存在 $\lambda>0$，使
$$
\widetilde\varepsilon_1=\lambda\varepsilon_1,\qquad
\widetilde\varepsilon_2=\lambda\varepsilon_2.
$$
这个条件也充分：此时 $\widetilde S=S/\lambda$，恒压下 $\widetilde\sigma=\lambda\sigma$，所以 $\widetilde E_i=\widetilde\sigma/\widetilde\varepsilon_i=E_i$。两板内侧的自由电荷密度都变为原来的 $\lambda$ 倍。由命题 3.8，$\widetilde u=\lambda u$，即使两层的场值一个也没变。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 的解。** 由命题 3.4 先解出 $\sigma$，再计算 $D_2=\sigma+\eta$，得到
$$
D_1=\frac{V-\eta b/\varepsilon_2}{S},\qquad
D_2=\frac{V+\eta a/\varepsilon_1}{S}.
$$
因 $S$ 与各 $\varepsilon_i$ 都为正，场的符号就是对应分子的符号。记
$$
V_-=-\frac{\eta a}{\varepsilon_1},\qquad
V_+=\frac{\eta b}{\varepsilon_2}.
$$
在 $V=V_+$ 时第一层的场为零；在 $V=V_-$ 时第二层的场为零。因为 $V_-<V_+$，当且仅当 $V_-<V<V_+$ 时，两层的场方向相反，此时 $E_1<0<E_2$。低于 $V_-$ 时两场都为负，高于 $V_+$ 时两场都为正。

势图在各层的斜率是 $-E_i$，且在界面连续（命题 3.3）。它要在界面取得严格最大值，就必须在左层严格上升、在右层严格下降。这恰好也是 $V_-<V<V_+$。在两个端点之一，总有一整层与界面等势，因而不是严格最大值。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 的解。** 对第一层厚度 $a$，命题 3.4 中的系数为
$$
S(a)=\frac{a}{\varepsilon_1}+\frac{L-a}{\varepsilon_2}.
$$
因为 $1/\varepsilon_1-1/\varepsilon_2<0$，所以 $S_1=S(a_1)<S(a_0)=S_0$。初态左板的自由电荷密度为 $\sigma_0=V_0/S_0$。

固定电荷时，每一层的场值仍为 $\sigma_0/\varepsilon_i$，倍率为 $1$。但占据这两个场值的区域厚度变了。由命题 3.8，场能倍率为 $S_1/S_0<1$。

固定电压时，末态左板电荷密度为 $V_0/S_1$，所以每一层的场值都变为原来的 $S_0/S_1$ 倍。由命题 3.8，场能也变为原来的 $S_0/S_1>1$ 倍。电源给出的单位面积净电功为
$$
w_{\text{源}}=V_0^2\left(\frac1{S_1}-\frac1{S_0}\right)>0,
$$
这是单位面积场能增量的两倍。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 的解。** 记 $\kappa=b/\varepsilon_2>0$。由命题 3.4，第一层的场是 $E_1=V/(a+\kappa t)$。代入命题 3.8 中第一层的场能项，
$$
u_1(t)=\frac{aV^2}{2}\frac{t}{(a+\kappa t)^2},
\qquad
u_1'(t)=\frac{aV^2}{2}\frac{a-\kappa t}{(a+\kappa t)^3}.
$$
导数在 $0<t<a/\kappa$ 时为正，在 $t>a/\kappa$ 时为负，所以唯一的最大点是 $t=a/\kappa=a\varepsilon_2/b$，最大值为 $V^2/(8\kappa)$。

此时 $a/t=b/\varepsilon_2$。两段势降分别是共同的 $D$ 乘上这两个系数，因而相等，均为 $V/2$。总场能则是 $V^2/[2(a/t+\kappa)]$。随着 $t$ 增大，分母严格减小，所以总场能严格增大。第一层场能项过了最大点以后虽会减少，第二层场能项却在增加，且增加得更多；第一层的变化不能代表总和的变化。

</div>
