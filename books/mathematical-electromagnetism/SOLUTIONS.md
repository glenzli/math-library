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

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 取 $\phi(x)=\rho_0 x(L-x)/(2\varepsilon)$。它的两个端点都为零，且 $-\varepsilon\phi''=\rho_0$，因此经分部积分满足弱方程，是定理 4.2 的唯一解。场能按单位面积为
$$
\tfrac12\int_0^L\varepsilon|\phi'|^2\,dx
=\frac{\rho_0^2}{8\varepsilon}\int_0^L(L-2x)^2\,dx
=\frac{\rho_0^2L^3}{24\varepsilon}.
$$
又有 $\int_0^L\rho_0\phi\,dx=\rho_0^2L^3/(12\varepsilon)$，所以 $\mathcal I(\phi)=-\rho_0^2L^3/(24\varepsilon)$。独取场能最小会给出恒零势，因为它以零达到非负下界。若 $\rho_0\ne0$，恒零势不满足弱方程：取一个非负非零的内部光滑测试函数，右端积分不为零，左端却为零。自由电荷的源项不可删。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 式 (4.5) 中
$$
S=\frac{L}{\varepsilon_0}\ln2,\qquad
\phi(x)=V\frac{\ln\bigl(2/(1+x/L)\bigr)}{\ln2},\qquad
\mathcal E=\frac{\varepsilon_0 V^2}{2L\ln2}.
$$
直线试探势 $u(x)=V(1-x/L)$ 的导数为 $-V/L$，所以它的场能为
$$
\frac{\varepsilon_0 V^2}{2L^2}\int_0^L(1+x/L)\,dx
=\frac{3\varepsilon_0 V^2}{4L}.
$$
由于 $V\ne0$，势的斜率 $-V/[L\ln2(1+x/L)]$ 不是常数，故 $u$ 与 $\phi$ 不同。两者同边界，定理 4.2 的平方差项严格正，因此直线势的能量严格较大。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 令 $w=\phi_1-\phi_2$，因边界类相同，$w\in H_0^1(\Omega)$。两条弱方程相减，再用 $w$ 测试：
$$
\varepsilon_{\min}\|\nabla w\|_2^2
\le a_\varepsilon(w,w)
=\int_\Omega(\rho_1-\rho_2)w\,dx
\le L\|\rho_1-\rho_2\|_2\|\nabla w\|_2 .
$$
最后一步用了 Cauchy–Schwarz 和盒上的 Poincaré 估计。若 $\nabla w$ 为零，不等式已成立；否则除以 $\varepsilon_{\min}\|\nabla w\|_2$，得
$$
\|\nabla(\phi_1-\phi_2)\|_2
\le (L/\varepsilon_{\min})\|\rho_1-\rho_2\|_2 .
$$

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 对零端点试探函数，有 $|v(a)|=\bigl|\int_0^a v'(x)\,dx\bigr|\le\sqrt a\,\|v'\|_2$，故右端所给泛函有界。记 $U=\phi(a)$，试取以 $(0,0),(a,U),(a+b,0)$ 为折点的分段直线，斜率分别为 $U/a$、$-U/b$。把它代入弱方程，左边是
$$
\left(\frac{\varepsilon_1}{a}+\frac{\varepsilon_2}{b}\right)U v(a),
$$
所以必须取 $U=\sigma/(\varepsilon_1/a+\varepsilon_2/b)$，此时该势满足所有测试式；唯一性仍由定理 4.2 的能量论证给出，因为它只要求右端泛函有界。两边的电位移沿右方向分别为 $D_1=-\varepsilon_1 U/a$、$D_2=\varepsilon_2 U/b$，因此 $D_2-D_1=\sigma$。场能为 $\tfrac12(\varepsilon_1/a+\varepsilon_2/b)U^2=\sigma U/2$；也可直接以 $\phi$ 作测试得到同一数值。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 固定 $\delta>0$ 时，所给势连续，其分段导数有界，故属于 $H^1$，且确有给定的两个端点值。左段斜率为零，右段斜率为 $-1/[x\ln(1/\delta)]$。于是场能为
$$
\frac12\int_\delta^1 x\,\frac{dx}{x^2\ln(1/\delta)^2}
=\frac1{2\ln(1/\delta)}.
$$
令 $\delta\downarrow0$，能量趋于零；由于场能对所有试探势都非负，下确界是零。若某个 $H^1$ 势达到零能量，因 $x>0$ 几乎处处，其弱导数必须几乎处处为零，故绝对连续代表是常函数。这与两端分别为 $1,0$ 矛盾。因此下确界不可达；逐点正的介电率不能替代定理 4.2 的一致正下界。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 由式 (5.5)，
$$
Q_0=3(2-1)+2(2-0)=7,\quad
Q_1=3(1-2)+(1-0)=-2,\quad
Q_2=2(0-2)+(0-1)=-5.
$$
势差平方的写法给出 $E=\tfrac12(3\cdot1^2+2\cdot2^2+1\cdot1^2)=6$；由式 (5.4)，$E=(2\cdot7+1\cdot(-2)+0\cdot(-5))/2=6$。三电势同时加 $4$，所有差值不变，故电荷不变；能量在矩阵写法中只额外得到 $4(Q_0+Q_1+Q_2)/2=0$。这两条理由分别体现了边势差形式和矩阵的常数零模。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 令径向坐标为 $r$，满足两个端点值的无源径向势是
$$
\phi(r)=V_0+(V_1-V_0)
\frac{r^{-1}-b^{-1}}{a^{-1}-b^{-1}},\qquad a<r<b.
$$
它的径向通量乘球面面积不变，在区域里满足无源方程，且有正确的边界值，故由定理 4.2 唯一。在内球面，介质区域的外法向为 $-\mathbf e_r$，所以
$$
Q_1=-4\pi a^2\varepsilon\,\phi'(a)
   =\frac{4\pi\varepsilon}{a^{-1}-b^{-1}}(V_1-V_0).
$$
外球面的外法向为 $\mathbf e_r$，故 $Q_0=4\pi b^2\varepsilon\,\phi'(b)=-Q_1$。于是按 $0,1$ 排列的电容矩阵为
$$
C=\frac{4\pi\varepsilon ab}{b-a}
\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$
前面的系数为正，这张矩阵的零空间恰为 $V_0=V_1$，即共同平移电势的常向量。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 第一组测量给出第 $1$ 列 $(-3,5,-2)^\top$。第二组给出 $C_{02}=-4$；由对称性 $C_{20}=-4,C_{12}=C_{21}=-2,C_{01}=C_{10}=-3$。行和为零依次补得 $C_{00}=7,C_{22}=6$，因此
$$
C=\begin{pmatrix}7&-3&-4\\-3&5&-2\\-4&-2&6\end{pmatrix}.
$$
非对角项非正，固定第 $0$ 块后留下的子块的首主子式是 $5>0$、行列式是 $5\cdot6-(-2)^2=26>0$，故子块正定。用两列线性组合得 $Q=2(-3,5,-2)^\top-(-4,-2,6)^\top=(-2,12,-10)^\top$，所以 $E=(2\cdot12+(-1)(-10))/2=17$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 记 $w=V_2$。由式 (5.5)，$Q_2=bw+d(w-V)$。令它为零，得 $w=dV/(b+d)$，再代入 $Q_1=aV+d(V-w)$，得到
$$
Q_1=\left(a+\frac{bd}{b+d}\right)V.
$$
另一种解法是写 $E(w)=\tfrac12\bigl[aV^2+bw^2+d(V-w)^2\bigr]$。其导数为 $(b+d)w-dV$，二次项系数严格为正，所以唯一最小点正是上述 $w$。代入得到 $E_{\min}=\tfrac12(a+bd/(b+d))V^2$，与读得的电荷比例相符。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 对任意固定的 $V$，两种介质的边界类相同，均无自由体电荷。将 (4.6) 的单调结论作用于它，得到 $E_2(V)-E_1(V)\ge0$，由 (5.4) 即 $V^\top(C_2-C_1)V\ge0$。

但矩阵的这个二次型顺序不决定单个边权的顺序。令第一张系数表有 $c_{01}=c_{02}=c_{12}=2$，按 (5.5) 构造 $C_1$。设 $z=(1,1,-2)^\top$ 并取 $C_2=C_1+zz^\top$，则 $V^\top(C_2-C_1)V=(z^\top V)^2\ge0$。$z$ 的分量和为零，故两矩阵行和都为零。第二张表的三个边权为 $c_{01}=1,c_{02}=4,c_{12}=4$，仍都为正；按 (5.5)，两矩阵都半正定且仅有常数零模，删去一个参考坐标都正定。然而 $c_{01}$ 从 $2$ 降到 $1$。这个例子只检验二次型结论不能推出逐边比较，不声称某个实际几何一定能把材料变化实现为这两张表。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 因 $\mathbf J$ 无散度且平均为零，可取
$$
\mathbf A=\frac{\mu_0J_*}{k^2}\cos(kx_1)\mathbf e_2,\qquad
\mathbf B_0=-\frac{\mu_0J_*}{k}\sin(kx_1)\mathbf e_3.
$$
$\mathbf A$ 没有沿变化方向的分量，无散度且零均值，其旋度是所写的 $\mathbf B_0$。后者也无散度；其旋度的第二分量为 $-\partial_{x_1}(B_0)_3=\mu_0J_*\cos(kx_1)$，其它分量为零，验证 (6.1)。盒子恰含整数周期，$\sin^2(kx_1)$ 的空间平均为 $1/2$，因此场能是 $\mu_0 L^3J_*^2/(4k^2)$；用 (6.3) 算 $\mathbf A\cdot\mathbf J$ 可得同一数值。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 第一种是常电流，散度确实等于零，但它的平均是 $J_*\mathbf e_1\ne0$。任何周期磁场的旋度各分量均为周期偏导的差，全盒积分为零，故不可能等于 $\mu_0\mathbf J$。第二种的均值为零，但散度是 $(2\pi J_*/L)\cos(2\pi x_1/L)$，不恒为零，而旋度的散度恒为零，仍无解。局部无散度条件与全局平均条件相互独立。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 若 $\mathbf B$ 是周期旋度，平均必为零，因此 $\mathbf b=0$。也可以逐个考虑与 $\mathbf e_j$ 垂直的坐标截面：$(\nabla\times A)_j$ 是两个切向周期偏导的差，在截面的两个周期方向上积分为零。而给定场在这个截面的通量是 $b_jL^2$。当 $j=1,2$，正弦项没有法向分量；当 $j=3$，正弦项沿截面内的 $x_1$ 积分为零。因此三个通量为零等价于 $\mathbf b=0$。此时取 $k=2\pi/L$，矢势 $A=-(\beta/k)\cos(kx_1)\mathbf e_2$ 的旋度正好为 $\beta\sin(kx_1)\mathbf e_3$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 令 $\Delta\chi=-\nabla\cdot A_0$。右端是周期导数之和，平均为零，可以用非零 Fourier 模求解：设 $f=-\nabla\cdot A_0$，取 $\widehat\chi(\mathbf k)=-\widehat f(\mathbf k)/|\mathbf k|^2$、$\widehat\chi(0)=0$。光滑性和实值性与定理 6.1 的构造相同。则
$$
A=A_0+\nabla\chi-\langle A_0\rangle
$$
无散度、零均值，且其旋度不变，因为梯度与常向量的旋度均为零。若从另一矢势出发得到另一规范矢势但旋度相同，两者的差无旋、无散度、平均为零，逐个查 Fourier 系数得差为零。因此没有原始选择的依赖。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 由 $\mu_0\mathbf J_2=\nabla\times\mathbf B_2$ 及周期分部积分，
$$
\int\mathbf A_1\cdot\mathbf J_2\,d^3x
=\frac1{\mu_0}\int(\nabla\times\mathbf A_1)\cdot\mathbf B_2\,d^3x
=\frac1{\mu_0}\int\mathbf B_1\cdot\mathbf B_2\,d^3x.
$$
右边交换 1、2 不变，故互易等式成立。又 $U_j=\|\mathbf B_j\|_{L^2}^2/(2\mu_0)$，Cauchy–Schwarz 给 $|\int\mathbf A_1\cdot\mathbf J_2\,d^3x|\le 2\sqrt{U_1U_2}$。若任一场为零，等号成立；若两者非零，等号当且仅当两场作为 $L^2$ 向量成实常数比例。因为两场光滑，几乎处处的比例也逐点成立。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 对每条旋度演化式取散度，右端为零，所以相应散度不变。对每条在盒上取平均，右端是旋度的平均，也为零，所以空间均值不变。取非恒定的周期实光滑函数 $\psi(x)=\cos(2\pi x_1/L)$，令 $\mathbf E(t,x)=\nabla\psi(x)$、$\mathbf B=0$。两场都不随时间变，电场是梯度，磁场为零，所以两条旋度方程都成立；但 $\nabla\cdot\mathbf E=\Delta\psi=-(2\pi/L)^2\psi$ 不恒为零，不满足无源电场的散度约束。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 对常向量 $v$，$\nabla\cdot(vg)=\mathbf n\cdot v\,g'$，$\nabla\times(vg)=\mathbf n\times v\,g'$，$\partial_t(vg)=-cv g'$。两种场的常向量都与 $\mathbf n$ 垂直，所以散度为零。$\partial_t\mathbf B=-(\mathbf n\times\mathbf e)g'=-\nabla\times\mathbf E$。又 $\mathbf n\times(\mathbf n\times\mathbf e)=-\mathbf e$，所以 $c^2\nabla\times\mathbf B=-c\mathbf e g'=\partial_t\mathbf E$。由 $|\mathbf n\times\mathbf e|=|\mathbf e|$ 及 $\mathbf e\times(\mathbf n\times\mathbf e)=|\mathbf e|^2\mathbf n$，有
$$
u=\varepsilon_0|\mathbf e|^2g^2,\qquad
\mathbf S=c\,\varepsilon_0|\mathbf e|^2g^2\mathbf n=cu\,\mathbf n.
$$
这个结果不要求波形是正弦函数。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 设 $\omega=ck$。逆向波的电场是 $E_*\mathbf e_2\cos(kx_1+\omega t)$，磁场是 $-(E_*/c)\mathbf e_3\cos(kx_1+\omega t)$，磁场负号来自将传播方向换成 $-\mathbf e_1$。两束叠加后
$$
\mathbf E=2E_*\cos(kx_1)\cos(\omega t)\mathbf e_2,\qquad
\mathbf B=(2E_*/c)\sin(kx_1)\sin(\omega t)\mathbf e_3.
$$
因此
$$
\begin{aligned}
\mathbf S&=4c\varepsilon_0E_*^2\cos(kx_1)\sin(kx_1)\cos(\omega t)\sin(\omega t)\mathbf e_1,\\
u&=2\varepsilon_0E_*^2\bigl(\cos^2(kx_1)\cos^2(\omega t)+\sin^2(kx_1)\sin^2(\omega t)\bigr).
\end{aligned}
$$
在一个完整空间周期内，$\cos(kx_1)\sin(kx_1)$ 平均为零，两种平方平均都为 $1/2$。所以空间平均通量为零，而平均能量密度恒为 $\varepsilon_0E_*^2$。局部的瞬时通量一般不为零；“驻波”是说平均输运抵消，不是每一点从未交换能量。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 任取 $t>0$ 与 $|x_*|>R_0+ct$。以 $x_*$ 为中心、$ct$ 为半径的初始球中的每一点 $x$ 都满足 $|x|\ge |x_*|-|x-x_*|\ge |x_*|-ct>R_0$，所以在初始球上两场和零解相同。全空间光滑解包含这个球上方的整个闭锥。用定理 7.3 比较原解和零解，在锥尖 $(t,x_*)$ 相同。$t=0$ 就是题设。整个论证只依赖每个这样的球中的局部能量。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 显式的波动解是
$$
\mathbf E(t,x)=\frac{\sin(ck t)}{ck}\cos(kx_1)\mathbf e_2,\qquad \mathbf B(t,x)=0.
$$
直接求两次时间导数和空间 Laplace 算子，得到原场各乘 $-(ck)^2$ 与 $-k^2$（零场也满足），所以各自满足所给波动方程，初值和初速度也正确。电场只有第二分量而且与 $x_2$ 无关，故两场散度均为零。但若它们满足 Maxwell，在 $t=0$ 必有 $\partial_t\mathbf E(0)=c^2\nabla\times\mathbf B(0)=0$，与题设的非零函数矛盾。零散度并不能代替两条旋度方程对初速度的约束。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 常系数下，Gauss 约束 $\rho=\nabla\cdot(\varepsilon E)$ 由命题 8.1 保留，所以 $\nabla\cdot(\sigma E)=(\sigma/\varepsilon)\rho$。由连续方程，$\partial_t\rho=-(\sigma/\varepsilon)\rho$，从而 $\rho(t,x)=e^{-\sigma t/\varepsilon}\rho(0,x)$。周期空间中散度的积分为零，故满足该约束的 $\rho$ 必须均值为零。非零常数电荷背景不能出自这样的周期位移场。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 均匀场的旋度是零，(8.1) 退化为 $\varepsilon\dot E=-\sigma E$、$\mu\dot H=0$。解为 $E(t)=E_0e^{-\sigma t/\varepsilon}$、$H(t)=H_0$。单位体积场能
$$
e(t)=\tfrac12\varepsilon|E_0|^2e^{-2\sigma t/\varepsilon}+\tfrac12\mu|H_0|^2
$$
趋于 $\mu|H_0|^2/2$。其时间导数是 $-\sigma|E_0|^2e^{-2\sigma t/\varepsilon}=-\sigma|E(t)|^2$，而空间均匀的能流无散度，所以恰满足 (8.3)。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 特征多项式 $\lambda^2+5\lambda+4=(\lambda+1)(\lambda+4)$。写 $u(t)=A e^{-t}+B e^{-4t}$，初值给 $A+B=1$、$-A-4B=0$，故
$$
u(t)=\tfrac43e^{-t}-\tfrac13e^{-4t}.
$$
慢衰减分支的系数不为零，长期幅度以速率一衰减。若改用恰好落在另一个特征方向的初值，则只有速率四，说明应区分可出现的模态与某个给定初态实际留下的模态。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 第一重不等式 $|E\times H|\le|E||H|$ 在两者正交时取等（零场分量也不破坏该等式）；第二重由 $(\sqrt\varepsilon|E|-\sqrt\mu|H|)^2\ge0$，等号要求两个加权幅度相等。故完整等号是两场都零，或者两场非零、互相正交且 $\sqrt\varepsilon|E|=\sqrt\mu|H|$。自由横波若向单位方向 $n$ 传播，则 Faraday 方程给 $H=\sqrt{\varepsilon/\mu}\,n\times E$，并且 $n\cdot E=0$。于是 $S=\sqrt{\varepsilon/\mu}|E|^2n$，$e=\varepsilon|E|^2$，因此 $S=ce\,n$，其中 $c=1/\sqrt{\varepsilon\mu}$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 若目标点 $x_0$ 满足 $|x_0|>R+c_*t$，取 $0<\delta<|x_0|-R-c_*t$。考虑以 $x_0$ 为球心、时刻 $s$ 的半径为 $\delta+c_*(t-s)$ 的球。所有这些球离开初始及源支撑，所以圆锥底部场能为零且内部 $J=0$。缩球能量估计给末时球 $B_\delta(x_0)$ 上能量仍为零。由于正材料系数和场的连续性，两场都在此球为零，特别地目标点为零。这就得出所述支撑界。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 由于 $\sigma_*>0,\omega>0$，选取的 $\theta$ 确在 $(0,\pi/2)$。它使 $L^2$ 项的下界系数等于
$$
\omega\sigma_*\sin\theta-\omega^2\varepsilon_{\max}\cos\theta
=\omega^2\varepsilon_{\max}\cos\theta.
$$
旋度项的下界则为 $\mu_{\max}^{-1}\cos\theta$，所以一个强制常数是 $\cos\theta\min\{\mu_{\max}^{-1},\omega^2\varepsilon_{\max}\}>0$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 波数 $k=2e_3$，而 $J$ 为横向，且 $|k|^2-\omega^2=0$。由 (9.4) 得 $-2i\sigma E=2iJ$，故 $E=-(J_0/\sigma)e_1e^{2ix_3}$。再由 $H=(i\omega)^{-1}\nabla\times E=(k/\omega)\times E$，得到 $H=-(J_0/\sigma)e_2e^{2ix_3}$。如果 $J_0\ne0$，两个响应的幅度都正比于 $\sigma^{-1}$；这个结论是在驱动频率恰固定于无损频率时得出的。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 取
$$
E=-\frac{\nabla f}{\sigma-i\omega\varepsilon},\qquad H=0,\qquad
\rho=-\frac{\varepsilon\Delta f}{\sigma-i\omega\varepsilon}.
$$
该电场无旋度，且第一条同频方程恰由 $(\sigma-i\omega\varepsilon)E=-J$ 成立。电荷连续方程左边为
$$
-i\omega\rho+\nabla\cdot(\sigma E+J)
=\frac{i\omega\varepsilon\Delta f}{\sigma-i\omega\varepsilon}
+\left(1-\frac{\sigma}{\sigma-i\omega\varepsilon}\right)\Delta f=0 .
$$
若 $\sigma>0$，定理 9.1 还说明这是唯一响应。若无损且频率是横向共振频率，这个纵向特解可以再加自由横波。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 取 $E=e_2e^{ix_1}$、$H=e_3e^{ix_1}$。两场旋度分别为 $iH,-iE$，因此满足 $\omega=1$ 的零源方程。现在改取 $J=e_2e^{ix_1}$。若有弱解，可在变分式中用 $F=e_2e^{ix_1}$ 测试，等价于取同一波数的横向分量。其系数为 $1^2-1^2=0$，右侧却有非零的 $i$ 倍对应振幅，矛盾。存在自由模态并不代表可以在任意驱动下取得同频解。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 全周期平均时，周期空间中能流的散度积分为零，时间周期首尾能量相同，故平均导电功率等于外加电流给场的平均输入。对复振幅，$|\operatorname{Re}(E e^{-i\omega t})|^2$ 的周期平均为 $|E|^2/2$，而电流与电场点乘的平均为 $\operatorname{Re}(J\cdot\overline E)/2$，于是得到 (9.3)。在练习 9.2 中，每单位体积的损失为 $\sigma|J_0/\sigma|^2/2=|J_0|^2/(2\sigma)$，输入为 $-\operatorname{Re}(J\cdot\overline E)/2=|J_0|^2/(2\sigma)$，二者确实相同。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** 常数系数使 $\int_Y a_0\xi\cdot\nabla v=0$，因为周期梯度平均为零。取 $v=w_\xi$ 得 $\int_Ya_0|\nabla w_\xi|^2=0$，零均值下 $w_\xi=0$。所以 $A_a=a_0I$，而调和与算术平均均为 $a_0$，上下界都取等。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** 法向位移恒为 $8/5$，切向场恒为二。故在 $a=1$ 时 $E=(8/5,2)$、$D=(8/5,2)$，在 $a=4$ 时 $E=(2/5,2)$、$D=(8/5,8)$。平均电场恰为 $(1,2)$，平均位移为 $(8/5,5)$，单胞能量 $\xi\cdot A_a\xi=8/5+10=58/5$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** 沿层为 $4-3\theta$，跨层为 $4/(1+3\theta)$，故比值 $(4-3\theta)(1+3\theta)/4=1+(9/4)\theta(1-\theta)$。在 $\theta=1/2$ 时二次因子最大为 $1/4$，故比值最大为 $25/16$；只剩单一材料时回到一。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 取 $Q=2^{-1/2}\begin{pmatrix}1&-1\\1&1\end{pmatrix}$，则 $Q\operatorname{diag}(2,8)Q^{\mathsf T}=\begin{pmatrix}5&-3\\-3&5\end{pmatrix}$。新的坐标观测方向混合了两个不同主值，故在坐标轴方向施加电场时，平均位移可以在另一坐标也有分量。主值仍是二和八，并没有出现新材料参数。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 上界对应候选 $w=0$。由定理的能量差公式，它取等恰当且仅当 $w_\xi=0$（周期零均值）；这又恰等价于弱式 $\int_Y a\xi\cdot\nabla v=0$，即 $\operatorname{div}(a\xi)=0$。层状情形右端分布为 $\xi_1\,\partial_1a$。纯沿层有 $\xi_1=0$，故取等；非恒定 $a$ 时 $\partial_1a$ 作为分布非零，非零的纯跨层方向不取等。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** 原行列式为五，故倒数介质矩阵为 $\begin{pmatrix}3/5&1/5\\1/5&2/5\end{pmatrix}$。其行列式为 $(6-1)/25=1/5$，也可由旋转共轭不改行列式、逆阵把行列式取倒数得出。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 原矩阵为 $\operatorname{diag}(8/5,5/2)$，行列式四。倒数介质的相值为一及 $1/4$，跨层的调和平均为 $2/5$、沿层算术平均为 $5/8$，即 $\operatorname{diag}(8/5,5/2)/4$。原材料有反相平移，保证两个主值相乘是四；但无交换层法向和切向的九十度对称，不能推出两主值相同。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** 令 $b(x)$ 是 $x$（模一）落在后半区间的指示函数。两相由 $b(y_1)$ 与 $b(y_2)$ 是否相等决定。除边界外，$b(1/2-y_2)=b(y_2)$，故换成 $(1/2-y_2,y_1)$ 只交换两个半区标签，不改相位。横移半格则翻转一个标签。于是有效值为 $\sqrt{1\cdot9}=3$；调和界为 $9/5$，算术界为五，确有 $9/5<3<5$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 旋转换坐标给 $A_a=J A_aJ^{\mathsf T}$，对称性与正定性推出 $A_a=kI$、$k>0$；(11.1) 给 $A_{1/a}=k^{-1}I$。没有反相平移或其他把 $A_{1/a}$ 用已知材料参数与 $A_a$ 关联起来的关系，这只是互为倒数，不能确定 $k$。例如任何常数系数 $a=a_0>0$ 都有旋转对称，所得 $k$ 可以是任意 $a_0$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 取 $\xi=A_a^{-1}\eta$，令单胞位移 $D_*=a(\xi+\nabla w_\xi)$，它无散且平均 $\eta$。任意候选写 $D=D_*+V$，则 $V$ 无散、平均零，因而 $\langle(\xi+\nabla w_\xi)\cdot V\rangle=0$：常数项用零均值，梯度项用弱无散与周期 $H^1$ 测试（光滑周期函数稠密）。展开平方给能量差 $\langle a^{-1}|V|^2\rangle\ge0$。故最小值是 $D_*$ 的能量 $\langle a|\xi+\nabla w_\xi|^2\rangle=\xi\cdot A_a\xi=\eta\cdot A_a^{-1}\eta$。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 磁场的旋度仅有 $y$ 分量非零，且
$$
(\nabla\times H)_y=\partial_z H_x-\partial_x H_z
=\frac{i}{\omega\mu}(U''-\beta^2U)e^{i\beta x}.
$$
令它等于 $-i\omega\varepsilon U e^{i\beta x}$ 即得 $U''+(\omega^2\mu\varepsilon-\beta^2)U=0$。当 $\mu$ 在两层不同，切向磁场振幅与 $U'/\mu$ 成正比，连续的是 $U'/\mu$ 而非 $U'$；无表面电流也不会把两者自动变成同一个条件。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 用严格不等式 $j\pi/2<V$。在 $V=\pi/2$，只有 $j=0$ 的偶模式；在 $V=\pi$，有 $j=0,1$，一偶一奇；在 $V=3\pi/2$，有 $j=0,1,2$，偶、奇、偶。当 $V=j\pi/2$ 恰碰新分支，$u=V$ 会给 $w=0$，外侧延拓不再指数衰减，非零场不平方可积，因此只数旧分支。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 基模偶对称，$w=u\tan u=(\pi/4)\tan(\pi/4)=\pi/4$。故 $V=\sqrt{u^2+w^2}=\pi/(2\sqrt2)$，小于 $\pi/2$，此时确实只有基模。由 $w=a\sqrt{\beta^2-k_2^2}$ 得 $\beta^2=k_2^2+\pi^2/(16a^2)$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 右包层的平方积分是 $\int_0^\infty e^{-2w s/a}\,ds=a/(2w)$。奇或偶都使左包层的模相同，故两侧和 $a/w$。当逼近截止而 $w\downarrow0$，在固定边界振幅的归一化下平方范数发散。如果反过来把全域范数定为一，边界幅度至多为 $\sqrt{w/a}$，因而趋于零；包层的长尾不能忽略。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** $j=0$ 的偶根有 $u_0\in(0,\pi/2)$，$j=1$ 的奇根有 $u_1\in(\pi/2,3\pi/4)$。因此 $u_0<u_1$，而 $\beta^2=k_1^2-u^2/a^2$ 随 $u$ 下降，所以 $\beta_0>\beta_1$。同样 $w=\sqrt{V^2-u^2}$ 随 $u$ 下降，所以 $w_0>w_1$；物理衰减长度 $a/w$ 较短的是偶基模。这是相对同一 $V$ 下的排序，不要求求得两根的数值。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 偶支上 $w=\rho u\tan u$，所以当 $u=\pi/4$ 时 $w=\pi/16$，再由平方和得到 $V=\pi\sqrt{17}/16$。把该 $u$ 代进 TE 方程右边得 $\pi/4>w$，而 TE 左边随 $u$ 减、右边随 $u$ 增，故 TE 的唯一交点在其左侧。于是 TE 的 $u$ 较小，$w$ 和 $\beta$ 都较大，外层衰减长度较短。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 写 $s=V-\pi/2\downarrow0$。基于第 $1$ 支的界面式，两种 $w$ 的首项分别为 $(\pi/2)s$ 和 $(\pi/8)s$，所以 $w_{\rm TM}/w_{\rm TE}\to1/4$。两种偏移都是各自 $w^2/a^2$，故偏移的 TM/TE 比趋向 $1/16$；长度为 $a/w$，其 TM/TE 比趋向 $4$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 由 $w=(u/4)\tan u=u^2/4+O(u^4)$ 及 $u<V$ 得 $w=O(V^2)$，于是 $u^2=V^2+O(V^4)$。故 $w\sim V^2/4$、$a/w\sim4a/V^2$ 和 $\beta^2-k_2^2\sim V^4/(16a^2)$。非零阶的线性项来自 $(c+\delta)\tan\delta$ 的 $c\delta$；基模 $c=0$，这一项消失，且不能用含 $1/(2c)$ 的估计。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 阈值 $j\pi/2<V$ 给 $j=0,1,2$，每支各有一对。按 $\beta$ 递减的次序为 TE$_0$、TM$_0$、TE$_1$、TM$_1$、TE$_2$、TM$_2$。同一支上，$\rho<1$ 使 TM 方程右边降低，根的 $u$ 向右移，所以 $\beta$ 较小；跨支比较只用第 $j$ 支所有 $u$ 都小于第 $j+1$ 支所有 $u$，无需再比较界面系数。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 取 $b=\pi/2$。当 $V$ 大时，$w/V\to1$，且 $u\to b$，所以由 $\tan(b-u)=\gamma u/w$ 得 $V(b-u)\to\gamma b$。对 TE、TM 分别用 $\gamma=1,2/3$，相减得
$V(u_{\rm TM,0}-u_{\rm TE,0})\to b-(2/3)b=\pi/6$。

</div>
