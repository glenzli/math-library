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

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**14.1。** 左包层衰减解为 $U(0)e^{q_Lz}$，故在零处的导数向右增加，等于 $q_LU(0)$；右包层是 $U(d)e^{-q_R(z-d)}$，在 $d$ 处的导数等于 $-q_RU(d)$。将这两个导数各乘相应 $w_i$，再除芯层的 $w_c$，给 $U'(0)=\eta_Lq_LU(0)$ 和 $U'(d)=-\eta_Rq_RU(d)$。符号来自两个半直线的衰减方向，不是把同一个 Robin 条件机械复制到两端。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**14.2。** 此时 $p_0=\sqrt5,\ q_0=\sqrt3$。所以
$$
d_{\rm TE,0}^*=\frac{\arctan\sqrt{3/5}}{\sqrt5},\qquad
d_{\rm TM,0}^*=\frac{\arctan(9\sqrt{3/5})}{\sqrt5}.
$$
$\sqrt{3/5}<1<9\sqrt{3/5}$，故给定厚度 $d=\pi/(4\sqrt5)$ 介于两种截止之间。又 $dp_0=\pi/4$ 远小于下一阶的阈值 $\pi+\theta_*$，所以有一个 TE 基模，TM 为零。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**14.3。** 包层相同则 $q_0=0$、$\theta_*=0$，条件是 $j\pi<dp_0$，计数 $\lceil dp_0/\pi\rceil$。写芯层半厚为 $a=d/2$，旧归一化量 $V=ap_0$，这正是 $\lceil2V/\pi\rceil$。在 $dp_0=\pi$ 时只许 $j=0$；刚超过 $\pi$ 后，$j=1$ 也严格满足不等式，因此有两个。截止相等时不能把左尾或右尾的常值延伸误计为导模。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**14.4。** 两角满足 $0<\theta_*^{\rm TE}<\theta_*^{\rm TM}<\pi/2$，因此 $\bigl(dp_0-\theta_*^{\rm TE}\bigr)/\pi$ 比对应的 TM 值大但差小于 $1/2$。两数的上取整至多差一，取与零的最大值也不会增加差距。TE 的阈值较低，模式数不会少于 TM。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**14.5。** 对 $\beta^2=9$，有 $p=\sqrt3,\ q_L=1,\ q_R=\sqrt6$，故 $d=(2\pi+\arctan(1/\sqrt3)+\arctan\sqrt2)/\sqrt3=(2\pi+\pi/6+\arctan\sqrt2)/\sqrt3$。相位式已经给出允许区间内的第 $2$ 阶根，故由定理 14.2 有 $d>d_2^*$。截止厚度随 $j$ 严格递增，所以 $j=0,1$ 两支也都已经存在。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1。** 此例 $p_0^2=5$，TE 的 $\eta_L=1$，TM 的 $\eta_L=9/4$，所以 $\delta/s$ 的极限分别为 $5$ 和 $20/9$。在相同小 $s$ 下，TM 的左侧衰减速率更小，尾巴更长。对各偏振而言，左侧速率 $\delta$ 又比右侧 $q_R$ 小，后者趋于正的 $\sqrt3$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2。** 对称时 $\theta_L=\theta_R=\arctan(\eta\delta/p)$，且 $d_j^*=j\pi/p_0$。在相位式中展开，$p_0s=2\eta\delta/p_0+O(\delta^2)$，故 $\delta/s\to p_0^2/(2\eta)$，恰是固定非对称斜率的一半。固定 $q_0>0$ 时 $q_R-q_0=\delta^2/(\sqrt{q_0^2+\delta^2}+q_0)$ 的二次界含 $1/q_0$；$q_0=0$ 时这个差直接等于 $\delta$。因此相位右端的余项在材料变对称时不保持统一的二次界。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3。** 用左端值为一的振幅作基准，固定非对称下其平方范数等于 $1/(2\delta)+O(1)$，其中有界项来自芯层和右侧。要将该范数归一，须乘 $\bigl(1/(2\delta)+O(1)\bigr)^{-1/2}\sim\sqrt{2\delta}$，这就是新的 $|U(0)|$。尽管边界幅度趋零，左尾长度却按 $1/\delta$ 增长，故左尾占总平方范数的比值反而趋一。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4。** 移项得 $\sqrt{1+u^2}=1+\xi-u$，平方后消去 $u^2$，得 $u=[(1+\xi)^2-1]/[2(1+\xi)]$；该解非负，且移项右端也为正，因此没有平方产生的多余根。写成 $u=\tfrac12[(1+\xi)-(1+\xi)^{-1}]$。小 $\xi$ 下 $u=\xi-\xi^2/2+O(\xi^3)$；大 $\xi$ 下 $u=\xi/2+1/2-1/(2\xi)+O(\xi^{-2})$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5。** $\xi=1$ 给 $u=(4-1)/4=3/4$，所以 $\delta/q_0\to3/4$、$q_R/q_0\to\sqrt{1+(3/4)^2}=5/4$。左尾占比趋于 $(5/4)/(5/4+3/4)=5/8$，在固定非对称时的一和完全对称时的二分之一之间。它描述的是两种尾长的竞争，不是把左右材料参数简单平均。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

$\rho=(2-6)/(2+6)=-1/2$，$\tau=12/8=3/2$。在界面原点，两核距离都是 $h$。上方给 $Q(1+\rho)/(4\pi\varepsilon_1h)=Q/(16\pi\varepsilon_0h)$，下方给 $Q\tau/(4\pi\varepsilon_2h)$，同样为这个值。同时 $1-\rho=\tau$，传向量也接起来。力由 (16.3) 得 $F_z=-Q^2/(64\pi\varepsilon_0h^2)$，沿着向下的方向指向介电界面。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

$\rho\to-1$，故 $\phi_1$ 趋于
$$
\frac{Q}{4\pi\varepsilon_1}\left(\frac1{|x-a|}-\frac1{|x-a^*|}\right),
$$
界面值为零，反应能趋于 $-Q^2/(16\pi\varepsilon_1h)$。虽然 $\tau Q\to2Q$，下方势的实际系数 $\tau Q/(4\pi\varepsilon_2)$ 趋零。这个源的形式位置还在下半空间之外，因此不能把趋于 $2Q$ 的计算系数解释为材料内新增了两倍真电荷。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

$\rho=(1-1/3)/(1+1/3)=1/2$，力为 $Q^2/(32\pi\varepsilon_1h^2)>0$（$Q\ne0$），即离开界面。反应能是 $Q^2/(32\pi\varepsilon_1 h)$，随 $h$ 增加而减小，所以 $-\partial_h U_{\rm r}=Q^2/(32\pi\varepsilon_1h^2)$。即使 $Q$ 为负，镜像与它同号，两个电场因子相乘后仍是推开。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

两点间距离为 $D=\sqrt{L^2+(h+d)^2}$。上方为源时下区势是
$$
\frac1{4\pi\varepsilon_2D}
\frac{2\varepsilon_2}{\varepsilon_1+\varepsilon_2}
=\frac1{2\pi(\varepsilon_1+\varepsilon_2)D}.
$$
交换时，上区的延拓权重与介电常数中的二分别改成一；二者仍相消，得同一个值。单独比较两种 $\tau$ 会发现它们不同，真正对称的是带上 $1/\varepsilon$ 后的势核。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

两电荷至对方镜像的距离都为 $D=\sqrt{L^2+4h^2}$。$Q_1$ 乘 $Q_2$ 镜像在其位置的势给 $\rho Q_1Q_2/(4\pi\varepsilon_1D)$，反过来同样。把这两份加在一起再乘整体的二分之一，交叉项是
$$
U_{{\rm r},12}=\frac{\rho Q_1Q_2}{4\pi\varepsilon_1\sqrt{L^2+4h^2}}.
$$
各电荷自己的镜像项只有一份，仍各自带上充电过程的二分之一；真源与真源的直接势不在本项里。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

对每个 $k>0$，$d\downarrow0$ 时 $\tanh(kd)\to0$，所以 $\mathcal R\to\rho_{13}$；$d\to\infty$ 时 $\tanh(kd)\to1$，所以 $\mathcal R\to\rho_{12}$。被积函数以 $k e^{-2kh}$ 控制，积分得到
$$
F_z\ \longrightarrow\ \frac{Q^2}{16\pi\varepsilon_1h^2}
\begin{cases}\rho_{13}, & d\downarrow0,\\ \rho_{12}, & d\to\infty.\end{cases}
$$
$k=0$ 时有限厚度与任意大厚度的输入比例仍等于底材介电率，但单个 $k$ 对这道逆变换积分不贡献，不能主宰厚膜在固定电荷高度下的极限。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

若 $\varepsilon_2=\varepsilon_3$，则 $\rho_{23}=0$，反射系数恒为 $\rho_{12}$。唯一镜像在 $-h$，权重为 $\rho_{12}Q$，力为 $Q^2\rho_{12}/(16\pi\varepsilon_1h^2)$。若 $\varepsilon_1=\varepsilon_2$，则 $\rho_{12}=0$，只余 $\rho_{23}e^{-2kd}$，镜像在 $-h-2d$、电荷为 $\rho_{23}Q$。此时 $\int k e^{-2k(h+d)}\,dk=1/(4(h+d)^2)$，故 $F_z=Q^2\rho_{23}/(16\pi\varepsilon_1(h+d)^2)$，相当于界面就是下移到 $-d$ 的那一道。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

首镜像在 $-h$，系数 $1/3$。第二个在 $-h-2d$，系数 $(1-1/9)(-1/2)=-4/9$；公比 $-\rho_{12}\rho_{23}=1/6$，故第三个在 $-h-4d$，系数 $-2/27$。无限列总系数为
$$
\frac13+\frac{-4/9}{1-1/6}=-\frac15.
$$
另一方面 $\rho_{13}=(\rho_{12}+\rho_{23})/(1+\rho_{12}\rho_{23})=-1/5$，恰等于 $k=0$ 的有效反射。前三个甚至不必同号，不能只凭最靠近的一个判断远处的力。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

$\rho_{12}=1/3$、$\rho_{13}=-1/3$、$\rho_{23}=-3/5$。故 (17.5) 随 $h$ 严格递减，近处为正、远处为负，零点存在且唯一。若把电荷从零点向上移一小段，$F_z<0$ 会把它朝下拉回；向下移一小段，$F_z>0$ 会把它向上推回。故在竖直方向上是回复力。水平方向没有类似结论，模型的平移对称性甚至使整个平面上的同一高度都无水平力。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

$\varepsilon_1=\varepsilon_3$ 给 $\rho_{23}=-\rho$，所以反射系数为 $\rho(1-e^{-2kd})/(1-\rho^2 e^{-2kd})$。当 $k\downarrow0$，
$$
\mathcal R(k)=\frac{2d\rho}{1-\rho^2}k+O(k^2).
$$
且 $|\mathcal R(k)|\le 2d|\rho|k/(1-\rho^2)$，可对 (17.5) 乘 $h$ 后使用支配收敛。因 $\int_0^\infty u^2e^{-u}\,du=2$，最终
$$
\lim_{h\to\infty}h^3F_z(h)=\frac{Q^2 d\rho}{8\pi\varepsilon_1(1-\rho^2)}.
$$
若 $\rho=0$，所有介质一样，力恒为零；否则远处的首项是三次倒数，而不是通常单界面的二次倒数。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 令 $\chi_s=0$，则 (18.1) 为 $Q/(Sk)$，(18.2) 中间式的核与 $t$ 无关，只剩 $\varphi(r)=Q/(2\pi S r)$。两侧材料同为 $\varepsilon$ 时 $S=2\varepsilon$，因此得到 $Q/(4\pi\varepsilon r)$。虽作二维横向变换，电通量仍分到三维空间的两个半空间；正是两侧的通量分别贡献 $\varepsilon k$ 才恢复普通三维系数。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 对每个波数，用有片的乘子除以同波数的无片乘子，得 $1/(1+r_0k)$。所以两个归一化振幅分别是 $1/(1+r_0k)$ 与 $1/(1+2r_0k)$。当 $kr_0=1$ 时，是 $1/2$ 和 $1/3$；后者相对于它自己的无片值被压低得更多。不同波数无片时已有不同的 $1/k$ 势响应，不能拿两条有片势直接比较来替代这个归一化。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 从正核提出 $1/r$，令 $x=(r_0t/r)^2$。在 $x\geq0$ 上，$(1+x)^{-1/2}=1-x/2+3x^2/8+R_3(x)$，其三阶导数模至多 $15/8$，因而 $|R_3(x)|\leq5x^3/16$。用指数权矩 $\int_0^\infty t^2e^{-t}dt=2$、$\int_0^\infty t^4e^{-t}dt=24$，得到
$$
\varphi(r)=\frac{Q}{2\pi S r}
  \left[1-\frac{r_0^2}{r^2}+9\frac{r_0^4}{r^4}
                 +O\left(\frac{r_0^6}{r^6}\right)\right].
$$
括号余项的绝对值可取 $225(r_0/r)^6$，来自六次矩 $720$。这给逐项积分的控制，不要求每个 $t$ 上的 $x$ 都小。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 在 $r>0$ 的紧子区间，径向导数可由积分中的指数因子支配，故
$$
E_r(r)=\frac{Q}{2\pi S}\int_0^\infty
              \frac{e^{-t}r}{(r^2+r_0^2t^2)^{3/2}}\,dt .
$$
近处代 $t=(r/r_0)u$，变成 $Q/(2\pi\chi_s r)$ 乘 $\int_0^\infty e^{-(r/r_0)u}(1+u^2)^{-3/2}du$。积分由可积函数 $(1+u^2)^{-3/2}$ 支配，极限为一。远处直接提出 $r^{-2}$，用 $e^{-t}$ 支配剩余积分，也得到积分趋一；所以远处是 $Q/(2\pi S r^2)$。正电荷的径向场为正，负电荷的符号反过来。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 束缚面电荷的变换为 $-\xi^{\mathsf T}C\xi\,\widehat\varphi$，故
$$
\widehat\varphi=\frac{\widehat\sigma}
 {S|\xi|+\chi_1\xi_1^2+\chi_2\xi_2^2}.
$$
沿 $x_1$ 与 $x_2$ 波矢方向，分别能读出长度 $\chi_1/S$ 与 $\chi_2/S$。一般单位方向 $e$ 的相应长度是 $e^{\mathsf T}Ce/S$；要对所有方向相同，比较轴向立即得到必要条件 $\chi_1=\chi_2$，此时该张量是标量倍的单位阵，也恰好充分。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 当三个介电率都等于 $\varepsilon$ 时，(19.1) 分式约去 $1+\tanh(kh/2)$，每侧都有 $D_i=\varepsilon k$。于是 $\widehat\varphi_h=Q/(2\varepsilon k)$；用二维角平均与 $\int_0^\infty J_0(kr)dk=1/r$（Abel 解释），得到 $\varphi_h=Q/(4\pi\varepsilon r)$，与 $h$ 无关。这里两界面两边的材料一样，没有实际的反射或界面电荷改动。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 当介电率固定，任何固定 $k>0$ 上 $\tanh(kh/2)\to0$，故 $D_i\to\varepsilon_i k$；中心面势趋 $Q/[(\varepsilon_++\varepsilon_-)k]$。第十八章的 $\chi_s k^2$ 必须由 $\varepsilon_f h$ 保持非零极限才能在方程中留下。这条路径的 $\varepsilon_f h\to0$，因此只剩有点电荷的普通介电界面，而没有片内极化引起的额外波数因子。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 当 $r\to\infty$，$r/\sqrt{r^2+n^2h^2}\to1$，且这个比值不超过一，可用 $p_h^n$ 的几何和支配。故
$$
\lim_{r\to\infty}rG_h(r)
=\frac{1}{4\pi\varepsilon_f}\frac{1+p_h}{1-p_h}
=\frac{1}{4\pi\varepsilon_e}.
$$
当 $r\downarrow0$ 时，同一个比值对每个 $n\geq1$ 趋零，同样可以逐项取极限，只有真源项保留，极限为 $1/(4\pi\varepsilon_f)$。极近处强度由膜本身决定，远处总镜像权重与环境介质的库仑系数匹配。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 对固定 $\varrho>0$，(18.3) 给 $2\pi\chi_s G_{\rm sheet}(h\varrho)-\log(r_0/h)\to\log(2/\varrho)-\gamma_{\rm E}$。所以所求差值极限为
$$
\mathcal C(\varrho)-\log(2/\varrho)+\gamma_{\rm E}.
$$
当 $\varrho\to\infty$，由 (19.5) 的大尺度式，这个差是 $O(\varrho^{-2})$。当 $\varrho\downarrow0$，它等于 $1/(2\varrho)+\log(\varrho/2)+\gamma_{\rm E}+O(\varrho^2)$，主项仍是有限薄膜的 $1/(2\varrho)$。所以“取很薄”不足以让外层对数式在最核心处一致，同时令观察距离缩到厚度下面会看到另一个极限。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 对称薄片的 Fourier 核是 $(2\varepsilon_e k+\chi_s k^2)^{-1}$。用 (19.3) 除以此核，在 $k=K/h$ 得
$$
\frac{\widehat G_h(K/h)}{\widehat G_{\rm sheet}(K/h)}=
\left(\frac{\varepsilon_e h}{\chi_s}+\frac K2\right)
             \frac{1+p_h e^{-K}}{1-p_h e^{-K}}
\longrightarrow\frac K2\coth\!\left(\frac K2\right).
$$
极限对每个 $K>0$ 严格大于一，$K\downarrow0$ 时才趋一；$K\to\infty$ 时按 $K/2$ 增长。这是把波长也一起压到厚度尺度后得到的非平凡比值，(19.2) 只追踪固定波数，不能控制这样的变化。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 令两介电率均为 $\varepsilon$。本题没有面极化时，(20.1) 化为
$$
\widehat G(k)=\frac{1}{\varepsilon k(1+\coth(kd))}
              =\frac{1-e^{-2kd}}{2\varepsilon k}.
$$
第一项是单位真源，第二项是置于距片 $2d$ 处的异号镜像。逐项 Abel 反演得
$$
G(r)=\frac{1}{4\pi\varepsilon}
 \left(\frac1r-\frac1{\sqrt{r^2+4d^2}}\right)
 \sim \frac{d^2}{2\pi\varepsilon r^3}.
$$
边值问题在 $\chi_s=0$ 时仍成立；只是型空间中不再有一个独立的正权迹分量，$\chi_s^{-1}$ 也不再有限。此时应由直接镜像或适用于边界迹泛函的展开得到结果。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 取 $e=(0,\chi_s^{-1})$。用在第二分量上带权 $\chi_s$ 的 Hilbert 内积，$\langle (u,u(0)),e\rangle=u(0)$，故片面单位加载正由它表示。其范数平方为 $\chi_s|\chi_s^{-1}|^2=1/\chi_s$，谱定理给同样的总质量。另一方面 $k^2\widehat G(k)\to1/\chi_s$，因为 (20.1) 的两个半空间通量项在高波数只线性增长。将谱式乘 $k^2$，因 $k^2/(k^2+\ell)$ 单调升到一，由单调收敛可独立读出总质量。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** (20.4) 的系数为 $\varepsilon_+d^2/(2\pi\varepsilon_-^2)$。上侧乘二给分子乘二，下侧乘三给分母乘九，所以新系数是旧系数的 $2/9$。在低谱密度中，$\varepsilon_+\sqrt\ell$ 是开放介质的耗散型复边界值产生的分子，底侧电容则是在 $\ell=0$ 的实通量分母 $a=\varepsilon_-/d$；取倒数的虚部使它平方进入首阶。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 被积函数非负，可先把 $u$ 积掉。对幂次 $j=2,4$，结果是 $\Gamma(j+1)\int_0^\infty \operatorname{sech}^{j+1}t\,dt$。令 $v=\tanh t$，后者化为 $\int_0^1(1-v^2)^{(j-1)/2}dv$。$j=2$ 时为四分之一单位圆面积 $\pi/4$，乘 $2!=2$ 得 $\pi/2$；$j=4$ 时取 $v=\sin\theta$ 后是 $\int_0^{\pi/2}\cos^4\theta\,d\theta=3\pi/16$，乘 $4!=24$ 得 $9\pi/2$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 令 $a=\varepsilon_-/d$、$B=\chi_s+\varepsilon_-d/3$。反演式的实分母主部为 $a-B\ell+O(\ell^2)$，平方加上 $\varepsilon_+^2\ell$ 得 $a^2+(\varepsilon_+^2-2aB)\ell+O(\ell^2)$。于是
$$
\rho(\ell)=\frac{\varepsilon_+}{\pi a^2}\sqrt\ell
 \left[1+\frac{2aB-\varepsilon_+^2}{a^2}\ell+O(\ell^2)\right].
$$
依 (20.3) 换元并用上一题的四次矩，得到
$$
G(r)=\frac{\varepsilon_+}{2\pi a^2 r^3}
 \left[1+\frac{9(2aB-\varepsilon_+^2)}{a^2 r^2}
             +O(r^{-4})\right].
$$
令 $\varepsilon_\pm=\varepsilon$ 并把系数中的 $\chi_s$ 送到零，括号内修正为 $-3d^2/r^2$。单镜像精确式的差直接展开为 $2d^2/r^3-6d^4/r^5+O(r^{-7})$，归一到同一主项恰为这一比例。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 在 $[-d,d]$ 上，偶的 Dirichlet 本征函数是 $\cos(t_n z)$，$t_n=(n+\tfrac12)\pi/d$、$n\geq0$；奇函数在界面为零。以材料权重归一化后，偶函数除以 $\sqrt{\varepsilon d}$，所以谱权重是 $1/(\varepsilon d)$。中心处的区间 Green 函数展开给 $\widehat G(k)=\sum_{n\geq0}[\varepsilon d(k^2+t_n^2)]^{-1}$，对每个固定 $k$ 绝对收敛。二维反演后每项是 $K_0(rt_n)/(2\pi\varepsilon d)$。当 $r$ 大时，$t_n$ 以等差递增，余项的指数尾由几何级数控制；因此
$$
G(r)\sim\frac1{2\pi\varepsilon d}\sqrt{\frac{\pi}{2t_0r}}\,e^{-t_0r},
\qquad t_0=\frac{\pi}{2d}.
$$
这里谱权重的无穷和不有限，却不妨碍相应预解核和远处场收敛。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 对称时方程是 $\chi_s t_1\tan(t_1d)=2\varepsilon$。在 $0<t_1d<\pi/2$，$t\tan(td)$ 对 $t$ 严格递增，所以 $\chi_s$ 越大，满足等式的 $t_1$ 越小。$\chi_s\downarrow0$ 时右侧固定而左侧非 $\chi_s$ 的因子必须发散，故 $t_1\to\pi/(2d)$；$\chi_s\to\infty$ 时根趋零，展开正切得 $\chi_s d\,t_1^2\sim2\varepsilon$。对应的极化最强时衰减长度按 $\sqrt{\chi_s d/(2\varepsilon)}$ 增长。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 对每个固定 $k>0$，$\coth(kd_+)\to1$，因此 (21.1) 回到开放上半空间的 (20.1)。第一根总在 $t_1<\pi/d_+$，故 $t_1\to0$，任何与 $d_+$ 无关的统一正指数率都不可能由这条谱公式推出。有限区间的远尾来自一个单独的最小根；开放上半空间后变成从零开始的连续谱。固定 $k>0$ 看不到不一致性正发生的极低波数，不能把这两种远距离极限互换。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 奇对称模态的界面值 $u(0)=0$，故 (21.2) 的权重为零；在上侧 $u(z)$ 正比 $\sin(t z)$，接地给 $td=n\pi$，$n=1,2,\ldots$。下侧用同一全局奇函数，其全局导数在界面左右相同，所以 $-\varepsilon u_z(0^+)+\varepsilon u_z(0^-)=0$。这正是片面值为零时的跳跃条件。它们确实存在，不能据“片上读不到”说它们不属于纵向谱。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 由 $K_0(u)=\int_0^\infty e^{-u\cosh t}dt$ 与非负换序，$\int_0^\infty uK_0(u)du=\int_0^\infty\operatorname{sech}^2t\,dt=1$。于是
$$
\int_{\mathbb R^2}G\,d^2x_\parallel
  =\sum_j\frac{w_j}{\ell_j}
  =\widehat G(0)
  =\frac1{\varepsilon_+/d_++\varepsilon_-/d_-}.
$$
第一步用了径向测度 $2\pi r\,dr$，正好约去 (21.2) 的 $2\pi$。对均匀面电荷，片内没有切向势梯度，所以不激发 $\chi_s$ 对应的极化；两个平板到接地的电容仍按并联相加。

</div>

## 第二十二章

[返回第二十二章习题](22_grounded_conducting_sphere_kelvin_image_and_force.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 球面上两个平方分别为 $R^2+b^2-2Rb\cos\theta$ 和 $R^2+a^2-2Ra\cos\theta$。代入 $b=R^2/a$，第一个常数项是 $(R/a)^2(R^2+a^2)$，角度项为 $(R/a)^2(-2Ra\cos\theta)$，故给 (22.1)。两个系数都相同，而不只在 $\theta=0$ 时凑出同一个距离。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** 用 $u=\cos\theta$、$dA=2\pi R^2\sin\theta\,d\theta$ 作轴对称积分，所需积分为
$$
 \int_{-1}^1(a^2+R^2-2aRu)^{-3/2}\,du
   =\frac1{aR}\left[\frac1{a-R}-\frac1{a+R}\right]
   =\frac{2}{a(a^2-R^2)} .
$$
乘 (22.3) 的常系数和 $2\pi R^2$ 后，得到 $-QR/a$，和等价球内像源的净电量一致。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** $a^2-R^2=d(2R+d)$，故
$$
     F_z=-\frac{KQ^2R(R+d)}{d^2(2R+d)^2}
            \sim-\frac{KQ^2}{4d^2}.
$$
接地平面的像为 $-Q$，距离 $2d$，直接计算力的朝向平面分量也是 $-KQ^2/(4d^2)$。领先关系不是说有限间隙时球面模型与平面模型精确等同。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** $(a^2-R^2)^{-1}$ 的导数为 $-2a(a^2-R^2)^{-2}$，所以由 (22.5) 得 $-U'=-KQ^2Ra/(a^2-R^2)^2$。若误用 $Q\phi_{\rm im}$，能量整体大一倍，求出的力也会大一倍。像场仍可直接用来算局部力；半因子来自充电时感应场随源一起增长。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 取 $D=\sqrt{a^2+R^2-2aR\cos\theta}$。由球面距离比，错误的和是
$$
                   \phi(R,\theta)=\frac{KQ}{D}(1-a/R).
$$
因 $a>R$，在非零 $Q$ 下它不是零；且 $D$ 随角度变化，即使换成常势而非零势的边界也不相容。必须同时调整像的位置和强度。

</div>

## 第二十三章

[返回第二十三章习题](23_neutral_conducting_sphere_charge_constraint_and_dipole_tail.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1 解。** 中心项为 $KQ_0/|x|$，在球面上恒为 $KQ_0/R=KQ/a$，对应新增总电量 $Q_0=QR/a$，正好抵消原接地值 $Q'=-QR/a$。非零 $Q$ 下，若强令表面仍为零，外域 Dirichlet 唯一性会给回接地解，那份净电量便不是零，故二约束不可同时满足。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2 解。** 令 $D(\theta)=\sqrt{a^2+R^2-2aR\cos\theta}$，相加两处表面密度得
$$
     \sigma=\frac{Q}{4\pi R}
                 \left[\frac1a-\frac{a^2-R^2}{D(\theta)^3}\right].
$$
所以零点满足 $D(\theta)^3=a(a^2-R^2)$。$D$ 在 $0<\theta<\pi$ 严格增加，且 $(a-R)^3<a(a^2-R^2)<(a+R)^3$，故恰有一个角度解。这条纬线之前密度为负，之后为正。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3 解。** 非零 $Q$ 时，由 (23.1) 与 (22.4)，令 $x=R^2/a^2$，
$$
 \frac{F_{\rm neutral}}{F_{\rm grounded}}
              =1-(1-x)^2=2x-x^2.
$$
故远处领先比为 $2R^2/a^2$，趋零；当 $a\downarrow R$，$x$ 趋一，力比趋一。两种条件下始终同为吸引，但差异主要体现在远场。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4 解。** $Q'+Q_0=0$。球心项位置为零，对偶极矩无贡献，另一项给 $Q'b\,\mathbf e_z=-Q R^3/a^2\,\mathbf e_z$。外点电荷在球心的电场是 $-KQ/a^2\,\mathbf e_z$，与它同向，比例为 $R^3/K=4\pi\varepsilon R^3$。这是关于给定 $a$ 的值，而非一根与外点源位置无关的固定偶极。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5 解。** 在中性解上加 $KS/|x|$，等价于在球心再放像强度 $S$；通量给额外净电量 $S$，球面常势整体增加 $KS/R$。外点源位置的新增电场为 $KS/a^2\,\mathbf e_z$，所以力差为 $KQS/a^2\,\mathbf e_z$。其方向取决于 $Q,S$ 的符号，不改原有的中性感应力项。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 令 $X=x-O,P=p-O$，则 $|X|=a,|P|=d$。展开两边得
$$
 \left|X-\frac{a^2}{d^2}P\right|^2
 =a^2-\frac{2a^2}{d^2}X\cdot P+\frac{a^4}{d^2}
 =\frac{a^2}{d^2}|X-P|^2.
$$
两边取正平方根。球面上像的势是 $K q'(d/a)/|X-P|$，与原势 $Kq/|X-P|$ 相消，恰需 $q'=-aq/d$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 由 $w_0=c$，
$$
 w_1=c-\frac{a^2}{2c},\qquad q_1=-\frac a{2c}q_0=-\xi q_0.
$$
下一次反射的分母为 $c+w_1=2c-a^2/(2c)=2c(1-\xi^2)$，所以 $q_2=-(a/(c+w_1))q_1=\xi^2q_0/(1-\xi^2)$。第一像给出互电容的第一项，第二像给出自电容的首个非零修正。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 由
$$
 \frac{\sinh t}{\sinh((n+1)t)}=
 r^n\frac{1-r^2}{1-r^{2n+2}}\le r^n
$$
得 $K|q_n|\le |V|a r^n$。对任何外域点，$|x-z_ne_z|\ge a(1-r)$。所以电势绝对尾和不超过
$$
 \frac{|V|}{1-r}\sum_{n=N+1}^\infty r^n
 = \frac{|V|r^{N+1}}{(1-r)^2}.
$$
这个界对固定正间隙统一适用，却会随 $t\downarrow0$ 退化；不能用同一个固定截断控制接触极限。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 左球的约束是 $Q_L=C_{\rm o}V+C_{\rm d}V_L=0$，所以 $V_L=-C_{\rm o}V/C_{\rm d}$。据右球电量式，
$$
 \frac{Q_R}{V}=C_{\rm d}-\frac{C_{\rm o}^2}{C_{\rm d}}=\frac{C_+C_-}{C_{\rm d}}.
$$
这里把 $Q_R/V$ 理解成线性系数，$V=0$ 时实际电量也是零。由于 $C_+,C_->0$ 且 $C_{\rm d}>0,C_{\rm o}<0$，该系数为正且严格小于 $C_{\rm d}$。中性左球仍有感应极化；它没有从地线获得净电量，并不是左球没有作用。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 同势 $(V,V)$ 每球电量为 $C_+V$，合计 $2C_+V$；差势 $(V,-V)$ 的两球电量为 $\pm C_-V$，合计零；左球接地 $(V,0)$ 的两球电量为 $C_{\rm d}V,C_{\rm o}V$，合计 $(C_{\rm d}+C_{\rm o})V=C_+V$。远离时 $C_{\rm d}\to C_0,C_{\rm o}\to0$，所以同势实验两球各取 $C_0V$，总量除以 $V$ 得 $2C_0$；差势实验只取一侧的量 $C_0V$，而测量电压差是 $2V$，所以得 $C_0/2$。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** $g/a=2(\cosh t-1)=t^2(1+O(t^2))$，取对数有 $\log(a/g)=2\log(1/t)+O(t^2)$。若用半间隙 $b=g/2$，则 $\log(a/g)=\log(a/b)-\log2$，相应
$$
 C_{\rm diff}=\pi\epsilon a\log(a/b)
     +2\pi\epsilon a\bigl(\gamma+\tfrac12\log 2\bigr)+o(\epsilon a).
$$
同一个发散首项的系数不变，变的是与间隙定义配套的常数项。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** $(u\coth u)'=(\sinh u\cosh u-u)/\sinh^2u>0$，因为分子从零起，导数为 $2\sinh^2u>0$。于是 $m\coth(mt)>\coth t$，而 $\log[\sinh t/\sinh(mt)]$ 的导数正是 $\coth t-m\coth(mt)<0$。因此 $C_-/C_0$ 的第 1 项恒等于一，余下正项逐项随 $t$ 减小而增大，任两个不同的正 $t$ 可用第 2 项给出严格不等式。每个有限正间隙上 $C_->C_0$，远离时极限为 $C_0$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 新函数为 $h_b(x)=1/\sinh x-\mathbf 1_{(0,b]}(x)/x$。积分为
$$
 \int_0^\infty h_b(x)\,dx
 =\lim_{\eta\downarrow0}\left[-\log\tanh(\eta/2)-\log b+\log\eta\right]
 =\log(2/b).
$$
本来分出的调和和也变为 $H_{\lfloor b/t\rfloor}=\log(1/t)+\log b+\gamma+o(1)$。加起来 $\log b$ 恰好抵消，净常数仍为 $\gamma+\log2$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 由差势实验定义，$U=V_R-V_L=Q/C_{\rm diff}$、$E=Q^2/(2C_{\rm diff})$。若固定 $Q\ne0$ 且 $g\downarrow0$，
$$
 U\sim\frac{Q}{\pi\epsilon a\log(a/g)},\qquad
 E\sim\frac{Q^2}{2\pi\epsilon a\log(a/g)}.
$$
两者趋零。$Q=0$ 时两球的电量都为零，由电容矩阵正定且外部无源，电势与场能恒为零；此时写比值意义的渐近等价没有必要。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 电势向量是 $V_{\rm av}(1,1)+V_{\rm h}(1,-1)$。两向量正交，平方长度均为二，且是电容矩阵的本征向量。因此
$$
 E=\tfrac12(V_RQ_R+V_LQ_L)=C_+V_{\rm av}^2+C_-V_{\rm h}^2 .
$$
只有 $V_{\rm h}\ne0$ 才对数发散；由 (25.2) 有 $C_-=2C_{\rm diff}$，对数项为 $2\pi\epsilon a V_{\rm h}^2\log(a/g)$，与共同偏置 $V_{\rm av}$ 无关。若 $V_{\rm h}=0$，场能趋于 $C_0\log2\,V_{\rm av}^2$。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1　解。** 从过去静置，$t<0$ 时 $P=0$。对 $t\ge0$ 解一阶方程得 $P(t)=\epsilon_0\Delta\chi E_0(1-e^{-t/\tau})$，在开阶跃处连续。时域卷积也只积分 $0\le s\le t$，核为 $(\Delta\chi/\tau)e^{-s/\tau}$，所以给同一个响应。直接计算其频率积分
$$
 \int_0^\infty \frac{\Delta\chi}{\tau}e^{-s/\tau}e^{izs}ds
 =\frac{\Delta\chi}{1-iz\tau}.
$$
上半平面满足积分衰减要求，实频率也由同一积分给出。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2　解。** 设 $x=\omega\tau>0$，虚部为 $\Delta\chi x/(1+x^2)$，其对 $x$ 导数是 $\Delta\chi(1-x^2)/(1+x^2)^2$，所以唯一最大点在 $x=1$。但 $\omega\operatorname{Im}\chi_{\rm D}=(\Delta\chi/\tau)x^2/(1+x^2)$，对正 $x$ 严格递增，并趋于 $\Delta\chi/\tau$，没有有限频率的最大点。均方电场振幅固定时，平均吸收功率随的是后一条曲线。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3　解。** 解 $\omega_0^2-z^2-i\gamma z=0$ 得
$$
 z_\pm=-i\gamma/2\pm\sqrt{\omega_0^2-\gamma^2/4}.
$$
欠阻尼时平方根为实数，两个虚部等于 $-\gamma/2$；临界时两个根合并到 $-i\gamma/2$；过阻尼时平方根可写成 $i\sqrt{\gamma^2/4-\omega_0^2}$，其正虚部大小仍严格小于 $\gamma/2$，所以两个极点都没有进入实轴或上半平面。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4　解。** 从 $t_0$ 开始静置，则 $P(t_0)=\dot P(t_0)=0$。对有限 $t\ge t_0$，
$$
 \int_{t_0}^t E(s)\dot P(s)\,ds
 =\frac{\dot P(t)^2+\omega_0^2P(t)^2}{2\epsilon_0 f}
  +\frac{\gamma}{\epsilon_0 f}\int_{t_0}^t\dot P(s)^2\,ds .
$$
右边两项均非负：第一项是暂存而可能返回的能量，第二项不可逆耗散。在周期稳态，$P,\dot P$ 下一周期回到同值，所以这一整周期的储能净差为零，电场净做功等于周期内耗散。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5　解。** 所用 Fourier 约定下 $\widehat{\dot P}=-i\omega\epsilon_0\chi(\omega)\widehat E$。由 Parseval 恒等式取实部可得
$$
 \int_{\mathbb R} E(t)\dot P(t)\,dt
  =\frac{\epsilon_0}{2\pi}\int_{\mathbb R}
     \omega\,\operatorname{Im}\chi(\omega)|\widehat E(\omega)|^2d\omega .
$$
即时项 $\chi_\infty$ 是实数，因此在此积分中无贡献；时域中它给 $\epsilon_0\chi_\infty\int E\dot E\,dt=0$，因为紧支撑电场在两端均为零。正负频率的做功权重为偶函数，与正频的平均功率符号一致。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1　解。** 沿实轴从左到右，凹口从 $z=\omega-\epsilon$ 绕到 $z=\omega+\epsilon$，所以 $\phi$ 从 $\pi$ 降至零。因 $dz/(z-\omega)=i\,d\phi$，小弧积分趋于 $iH(\omega)\int_\pi^0d\phi=-i\pi H(\omega)$。零闭合积分于是给 $\operatorname{PV}\int H(\xi)/(\xi-\omega)d\xi=i\pi H(\omega)$；比较实部得 $\operatorname{Im}H(\omega)=-\pi^{-1}\operatorname{PV}\int\operatorname{Re}H(\xi)/(\xi-\omega)d\xi$，负号由此固定。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2　解。** Debye 通道给
$$
 \int_0^\infty\operatorname{Im}\chi(\nu)\frac{d\nu}{\nu}
 =\Delta\chi\int_0^\infty\frac{\tau\,d\nu}{1+\nu^2\tau^2}
 =\frac{\pi}{2}\Delta\chi .
$$
但是 $\nu\operatorname{Im}\chi(\nu)=(\Delta\chi/\tau)(\nu^2\tau^2/(1+\nu^2\tau^2))$ 在无穷远趋于 $\Delta\chi/\tau>0$，故第一频率矩发散。静态面积有限和第一频率矩有限是两个条件。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3　解。** 静态差为 $f_1/\omega_1^2+f_2/\omega_2^2$，高频二阶系数为 $S=f_1+f_2$。所以 (27.3) 的面积为 $\tfrac{\pi}{2}(f_1/\omega_1^2+f_2/\omega_2^2)$，(27.4) 的面积为 $\tfrac{\pi}{2}(f_1+f_2)$。把任一正阻尼加倍不会改这两个量；它一般会改吸收谱的峰值、峰宽和逐频率的损耗，不能把面积恒定误解为整个谱不变。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4　解。** $\varphi$ 的支撑远离零，因此 $\nu\mapsto\varphi(\nu)/\nu$ 是正半轴上有界连续的测试函数。用命题 27.3 得
$$
 \int_0^\infty\varphi(\nu)\operatorname{Im}\chi_{\rm L}(\nu)d\nu
  =\frac{\pi f}{2}\int_0^\infty\frac{\varphi(\nu)}{\nu}\,d\mu_\gamma
  \ \longrightarrow\ \frac{\pi f}{2\omega_0}\varphi(\omega_0).
$$
(27.3) 对每个 $\gamma>0$ 都给同一非零面积 $\pi f/(2\omega_0^2)$，虽然几乎所有固定频率的损耗虚部趋零。峰宽缩小、峰高上升，逐点收敛没有一条适合全区间积分的统一控制，不能把零逐点极限直接代进积分。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5　解。** 静态积分仍为 $\frac{\pi}{2}(\Delta\chi+f/\omega_0^2)$，要减去实瞬时项 $\chi_\infty$ 后再读静态差。Lorentz 的第一频率矩为 $\pi f/2$，但 Debye 的正量 $\nu\operatorname{Im}\chi_{\rm D}(\nu)$ 趋于 $\Delta\chi/\tau>0$，使总第一频率矩发散。高频端正是 Debye 的 $O(1/z)$ 项不能纳入 (27.4) 的 $O(1/z^2)$ 情形；两个通道的损耗为非负，不会彼此抵消。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 令 $p=|k|$。横向角度积分给 $d^2k/(2\pi)^2=p\,dp/(2\pi)$，乘零点能的公共系数 $\hbar c/2$ 得 $\hbar c/(4\pi)$。换 $t=\sqrt{p^2+q^2}$ 时，$p\,dp=t\,dt$，另一个 $t$ 是零点能里的频率因子。故剩 $I_\epsilon(q)=\int_q^\infty t^2 e^{-\epsilon t}dt$；零横向波数仍有法向波数 $q$，所以下限不是零。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** 一串间隔为 $d$ 的正波数改作连续参考时，每单位波数有 $1/d$ 个模式。交换两个非负积分得到
$$
 \frac1d\int_0^\infty dq\int_q^\infty t^2e^{-\epsilon t}\,dt
           =\frac1d\int_0^\infty t^3e^{-\epsilon t}dt
           =\frac6{d\epsilon^4}.
$$
乘上 $\hbar c/(4\pi)$ 即 (28.2)。若固定 $\epsilon$ 且深度加倍，$d$ 减半，体积参考的能量每面积加倍。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 用几何和后微分的函数是
$$
 \frac1{\epsilon(e^{\epsilon d}-1)}
  =\frac1{d\epsilon^2}-\frac1{2\epsilon}
      +\frac d{12}-\frac{d^3\epsilon^2}{720}+O(\epsilon^4 d^5).
$$
微分两次给 $6/(d\epsilon^4)-1/\epsilon^3-d^3/360+O(\epsilon^2d^5)$；其中 $d/12$ 对 $\epsilon$ 恒定，没有留下贡献。$-\tfrac1{2\epsilon}$ 给独立于 $a$ 的端点发散，$-d^3\epsilon^2/720$ 给有限的 $-d^3/360$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** 设 $C=\pi^2\hbar c/1440$，则 $\mathcal E=-Ca^{-3}$，所以压力 $-\mathcal E'(a)=-3Ca^{-4}$，方向使板距减小。板距加倍使能量绝对值变为 $1/8$、压力绝对值变为 $1/16$。若将能量直接除以板距，会漏掉导数给的因子三。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 有限能量之和为 $-C[a^{-3}+(L-a)^{-3}]$，故沿 $a$ 增大的净力压为
$$
                 -3C a^{-4}+3C(L-a)^{-4}.
$$
当 $a<L/2$ 时，前一项的绝对值较大，故净力为负，吸向较近的墙。体积项在固定截断下与 $a+(L-a)=L$ 成正比，不因内板移动改变；表面项同样不依赖 $a$，故都不进净力。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解。** 在 $z\ne z'$ 取两边的衰减解 $G=C e^{-\kappa|z-z'|}$。跨点积分 $(-\partial_z^2+\kappa^2)G=\delta_{z'}$，得导数差 $-1$；它又等于 $-2\kappa C$，故 $C=1/(2\kappa)$。联合密度在零处为 $(2\pi)^{-1}(\det\Sigma)^{-1/2}$，两个边缘密度乘积为 $(2\pi)^{-1}(\Sigma_{11}\Sigma_{22})^{-1/2}$。相除等于 $(1-r^2)^{-1/2}$，其中 $r=e^{-a\kappa}$。当板距无穷时相关系数趋零，约束渐独立，权重比趋一。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解。** $\xi_0=0$，但 $\kappa=|k|$ 仍随横向波数变化。角度积分给
$$
 \frac T{4\pi}\int_0^\infty k\log(1-e^{-2ak})\,dk
    =-\frac{T}{4\pi}\sum_{m\ge1}\frac1m\frac1{(2am)^2}
    =-\frac{T\zeta(3)}{16\pi a^2}.
$$
横向二维积分中的 $k\,dk$ 将零点的对数奇性变成可积量，也提供决定面积归一和板距平方的尺度。只取 $k=0$ 恰丢掉了所有这一频率上的横向传播模式。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解。** 低温时 $T\sum_n$ 变为 $\int_{\mathbb R}d\xi/(2\pi)$，计数多一个连续方向。球坐标给 $\mathcal F_{\rm int}(a,0)=(4\pi^2)^{-1}\int_0^\infty\kappa^2\log(1-e^{-2a\kappa})d\kappa$。展开对数并用 $\int_0^\infty\kappa^2e^{-2am\kappa}d\kappa=2/(2am)^3$，得
$$
 -\frac1{4\pi^2}\sum_{m\ge1}\frac{2}{m(2am)^3}
    =-\frac{\zeta(4)}{16\pi^2 a^3}
    =-\frac{\pi^2}{1440a^3}.
$$
负号来自 $\log(1-e^{-2a\kappa})<0$；第三次倒数来自三维径向测度。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解。** 压力公式的 $n=0$ 项是
$$
 -\frac{T}{2\pi}\int_0^\infty\frac{k^2\,dk}{e^{2ak}-1}
    =-\frac{T}{2\pi}\sum_{m\ge1}\frac{2}{(2am)^3}
    =-\frac{T\zeta(3)}{8\pi a^3}.
$$
固定 $T$ 对 $-T\zeta(3)/(16\pi a^2)$ 取负导数正好给同一个值。全压力还包含非零频率，但其高温贡献受指数因子压低。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解。** 分部积分给 $\int_s^\infty\kappa e^{-2a\kappa}d\kappa=e^{-2as}(s/(2a)+1/(4a^2))$。对 $n\ge1$，$s=2\pi nT$，所以指数为 $e^{-4\pi a nT}$，是板间单程距离乘二的指数。负 $n$ 有同样项。记 $r=e^{-4\pi aT}$，两类系数分别求和为 $\sum_{n\ge1}r^n=r/(1-r)$ 和 $\sum_{n\ge1}nr^n=r/(1-r)^2$。$aT$ 大时都带 $O(r)$，余项首个指数为 $e^{-4\pi aT}$。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

$\nabla\times\mathbf H=(-H',0,i\beta H)=-i\omega\epsilon_0\epsilon\,\mathbf E$ 给 $E_x=H'/(i\omega\epsilon_0\epsilon)$ 与 $E_z=-\beta H/(\omega\epsilon_0\epsilon)$。再将它们代入 $\nabla\times\mathbf E=(0,E_x'-i\beta E_z,0)=i\omega\mu_0\mathbf H$，得 $H''=(\beta^2-\epsilon\omega^2/c^2)H$。切向 $E_x$ 连续要求 $H'/\epsilon$ 连续，而法向 $D_z=-\beta H/\omega$ 连续恰由切向 $H_y$ 的连续性满足；并不要求法向 $E_z$ 自身相等。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

若 $\epsilon_m=-\epsilon_d$，平方后的关系为 $(m-d)\beta^2=k_0^2dm$，左边为零、右边严格正，故没有有限实波数解。若 $-\epsilon_d<\epsilon_m<0$，则 $0<m<d$，同一关系要求 $\beta^2<0$，不能作为实平行传播波数。若 $\epsilon_m>0$，则未平方的 (30.2) 两项均正，已不可能为零。排除最后一类并不需要先去验平方根。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

由 (30.3)，$\kappa_d^2=\beta^2-d k_0^2=k_0^2d^2/(m-d)$。在低频端 $m-d\sim\omega_p^2/\omega^2$，所以
$$
        \kappa_d\sim \frac{d\,\omega^2}{c\omega_p}.
$$
穿透长度 $1/\kappa_d$ 按 $\omega^{-2}$ 发散，而沿面的波长 $2\pi/\beta\sim 2\pi c/(\sqrt d\,\omega)$ 只按 $\omega^{-1}$ 发散。低频较贴近光线并不表示仍有强力的法向束缚，相反尾巴相对沿面波长越来越长。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

$m=8,d=2$，故 $\beta^2/k_0^2=16/6=8/3$。这样 $\kappa_d/k_0=\sqrt{2/3}$、$\kappa_m/k_0=\sqrt{32/3}=4\sqrt{2/3}$，正好有 $\kappa_m/\kappa_d=m/d=4$。金属与介质的功率积分绝对比是 $d^2/m^2=1/16$。符号相反，净功率为介质侧正向功率的 $15/16$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

上侧介质的可传播平面波满足 $(\beta_{\rm inc})^2+k_z^2=d k_0^2$，其中法向波数 $k_z$ 为实。因此 $|\beta_{\rm inc}|\le\sqrt d\,k_0$；即使取掠入射 $k_z=0$，也只到该界。表面模则要求 $|\beta|>\sqrt d\,k_0$。平直且沿面均匀的界面保持切向波数标签，故这种入射无法直接满足束缚表面模的切向匹配。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

对 $\Phi$ 的偶态，膜内 $\Phi'(a)/\Phi(a)=\beta\tanh(\beta a)$；膜外则是 $-\beta$。令电势与 $\epsilon\Phi'$ 连续，得到 $\epsilon_m\tanh(\beta a)=-d$，即 $\epsilon_m=-d\coth(\beta a)$。膜内若取奇态，导数比换成 $\beta\coth(\beta a)$，同样得 $\epsilon_m=-d\tanh(\beta a)$。$E_z=-\Phi'$ 的奇偶与 $\Phi$ 相反，且膜内 $E_z=-\beta H/(\omega\epsilon_0\epsilon_m)$ 的系数与 $z$ 无关，所以 $H$ 和 $E_z$ 同奇偶。于是电势偶对应磁场奇，电势奇对应磁场偶。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

$e^{2\beta a}=3$，所以 $\tanh(\beta a)=1/2,\coth(\beta a)=2$。由 (31.3)，
$$
         \omega_{\Phi\,\mathrm{even}}/\omega_p=1/\sqrt3,\qquad
         \omega_{\Phi\,\mathrm{odd}}/\omega_p=\sqrt{2/3}.
$$
磁场偶态是电势奇态，故在这个例子中为较高频的 $\sqrt{2/3}$ 一支。若只写「对称态」而不说哪个分量对称，容易把这两个频率对调。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

用 $\tanh(\beta a)=(1-q)/(1+q)=1-2q+O(q^2)$、$\coth(\beta a)=1+2q+O(q^2)$。置 $A=\epsilon_\infty+d$，对分母作负二分之一幂展开得到
$$
 \omega_{\Phi\,\mathrm{even}}=\omega_{\rm sp}\bigl(1-(d/A)q+O(q^2)\bigr),
 \qquad
 \omega_{\Phi\,\mathrm{odd}}=\omega_{\rm sp}\bigl(1+(d/A)q+O(q^2)\bigr).
$$
两条根从相反方向逼近同一单界面频率；相减后首项为 $2\omega_{\rm sp}(d/A)q$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

用磁场奇偶命名的差为
$$
 \omega_{H\,\mathrm{even}}-\omega_{H\,\mathrm{odd}}
       \sim \frac{4Q_0}{F_0'(\omega_0)}e^{-2\kappa_m(\omega_0)a},
$$
系数为正。以 $a+\Delta a$ 时的分裂除以 $a$ 时的分裂，极限为 $e^{-2\kappa_m(\omega_0)\Delta a}$。因为是在金属膜内跨过额外的厚度 $2\Delta a$，严格 TM 方程给的是 $\kappa_m(\omega_0)$，不是外侧 $\kappa_d$，也不是静电近似时才可用的 $\beta$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

$\coth(\beta a)\sim1/(\beta a)$、$\tanh(\beta a)\sim\beta a$，所以
$$
  \omega_{\Phi\,\mathrm{even}}\sim \omega_p\sqrt{\beta a/d},\qquad
  \omega_{\Phi\,\mathrm{odd}}=\frac{\omega_p}{\sqrt{\epsilon_\infty}}
     \left(1-\frac{d}{2\epsilon_\infty}\beta a+O((\beta a)^2)\right).
$$
固定 $a>0$ 而令 $\beta\downarrow0$，对较低的偶电势支，$\sqrt d\,\omega/c$ 已按 $\sqrt{\beta}$ 变小，比 $\beta$ 变小得慢；相除得到 $\beta/(\sqrt d\,\omega/c)\to0$。严格双侧衰减却要求 $\beta>\sqrt d\,\omega/c$，故静电近似已不能在这个极限同时保持外侧场衰减。较高支趋向固定正频率，更不能在固定 $a$ 的这个小 $\beta$ 极限满足该条件。

</div>

## 第三十二章

[返回第三十二章](32_three_medium_lifshitz_pressure_and_dielectric_ordering.md#习题)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

令界面两侧的导数权重为 $w_3,w_j$。连续条件给
$$
 w_3\kappa_3(1-r)=w_j\kappa_j(1+r),
 \qquad
 r=\frac{w_3\kappa_3-w_j\kappa_j}{w_3\kappa_3+w_j\kappa_j}.
$$
TE 时 $w_j=w_3=1$，$e_j>e_3$ 和 $\xi_n>0$ 迫使 $\kappa_j>\kappa_3$，故 $r<0$。TM 时 $w_i=1/e_i$，分子同号于 $e_j\kappa_3-e_3\kappa_j$。把两个正数平方再比较，差为 $(e_j-e_3)[(e_j+e_3)k^2+e_je_3\xi_n^2]>0$，故 TM 反射为正。两偏振变号方向不同，不表示它们的往返贡献彼此抵消。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

两侧相对于中间介质的介电差是 $-1,+2$，所以在该非零频率下，TE 与 TM 的往返乘积都为负，(32.4) 两项皆为正压力。静态 TE 消失，而 TM 的界面系数分别是 $-1/5$ 和 $1/4$，往返乘积 $q_0=-1/20$。零频压力为 $-T\operatorname{Li}_3(-1/20)/(8\pi d^3)$，因 $\operatorname{Li}_3(-1/20)<0$，这仍是排斥项。若只是一个频率上的排序，不能推断其他频率的符号。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

$e_3(0)$ 有限时，零频下 $\kappa_3=k$；只有 TM 系数可非零。半权重项为
$$
 \mathcal F_0=\frac{T}{4\pi}\int_0^\infty
                      k\log(1-q_0e^{-2kd})\,dk.
$$
展开对数、用 $\int_0^\infty k e^{-2mkd}dk=1/(4m^2d^2)$，得到 $\mathcal F_0=-T\operatorname{Li}_3(q_0)/(16\pi d^2)$。对 $d$ 取负导数给 (32.5)。零热频率只关乎时间 Fourier 标签，并没有把两维板内波数固定成零；漏掉 $k\,dk$ 会改变幂次和系数。若把半权重误记为一，整个零频结果都恰多一倍。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

$e_1=e_2$ 给 $q_p=(r^p_{31})^2\ge0$，所以没有排斥；只要有一个参与频率上介质 $1$ 与介质 $3$ 的常数不等，至少 TM 有正往返系数，因而压力严格为负。若反而 $e_1=e_3$，左界面完全匹配，两个 $r_{31}$ 都为零，故整个相互作用项恒零，不论右界面如何。此零属于扣除两界面各自项和体积项后剩下的压力，不表示介质里不存在热背景压力。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

对 $n\ge1,\ \kappa_3 d\ge nL$，且 $|q|\le1$，所以
$$
 \left|\frac{q e^{-2\kappa_3 d}}{1-q e^{-2\kappa_3 d}}\right|
     \le (1-e^{-2})^{-1}e^{-2\kappa_3 d}.
$$
令 $k\,dk=\kappa_3\,d\kappa_3$，并将下限放宽至 $nL/d$，于是每项绝对值至多为常数乘
$$
 T\int_{nL/d}^\infty\kappa^2e^{-2d\kappa}\,d\kappa
 =\frac{T}{d^3} e^{-2nL}
       \left(\frac{(nL)^2}2+\frac{nL}2+\frac14\right).
$$
几何级数及其二阶矩给 $O(Td^{-3}(1+L^2)e^{-2L})$。若 $\operatorname{Li}_3(q_0)\ne0$，它乘 $Td^{-3}$ 的静态主项最终超过这一尾项；若 $q_0=0$，静态项确实为零，尾项只有大小上界而没有符号，须另看非零频率的排序。

</div>

## 第三十三章

[返回第三十三章](33_thermal_zero_mode_drude_plasma_and_penetration_limits.md#习题)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

$\xi^2\varepsilon_{\mathrm D}=\xi^2+\omega_p^2\xi/(\xi+\gamma)$。先取 $\xi\downarrow0$ 且 $\gamma>0$，再取 $\gamma\downarrow0$，结果为零；先取 $\gamma\downarrow0$ 且 $\xi>0$，再取 $\xi\downarrow0$，结果为 $\omega_p^2$。真空的 $\kappa$ 均趋于 $k>0$，金属的 $\kappa$ 分别趋向 $k$ 和 $\sqrt{k^2+\omega_p^2}$，因此 TE 分别为零和 (33.2) 的非零值。对 TM，将 (32.2) 的分子分母除以 $e_j\kappa_3$，$\kappa_j/(e_j\kappa_3)\to0$（两种模型里金属的介电常数趋于无穷，$\kappa_j$ 却有限），故两者均趋于 $1$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

令 $x=2kd$，则
$$
 -\frac{T}{2\pi}\int_0^\infty\frac{k^2\,dk}{e^{2kd}-1}
 =-\frac{T}{16\pi d^3}\sum_{m\ge1}\int_0^\infty x^2e^{-mx}\,dx
 =-\frac{T\zeta(3)}{8\pi d^3}.
$$
$L\gg1$ 使非零热频率有指数小尾部，而 $\alpha\gg1$ 使等离子体模型额外的 TE 零频项与这份 TM 相等到领先阶，Drude 没有此 TE 项。所以在两个条件下领先比为二。只知 $L\gg1$ 时，非零频率确实很小，但无法由此控制等离子体模型的 TE 零频大小；还要检查穿透深度 $1/\omega_p$ 相对于板距小不小。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

被积函数在 $\alpha\ge0$ 被 $\alpha=0$ 的函数压住，而后者近零像 $s/4$、远端是 $O(s^{-2})$，故可以在积分内取极限。令 $s=\sinh u$，使用 $\sinh^2u\cosh u=(\cosh3u-\cosh u)/4$，并展开 $1/(e^{4u}-1)=\sum_{m\ge1}e^{-4mu}$。逐项积用 $\int_0^\infty e^{-4mu}\cosh(bu)\,du=\tfrac12[(4m-b)^{-1}+(4m+b)^{-1}]$，前面的 $1/4$ 留下整体 $1/8$。两望远镜和分别是
$$
 \sum_{m\ge1}\left[\frac1{4m-3}-\frac1{4m+1}\right]=1,\qquad
 \sum_{m\ge1}\left[\frac1{4m+3}-\frac1{4m-1}\right]=-\frac13 .
$$
因此极限积分为 $(1-1/3)/8=1/12$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

对所有 $n\ge1$，令 $s_n=2\pi nT$。因 $\kappa\ge s_n$、$|q|\le1$，分式的绝对值受 $e^{-2d\kappa}/(1-e^{-2ds_1})$ 控制。径向积分用 $k\,dk=\kappa\,d\kappa$，给与 $\gamma$ 无关且对 $n$ 可求和的
$$
 \frac{CT}{1-e^{-2ds_1}}\,
 e^{-2ds_n}\left(\frac{s_n^2}{2d}+\frac{s_n}{2d^2}+\frac1{4d^3}\right).
$$
在固定 $T,d>0$，允许对各 $n\ge1$ 的极限求和；零频 TM 不变，唯有零频 TE 在正阻尼下始终为零。故少的是等离子体型的负压力 $P^{\mathrm{TE}}_{0,\mathrm P}$，结果 $P_{\mathrm D}$ 的极限比 $P_{\mathrm P}$ 大（吸引较弱）。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

以 $x=2kd$，压力是 $-T/(16\pi d^3)$ 乘
$$
 I(\alpha)=\int_0^\infty x^2 h(x+s_\alpha)\,dx,\qquad
 s_\alpha=4\operatorname{arsinh}(x/(2\alpha)).
$$
固定 $x>0$，$\alpha s_\alpha\to2x$，故 $\alpha[h(x+s_\alpha)-h(x)]\to2x h'(x)$。又 $0\le s_\alpha\le 2x/\alpha$，而 $|h'|$ 沿正轴递减，由中值定理得绝对值不超过 $2x|h'(x)|$。乘 $x^2$ 后，这在零端像 $O(x)$、高端指数衰减，故可支配。于是
$$
 \alpha(I(\alpha)-I(\infty))\to2\int_0^\infty x^3h'(x)\,dx
      =-6\int_0^\infty x^2 h(x)\,dx=-6I(\infty),
 \qquad I(\infty)=2\zeta(3).
$$
分部积分的边界项因近零 $x^3h(x)=O(x^2)$、无穷端指数衰减而为零。把理想压力中的 $d$ 换成 $d+2/\omega_p=d(1+2/\alpha)$，其幂律校正正好为 $(1+2/\alpha)^{-3}=1-6/\alpha+O(\alpha^{-2})$；这里只证明了首阶一致，而非在任意板距下完全等价。

</div>
