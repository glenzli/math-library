# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1。** 由式 (1.1)，当 $s\ne R$ 时，
$$
\frac{\Delta A}{\Delta V}
=\frac{4\pi(s^2-R^2)}{(4\pi/3)(s^3-R^3)}
=\frac{3(s+R)}{s^2+sR+R^2}.
$$
令 $s\to R$，右端趋于 $2/R$。

当 $s>R$ 时，在两个正体积 $V(R)$ 与 $V(s)$ 之间对面积函数 $A(V)$ 用中值定理。由式 (1.2)，面积函数在这个闭区间上连续、在内部可导，因此割线斜率等于某个内点的导数。该内点对应的半径 $r$ 满足 $R<r<s$，故由命题 1.2，
$$
\frac{2}{s}<\frac{\Delta A}{\Delta V}=\frac{2}{r}<\frac{2}{R}.
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2。** 由命题 1.4，
$$
p_{\mathrm{in},1}-p_{\mathrm{in},2}
=p_{\mathrm{out},1}-p_{\mathrm{out},2}
+2\gamma\left(\frac1{R_1}-\frac1{R_2}\right).
$$
因此小滴内压严格较低，当且仅当
$$
p_{\mathrm{out},2}-p_{\mathrm{out},1}>
2\gamma\left(\frac1{R_1}-\frac1{R_2}\right).
$$
记右侧为 $d$。因为 $R_1<R_2$ 且 $\gamma>0$，所以 $d>0$。任取正压强 $P$，令两滴的外压分别为 $P$ 和 $P+2d$，则外压差为 $2d>d$，而小滴内压恰比大滴低 $d$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3。** 由式 (1.1)，$V_1=4\pi R^3/3$，第 1 滴的初始表面能为 $E(V_1)=4\pi\gamma R^2$。记两滴的能量改变量为 $\Delta E_1,\Delta E_2$。依命题 1.2 的能量导数，在两个正的初始体积处分别展开：
$$
\begin{aligned}
\Delta E_1
&=-\frac{2\gamma}{R}\varepsilon V_1+o(|\varepsilon|),\\
\Delta E_2
&=\frac{2\gamma}{3R}\varepsilon V_1+o(|\varepsilon|).
\end{aligned}
$$
这里 $V_1$ 固定，所以关于 $h$ 的余项 $o(|h|)$ 换元后是 $o(|\varepsilon|)$。除以 $E(V_1)$，得到
$$
\begin{aligned}
\frac{\Delta E_1}{E(V_1)}&=-\frac23\varepsilon+o(|\varepsilon|),\\
\frac{\Delta E_2}{E(V_1)}&=\frac29\varepsilon+o(|\varepsilon|),\\
\frac{F(h)-F(0)}{E(V_1)}&=-\frac49\varepsilon+o(|\varepsilon|).
\end{aligned}
$$
对足够小的正 $\varepsilon$，第一式为负，第二式为正，而第三式为负。因此小滴省下的能量超过大滴增加的能量；两者之比在 $\varepsilon\downarrow0$ 时趋于 $3$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4。** 设初始半径为 $R$。由命题 1.7，
$$
L(h)=ah^2+o(h^2),\qquad a=\frac{\gamma}{2\pi R^4}>0.
$$
由式 (1.1)，$V=4\pi R^3/3$，而 $F(0)=2E(V)=8\pi\gamma R^2$。所以第一个极限为
$$
\frac{aV^2}{F(0)}
=\frac{\bigl(\gamma/(2\pi R^4)\bigr)(4\pi R^3/3)^2}{8\pi\gamma R^2}
=\frac19.
$$
对足够小的非零 $h$，$h$ 与 $2h$ 都是允许的交换量，且 $L(h)>0$。由于 $L(2h)/(2h)^2$ 和 $L(h)/h^2$ 都趋于 $a$，第二个极限为
$$
4\lim_{h\to0}\frac{L(2h)/(2h)^2}{L(h)/h^2}=4.
$$

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5。** 由式 (1.2)，总表面能是
$$
G(v)=\gamma c\bigl(v^{2/3}+(T-v)^{2/3}\bigr),
\qquad c=(36\pi)^{1/3}.
$$
这个表达式连续延伸到 $[0,T]$。在 $0<v<T$ 时求导：
$$
G'(v)=\frac{2\gamma c}{3}
\left(v^{-1/3}-(T-v)^{-1/3}\right).
$$
函数 $x\mapsto x^{-1/3}$ 在正半轴严格递减，所以 $v<T/2$ 时 $G'(v)>0$，$v>T/2$ 时 $G'(v)<0$。由中值定理，$G$ 在 $[0,T/2]$ 上严格递增，在 $[T/2,T]$ 上严格递减。即使比较区间含 $0$ 或 $T$，中值定理也只要求在区间内部可导，不要求在端点可导。

因此最大值只在 $v=T/2$ 处取得，为 $\gamma c\,2^{1/3}T^{2/3}$。两个端点都有 $G(0)=G(T)=\gamma cT^{2/3}$。每个内点的值都严格更大，而从内部趋近端点可任意逼近这个值，因此它是开区间上的下确界，但不在开区间内取得。加入端点后，最小值恰在 $v=0$ 和 $v=T$ 两处取得；两种情形都只剩一滴。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 按命题 2.4，$h(x)=H e^{-x/\ell_c}$。第一处测量值非零，所以 $H\ne 0$，可以将两个测量值相除：

$$
\frac{h(6\,\mathrm{mm})}{h(3\,\mathrm{mm})}
=e^{-3\,\mathrm{mm}/\ell_c}=\frac12.
$$

于是 $\ell_c=3\,\mathrm{mm}/\ln 2\approx 4.33\,\mathrm{mm}$。从墙到第一处测量点也恰好是 $3\,\mathrm{mm}$，所以 $h(3\,\mathrm{mm})=H/2$，即 $H=-0.40\,\mathrm{mm}$。墙边斜率为

$$
m=-\frac{H}{\ell_c}=\frac{0.40\ln 2}{3}\approx 0.092.
$$

斜率为正，与下陷的液面向远处水位回升一致。若第二次测得的是正数，两次测量值的比为负数，不可能等于正的指数因子。此时没有符合模型的解。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 由 2.3 节的接触角关系，$m=-\cot\theta$。代入命题 2.4 的斜率解，得到

$$
h(x)=\ell_c\cot\theta\,e^{-x/\ell_c},
\qquad
S=\ell_c^2\cot\theta=\frac{\gamma}{k}\cot\theta.
$$

所以 $\theta<\pi/2$ 时 $S>0$，相对平坦液面多出了一部分液体；$\theta>\pi/2$ 时 $S<0$；$\theta=\pi/2$ 时液面平坦，$S=0$。

另将式（2.2）在 $[0,R]$ 上积分，得到

$$
k\int_0^R h(x)\,dx=\gamma\bigl(h'(R)-h'(0)\bigr).
$$

由命题 2.4 的指数解，$h'(R)=m e^{-R/\ell_c}\to0$，且 $h$ 的积分收敛。因此令 $R\to\infty$，有 $kS=-\gamma m=\gamma\cot\theta$，与上面一致。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 记 $\ell_c=\sqrt{\gamma/k}$，并写 $\sinh t=(e^t-e^{-t})/2$。所求函数是

$$
h_L(x)=H\frac{\sinh((L-x)/\ell_c)}{\sinh(L/\ell_c)}.
$$

分母因 $L/\ell_c>0$ 而为正。代入 $x=0,L$，得到两个指定的高度；分子对 $x$ 求两次导数等于自身除以 $\ell_c^2$，所以方程也成立。

若有两个解，它们的差满足同一方程，且在两个端点为零。命题 2.4 证明中求通解的步骤没有用到远场条件，在有限区间仍给出差的形式 $A e^{x/\ell_c}+B e^{-x/\ell_c}$。左端为零给出 $B=-A$，右端为零给出 $A(e^{L/\ell_c}-e^{-L/\ell_c})=0$。括号严格为正，故 $A=B=0$，解唯一。

将解改写为

$$
h_L(x)=H e^{-x/\ell_c}
\frac{1-e^{-2(L-x)/\ell_c}}{1-e^{-2L/\ell_c}}.
$$

当 $0<x<L$ 时，最后的分式严格介于 $0$ 与 $1$ 之间，所以 $H>0$ 时有 $0<h_L(x)<H e^{-x/\ell_c}$。固定 $x\ge0$ 后，随着 $L\to\infty$，分子和分母都趋于 $1$，故 $h_L(x)\to H e^{-x/\ell_c}$。这个极限对任意实数 $H$ 都成立。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 先在有限区间 $[0,R]$ 上展开平方。用 $k=\gamma/\ell_c^2$ 和 $(h^2)'=2hh'$，得到

$$
\frac{\gamma}{2}\int_0^R\left(h'+\frac{h}{\ell_c}\right)^2dx
=\frac12\int_0^R\bigl(\gamma(h')^2+kh^2\bigr)\,dx
+\frac{\gamma}{2\ell_c}\bigl(h(R)^2-H^2\bigr).
$$

由定义 2.1，右侧的积分项趋于有限的 $\mathcal E[h]$。由远场条件，$h(R)^2\to0$。取极限并移项，就得到题中的恒等式。

因此 $\gamma H^2/(2\ell_c)$ 是能量的下界。要取到下界，连续的平方项必须处处为零；否则它在某个小区间上为正，积分就严格大于零。于是 $h'+h/\ell_c=0$，即 $(e^{x/\ell_c}h)'=0$。再用 $h(0)=H$，得 $h(x)=H e^{-x/\ell_c}$。该函数远处趋于零，能量有限，且平方项确实为零，所以它唯一地取到最小能量 $\gamma H^2/(2\ell_c)$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 对任意合格的 $h$，先记 $H=h(0)$。按练习 2.4 的恒等式，在墙高 $H$ 上配方：

$$
\begin{aligned}
\mathcal E[h]-\sigma H
={}&\frac{\gamma}{2}\int_0^\infty\left(h'+\frac{h}{\ell_c}\right)^2dx\\
&+\frac{\gamma}{2\ell_c}
\left(H-\frac{\sigma\ell_c}{\gamma}\right)^2
-\frac{\sigma^2\ell_c}{2\gamma}.
\end{aligned}
$$

前两项均非负。第二项为零要求 $H=\sigma\ell_c/\gamma$；对这个 $H$，按练习 2.4，第一项为零的唯一函数是

$$
h(x)=\frac{\sigma\ell_c}{\gamma}e^{-x/\ell_c}.
$$

它满足远场条件且能量有限，故同时实现两个等号，是唯一的极小者。它的墙边斜率为 $-\sigma/\gamma$，全段斜率的绝对值不超过 $|\sigma|/\gamma$，并在墙边取到这个值。因此，小斜率近似要求 $|\sigma|/\gamma$ 远小于 $1$。特别地，$\sigma=0$ 时墙面能没有偏好，极小者就是平坦液面。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 当 $|\varepsilon|<1$ 时，分子为正，半径是 $L$ 周期的光滑函数。由 $\langle\cos(kz)\rangle=0$、$\langle\cos^2(kz)\rangle=1/2$，
$$
\left\langle\left(\frac{r_\varepsilon}{R}\right)^2\right\rangle
=\frac{1+\varepsilon^2/2}{1+\varepsilon^2/2}=1.
$$
按 (3.1)，这是精确保体积。展开分母的倒数，得到
$$
\frac{r_\varepsilon}{R}-1
=\varepsilon\cos(kz)-\frac{\varepsilon^2}{4}+O(|\varepsilon|^3).
$$
余项对 $z$ 一致，其对 $z$ 的一阶导数也是 $O(|\varepsilon|^3)$，因为 $z$ 只出现在固定波数的余弦中。于是命题 3.2 中的 $X=\varepsilon^2/2+O(|\varepsilon|^3)$，$D=\varepsilon^2 R^2k^2/2+O(|\varepsilon|^3)$，且 $\delta=O(|\varepsilon|)$。由 (3.3)，所求二次系数为 $(R^2k^2-1)/4$。

对同一个非零 $\varepsilon$，这里 $r_\varepsilon/R$ 的余弦系数是 $\varepsilon/\sqrt{1+\varepsilon^2/2}$，而 (3.2) 中的系数是 $\varepsilon$，所以半径函数不同。令 $\alpha=\varepsilon/\sqrt{1+\varepsilon^2/2}$，则
$$
r_\varepsilon/R=\sqrt{1-\alpha^2/2}+\alpha\cos(kz),
$$
恰好是 (3.2) 中以 $\alpha$ 为参数的半径。反过来，用 $\varepsilon=\alpha/\sqrt{1-\alpha^2/2}$ 可在零附近换回去。因此两种参数化在圆柱附近经过同一组形状。由于 $\alpha/\varepsilon\to1$，两种参数化的一阶方向相同，二次能量系数也相同。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 令 $x=2\pi z/L$。在一个周期内，$\cos x\cos 3x$ 和 $\sin x\sin 3x$ 的平均都为零：积化和差后只有非零整数频率的余弦。各正弦、余弦的平方平均都是 $1/2$。因此 $f$ 为零平均，并且
$$
\langle f^2\rangle=\frac{1+b^2}{2},
\qquad
R^2\langle(f')^2\rangle=\frac{1+9b^2}{8},
$$
其中求导时用了 $2\pi R/L=1/2$。命题 3.2 的 (3.4) 给出二次系数
$$
\frac12Q[f]=\frac{-3+5b^2}{16}.
$$
它在 $|b|<\sqrt{3/5}$ 时为负，在 $|b|>\sqrt{3/5}$ 时为正，在 $|b|=\sqrt{3/5}$ 时为零。前两种情况下，对固定的 $b$ 和充分小的非零振幅，实际能量变化也分别为负和正。等号处二阶计算不判定实际变化的符号。

这个扰动始终含有波长为 $4\pi R$ 的长波，但例如 $b=1$ 时，短波的斜率代价足以使能量上升。所以含有长波并不保证整个扰动降能。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 若 $r$ 是 $P$ 周期的，则长度 $L=2P$ 上的体积和侧面积分别是长度 $P$ 上对应量的两倍。于是体积约束要求每个短单元恰有体积 $\pi R^2P$。又因 $P<2\pi R$，定理 3.5 第一条适用于短单元：每个充分接近圆柱但不同于圆柱的允许形状，在一个短单元内严格增能。乘以二，整个长单元也严格增能。这里重复一个单元并不改变 $\delta$ 的值。

解除 $P$ 周期限制后，在 (3.2) 中取
$$
r_\varepsilon(z)=R\left(\sqrt{1-\varepsilon^2/2}
+\varepsilon\cos(2\pi z/L)\right).
$$
它正且精确保体积，只要 $|\varepsilon|$ 足够小。对 $\varepsilon\ne 0$，平移 $P$ 会使余弦变号，所以这不是原先受限的形状。此时 $2\pi R/L=3/4$，命题 3.3 给出二次系数 $((3/4)^2-1)/4=-7/64$，故充分小的非零振幅可以降能，并且 $\delta\to0$。两个结论不矛盾：解除限制后才允许跨越两个短单元的波长。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 记 $C=\cos x$、$S=\sin x$、$C_2=\cos 2x$、$S_2=\sin 2x$，平均仍记为 $\langle\cdot\rangle_x$。两个余弦的平均与乘积平均都为零，各自的平方平均为 $1/2$。因此
$$
\left\langle(r_\varepsilon/R)^2\right\rangle_x
=c_\varepsilon^2+\varepsilon^2/2+b^2\varepsilon^4/2=1.
$$
当 $\varepsilon\to0$ 时，$r_\varepsilon/R$ 一致趋于 $1$，故根号有定义，半径为正，(3.1) 确认其精确保体积。

由定义 3.1 的面积公式，$E[r_\varepsilon]/E_0$ 是 $(r_\varepsilon/R)\sqrt{1+(r_\varepsilon')^2}$ 的平均。因为 $x=z/R$，有 $r_\varepsilon'=-\varepsilon S-2b\varepsilon^2 S_2$。对固定 $b$，在 $x$ 上一致地展开得到
$$
\begin{aligned}
c_\varepsilon
&=1-\frac{\varepsilon^2}{4}
-\left(\frac{b^2}{4}+\frac1{32}\right)\varepsilon^4+O(\varepsilon^6),\\
\sqrt{1+(r_\varepsilon')^2}
&=1+\frac{\varepsilon^2}{2}S^2+2b\varepsilon^3 SS_2
+\varepsilon^4\left(2b^2S_2^2-\frac18 S^4\right)+O(|\varepsilon|^5).
\end{aligned}
$$
将第二式乘以 $c_\varepsilon+\varepsilon C+b\varepsilon^2 C_2$。一次项平均为零；二次项的平均是 $-1/4+\langle S^2\rangle_x/2=0$。三次项是 $2bSS_2+CS^2/2$，两项在平移 $\pi$ 后均变号，平均为零。四次项的平均为
$$
C(b)=-\frac{b^2}{4}-\frac1{32}
+2b^2\langle S_2^2\rangle_x-\frac18\langle S^4\rangle_x
+2b\langle CSS_2\rangle_x+\frac b2\langle C_2S^2\rangle_x
-\frac18\langle S^2\rangle_x .
$$
由 $S_2=2SC$、$S^2=(1-C_2)/2$，有 $\langle CSS_2\rangle_x=1/4$、$\langle C_2S^2\rangle_x=-1/4$。又有 $\langle S^4\rangle_x=3/8$ 和 $\langle S_2^2\rangle_x=\langle S^2\rangle_x=1/2$，故
$$
C(b)=\frac{3b^2}{4}+\frac{3b}{8}-\frac{9}{64}
=\frac{3}{64}(4b-1)(4b+3).
$$
它在 $-3/4<b<1/4$ 时为负，在 $b<-3/4$ 或 $b>1/4$ 时为正，两个端点处为零。所有这些路径的相对半径都有同一个一阶方向 $\cos x$。例如 $b=0$ 时是例题 3.6 的降能路径，而 $b=1$ 时，充分小的非零振幅使能量上升。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 因 $F'(a)=-\kappa a$，两条演化律分别为 $\dot a=m\kappa a$ 和 $\dot a=m\kappa a^3$。在 $[a_0,a_1]$ 上，两者都使 $a$ 严格增大，而 $F'(a)<0$，故 $\frac{d}{dt}F(a(t))=F'(a)\dot a<0$。

分离变量，从 $a_0$ 积分到 $a_1$，得到两次首次到达的用时
$$
T_1=\frac{1}{m\kappa}\int_{a_0}^{a_1}\frac{da}{a}
=\frac{1}{m\kappa}\log\frac{a_1}{a_0},
\qquad
T_2=\frac{1}{m\kappa}\int_{a_0}^{a_1}\frac{da}{a^3}
=\frac{a_0^{-2}-a_1^{-2}}{2m\kappa}.
$$
当 $a_1$ 固定而 $a_0\to0^+$ 时，前者按 $\log(1/a_0)$ 增长，后者按 $a_0^{-2}$ 增长。同一个能量函数，甚至同一段单调降能的幅度区间，也可以对应不同量级的用时。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 由命题 4.3，令 $d=w/2$，则 $d=R\sin\theta$、$h=R(1-\cos\theta)$。因此
$$
d^2+h^2=2R^2(1-\cos\theta)=2Rh.
$$
由 $h>0$ 可解出
$$
R=\frac{d^2+h^2}{2h},\qquad
\beta=\cos\theta=1-\frac hR=\frac{d^2-h^2}{d^2+h^2},
\qquad d=\frac w2.
$$
接触角为钝角当且仅当 $\beta<0$，也就是 $h>w/2$。等号对应直角。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 变换行列式为 $1$，故面积不变。它可逆，保持固面直线、上半平面和端点顺序，并用正因子乘高度及其导数，因此保留简单性、正则性和端部横截条件。

设原弧的半径为 $R=\sqrt{A_0/f(\alpha)}$。由式 (4.4) 的参数化，变换后的弧长和宽度为
$$
L(t)=R\int_{-\alpha}^{\alpha}
\sqrt{e^{2t}\cos^2\varphi+e^{-2t}\sin^2\varphi}\,d\varphi,
\qquad w(t)=e^t\,2R\sin\alpha.
$$
在有限积分区间上，根号内的量在 $t=0$ 附近一致远离零，可在积分号内微分。于是
$$
L'(0)=R\int_{-\alpha}^{\alpha}(\cos^2\varphi-\sin^2\varphi)\,d\varphi
=R\sin(2\alpha).
$$
代入式 (4.1)，得
$$
E'(0)=2\gamma R\sin\alpha\,(\cos\alpha-\beta).
$$
若 $\cos\alpha>\beta$，取充分小的 $t<0$ 降能，截面变窄；若 $\cos\alpha<\beta$，取充分小的 $t>0$ 降能，截面变宽。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 一条容许圆弧必须是其圆周在固面上侧连接两交点的那一段。命题 4.3 的几何公式给出其宽度
$$
w(\theta)=2\sqrt{A_0}\frac{\sin\theta}{\sqrt{f(\theta)}},
\qquad 0<\theta<\pi.
$$
利用 $f'(\theta)=2\sin^2\theta$，得到
$$
w'(\theta)=2\sqrt{A_0}\,
\frac{\theta\cos\theta-\sin\theta}{f(\theta)^{3/2}}.
$$
分子中的 $\theta\cos\theta-\sin\theta$ 在 $\theta=0$ 为零，在 $(0,\pi)$ 的导数为 $-\theta\sin\theta<0$，故 $w'(\theta)<0$。由命题 4.8 证明中的两个极限，$w(\theta)$ 从 $+\infty$ 连续减到 $0$。于是给定的正宽度只对应一个角，面积确定半径，端点确定水平位置。

为比较弧长，暂取辅助材料参数 $\widehat\beta=\cos\theta\in(-1,1)$。命题 4.6 表明这条圆弧在面积 $A_0$ 下最小化 $L-\widehat\beta w$。固定端点的所有候选截面都有相同的 $w$，所以这也最小化了 $L$。命题 4.6 的等号条件只允许同一圆弧的平移，而端点已固定，故最短者唯一。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 在命题 4.2 的证明中限制 $V(0)=0$。修正面积的位移 $W$ 支撑在弧内，因而仍可使用。内部测试仍给出常曲率；式 (4.3) 的左端项不再受检验，但右端水平位移可以独立指定，所以 $\cos\theta_R=\beta$。若 $|\beta|\ge1$，这与 $\theta_R\in(0,\pi)$ 矛盾。

虽然没有独立的左端变分条件，常曲率仍通过几何约束决定了左角。由 $n'=\kappa T$，且两端高度相同，
$$
\cos\theta_R-\cos\theta_L
=n_y(L)-n_y(0)=\kappa\bigl(y(L)-y(0)\bigr)=0.
$$
故两角均为 $\arccos\beta$。当 $|\beta|<1$，命题 4.3 的圆弧可平移到左端的指定位置。它对两端自由的问题已是驻形，对左端固定的曲线族也就是驻形。反过来，任何固定左端的驻形都已满足命题 4.2 的全部条件，因此必为该圆弧；指定左端后不再有平移自由，故它唯一。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 由练习 4.3，每个 $w_j$ 都对应唯一的定面积圆弧角 $\alpha_j\in(0,\pi)$，且同宽圆弧的弧长不大于原弧长。因此若
$$
e_\beta(\alpha)=L(\alpha)-\beta w(\alpha)
$$
表示圆弧的能量除以 $\gamma$，就有 $E_j/\gamma\ge e_\beta(\alpha_j)$。

由 $L(\alpha)=2\sqrt{A_0}\,\alpha/\sqrt{f(\alpha)}$ 和 $f'(\alpha)=2\sin^2\alpha$，
$$
L'(\alpha)
=2\sqrt{A_0}\,\frac{\alpha\cos^2\alpha-\sin\alpha\cos\alpha}{f(\alpha)^{3/2}}
=\cos\alpha\, w'(\alpha).
$$
故 $e_\beta'(\alpha)=(\cos\alpha-\beta)w'(\alpha)$，其中 $w'(\alpha)<0$。

若 $\beta=-1$，则 $e_{-1}$ 严格递减，且由命题 4.8 证明中的极限，$e_{-1}(\alpha)\to2\sqrt{\pi A_0}$ 当 $\alpha\uparrow\pi$。若某个子列上 $w_j\ge\varepsilon>0$，令 $w(\alpha_\varepsilon)=\varepsilon$，则该子列上 $\alpha_j\le\alpha_\varepsilon$，从而
$$
E_j/\gamma\ge e_{-1}(\alpha_\varepsilon)>2\sqrt{\pi A_0}.
$$
这是一个固定的正能量差，与假设矛盾，故 $w_j\to0$。

若 $\beta=1$，则 $e_1$ 严格递增，且 $\alpha\downarrow0$ 时 $e_1(\alpha)\to0$。若某个子列上 $w_j\le M$，其中 $M>0$ 有限，令 $w(\alpha_M)=M$，则该子列上 $\alpha_j\ge\alpha_M$，从而 $E_j/\gamma\ge e_1(\alpha_M)>0$，同样矛盾。因此 $w_j\to+\infty$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 由命题 5.4，
$$
H_0=\frac{b\ell}{\gamma},
\qquad H_1=H_0e^{-d/\ell}.
$$
若 $H_0=0$，就必须有 $b=0$、$H_1=0$；反过来，两点都为零时，任意 $\kappa>0$ 配上 $b=0$ 都符合数据。

若 $H_0\ne0$，令 $r=H_1/H_0$。因为 $d>0$ 且 $\ell>0$，必要条件是 $0<r<1$，即两点同号，且远点的高度绝对值较小。满足这个条件时，唯一可能的参数是
$$
\ell=\frac{d}{-\log r},
\qquad
\kappa=\frac{\gamma}{\ell^2},
\qquad
b=\frac{\gamma H_0}{\ell}.
$$
这些参数满足 $\kappa>0$，代回指数解也确实给出两个测值，所以条件充分。小斜率检查用的是壁边最大坡度绝对值 $|H_0|/\ell$，而不只是 $|H_0|$ 小不小。

这一比例和第二章练习 2.1 一样先确定衰减长度。若未测 $\gamma$ 且两点不全为零，仍可由上式确定 $\ell$、$\kappa/\gamma=1/\ell^2$ 和 $b/\gamma=H_0/\ell$，却不能把三个系数的共同倍率分开：三个系数同乘任一正数，液面不变。若两点都为零，则只有 $b=0$ 可确定，$\gamma,\kappa$ 的正值及其比不受约束。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 命题 5.4 给出
$$
w(x)=h_{b+\delta}(x)-h_b(x)=\frac{\ell\delta}{\gamma}e^{-x/\ell},
\qquad w'=-w/\ell.
$$
在能量差公式中，$\gamma(w')^2=\kappa w^2$。积分得
$$
E_b[h_{b+\delta}]-E_b[h_b]
=\kappa\left(\frac{\ell\delta}{\gamma}\right)^2\frac{\ell}{2}
=\frac{\ell\delta^2}{2\gamma}.
$$
这里比较的两条曲线用的是同一份真实能量 $E_b$，而不是各用一套壁能。另一方面，第二章练习 2.5 在相同的 $\gamma,\kappa>0$ 下给出 $J(b)=-b^2\ell/(2\gamma)$；其要求的远处趋零由引理 5.3 自动满足。因此
$$
J'(b)=-b\ell/\gamma=-h_b(0).
$$
壁系数略微增大时，最小能量的一阶变化恰是当前负的壁边高度乘以系数变化；这与在一个固定壁面上改用错误曲线付出的二次代价不同。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 由命题 5.6，$-p_{\mathrm w}/\sqrt{1+p_{\mathrm w}^2}=\sigma$。平方求出大小，再根据原式取符号，得到 $p_{\mathrm w}=-\sigma/\sqrt{1-\sigma^2}$。命题 5.2 则给出 $p_{\mathrm q}=-\sigma$。将差值有理化：
$$
|p_{\mathrm w}-p_{\mathrm q}|
=|\sigma|\left(\frac{1}{\sqrt{1-\sigma^2}}-1\right)
=\frac{|\sigma|^3}
{\sqrt{1-\sigma^2}\bigl(1+\sqrt{1-\sigma^2}\bigr)}.
$$
当 $|\sigma|\le1/2$ 时，$\sqrt{1-\sigma^2}\ge\sqrt{3}/2>3/4$，所以分母大于 $(3/4)(1+3/4)>1$，所求上界成立。

要让二次模型给出坡度 $p_{\mathrm w}$，须取
$$
b=-\gamma p_{\mathrm w}
=\frac{\gamma\sigma}{\sqrt{1-\sigma^2}}.
$$
由于 $b_{\mathrm w}=\gamma\sigma$，两者仅在 $\sigma=0$ 时相等。匹配了一个壁边坡度，并不意味着二次模型用了真实的壁能系数。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 因为没有壁项，能量非负。对任意 $\varepsilon>0$，取
$$
h_\varepsilon(x)=
\begin{cases}
-\dfrac{s\varepsilon}{2}(1-x/\varepsilon)^2,&0\le x\le\varepsilon,\\
0,&x>\varepsilon.
\end{cases}
$$
在 $x=\varepsilon$ 处，两段的函数值和导数都接得上，所以 $h_\varepsilon\in\mathcal A$。第一段的导数是 $s(1-x/\varepsilon)$，故 $h_\varepsilon'(0)=s$，且坡度绝对值始终不超过 $|s|$。积分得到
$$
E_0[h_\varepsilon]
=\frac{\gamma s^2\varepsilon}{6}
+\frac{\kappa s^2\varepsilon^3}{40}
\longrightarrow0\qquad(\varepsilon\to0^+).
$$
因此下确界为零。由于 $\kappa>0$ 且准许曲线连续，能量为零只能发生在 $h$ 恒为零时。若 $s=0$，零曲线是唯一极小解；若 $s\ne0$，它不满足约束，下确界不能取到。这与通过壁项使 $s$ 成为自然边界坡度是两个不同的问题。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 在单层极限取 $\rho_-= \rho$、$\rho_+=0$、$\kappa=\rho g$，则
$$
\omega^2=(gk+(\gamma/\rho) k^3)\tanh(kd).
$$
由 $\tanh s=s-s^3/3+O(s^5)$（可将 $\sinh s$ 和 $\cosh s$ 的级数相除）得到
$$
\omega^2=gd\,k^2+\left(\frac{\gamma d}{\rho}-\frac{gd^3}{3}\right)k^4+O(k^6).
$$
长波时，重力项 $gk$ 比表面张力项 $(\gamma/\rho)k^3$ 少两个波数因子；两者再同乘来自有限水深的 $kd$，故 $k^2$ 主项只保留重力。有限深度与表面张力在 $k^4$ 项对频率平方的影响符号相反。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 两层深度相同，因此分母为 $(\rho_-+\rho_+)\coth(kd)$。所以
$$
\omega_{\mathrm{finite}}^2=\omega_{\mathrm{deep}}^2\,\tanh(kd),\qquad
\omega_{\mathrm{deep}}^2=\frac{\kappa k+\gamma k^3}{\rho_-+\rho_+}.
$$
当 $kd=\tfrac12\log3$，$\tanh(kd)=(3-1)/(3+1)=1/2$。故有限深度的频率平方是深层的 $1/2$，角频率是深层的 $1/\sqrt2$；不是将频率本身除以二。有限水深提高了此模式带动的模态惯性，而不改变同一界面振幅的势能。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 令 $\omega=\sqrt{K/m}$，简谐解为 $a(t)=a_0\cos(\omega t)$，$\dot a(t)=-a_0\omega\sin(\omega t)$。所以
$$
E_{\mathrm{potential}}(t)=\frac{Ka_0^2}{2}\cos^2(\omega t),
\qquad
E_{\mathrm{kinetic}}(t)=\frac{m a_0^2\omega^2}{2}\sin^2(\omega t)
=\frac{Ka_0^2}{2}\sin^2(\omega t).
$$
两者的和恒等于 $Ka_0^2/2$。一个整周期上 $\sin^2$ 和 $\cos^2$ 的平均值都为 $1/2$，两项的平均值均为 $Ka_0^2/4$。这只是给定振子在确定性轨迹上的时间平均，不是高度统计所需的 Gibbs 假设。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 相速度平方为 $c_p^2=(\kappa/k+\gamma k)/R$，由算术–几何平均不等式，
$$
c_p^2\ge\frac{2\sqrt{\kappa\gamma}}R ,
$$
等号当且仅当 $\kappa/k=\gamma k$，即 $k_c=\sqrt{\kappa/\gamma}$，故最小相速度是 $\sqrt{2\sqrt{\kappa\gamma}/R}$。$d(c_p^2)/dk=(\gamma-\kappa/k^2)/R$，所以 $c_p'<0$ 在 $k<k_c$，$c_p'>0$ 在 $k>k_c$。由 $\omega=k c_p$，有 $c_g=c_p+k c_p'$，故重力侧 $c_g<c_p$、毛细侧 $c_g>c_p$，等号只在 $k_c$。这不等同于声称群速度的最小值也在 $k_c$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 正波数为 $k_n=2\pi n/L$，$n=1,2,\ldots$。式（6.2）中 $m(k_n)>0$，所以指数增长恰在 $\kappa+\gamma k_n^2<0$ 时发生。令
$$
Q=\frac{L}{2\pi}\sqrt{\frac{-\kappa}{\gamma}} .
$$
增长的正波数对应 $1\le n<Q$，因此有 $\max(0,\lceil Q\rceil-1)$ 个；每个带一个实余弦和一个实正弦方向，实模式数是两倍。若 $Q$ 恰为正整数，$k_Q$ 的恢复系数为零，故 $a(t)=a(0)+t\dot a(0)$，可恒定或线性变化，不是指数增长或正频率振荡。其余更大的波数振荡。负波数在实解中是正波数的共轭，不能在两组实模式之外再计入一遍。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** $N=1$ 只留下 $(\pm1,0),(0,\pm1)$ 四个格点，刚度都是 $K_1=\kappa+\gamma(2\pi/L)^2$。因此
$$
C_1(\boldsymbol r)=\frac{2k_{\mathrm B}T}{L^2K_1}
  \left[\cos(2\pi r_1/L)+\cos(2\pi r_2/L)\right].
$$
$C_1(\boldsymbol 0)=4k_{\mathrm B}T/(L^2K_1)$，而 $C_1((L/2,0))=0$，因为两个方向的贡献一正一负。由式（7.1）高度差方差为 $8k_{\mathrm B}T/(L^2K_1)$，即单点方差的两倍。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 在一个水平周期方形上，非零模态的正弦和余弦的平方积分均为 $L^2/2$，交叉积分为零。因此 $\mathcal E=L^2K(b^2+c^2)/4$，各实振幅独立、方差为 $2k_{\mathrm B}T/(L^2K)$。复振幅 $a_{\boldsymbol n}=(b-ic)/2$，所以
$$
\mathbb E|a_{\boldsymbol n}|^2
=\tfrac14(\mathbb E b^2+\mathbb E c^2)=\frac{k_{\mathrm B}T}{L^2K},
$$
与式（7.1）一致。另添常数高度 $a_0\in\mathbb R$ 时，它与其余模式正交，只增添 $\kappa L^2 a_0^2/2$。$\kappa>0$ 时归一化得到均值零的 Gaussian，方差 $k_{\mathrm B}T/(\kappa L^2)$；$\kappa=0$ 时，所有 $a_0$ 权重相同，不能在整条实轴上归一化。固定体积时本来就不许这个自由度改变。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** Fourier 求导在每模态引入 $i\boldsymbol k_{\boldsymbol n}$，乘积取期望后仍只有正负波数的配对留下，故
$$
\mathbb E|\nabla\eta(\boldsymbol 0)|^2
 =\frac{k_{\mathrm B}T}{L^2}\sum_{\boldsymbol n\in S_N}
     \frac{|\boldsymbol k_{\boldsymbol n}|^2}
          {\kappa+\gamma|\boldsymbol k_{\boldsymbol n}|^2}.
$$
按命题 7.4 的波数网格取 Riemann 极限，等值于 $(k_{\mathrm B}T/(2\pi))\int_0^\Lambda k^3/(\kappa+\gamma k^2)\,dk$。若 $\kappa>0$，令 $v=k^2$ 积分，结果为
$$
\frac{k_{\mathrm B}T}{4\pi\gamma}
 \left[\Lambda^2-\frac{\kappa}{\gamma}
   \log\left(1+\frac{\gamma\Lambda^2}{\kappa}\right)\right].
$$
若 $\kappa=0$，除零波数外，每个谱项恒为 $1/\gamma$，或者直接积 $k/\gamma$，结果为 $(k_{\mathrm B}T/(4\pi\gamma))\Lambda^2$。因此坡度方差的高波数主阶是 $\Lambda^2$，比有重力时高度方差的 $\log\Lambda$ 对分辨率敏感得多。无重力的高度方差在固定 $\Lambda$ 的大面积极限已经受长波影响而发散，但坡度不受这个长波发散支配。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 把 $1-\cos u\le u^2/2$ 用在式（7.1），可得
$$
\mathbb E|\eta(\boldsymbol r)-\eta(\boldsymbol 0)|^2
\le\frac{k_{\mathrm B}T}{L^2}
\sum_{\boldsymbol n\in S_N}\frac{(\boldsymbol k_{\boldsymbol n}\cdot\boldsymbol r)^2}{K(|\boldsymbol k_{\boldsymbol n}|)}.
$$
混合项 $\sum k_1k_2/K$ 在反射一个坐标后变号，故为零；两对角和 $\sum k_1^2/K$ 与 $\sum k_2^2/K$ 由交换坐标相等，各等于 $\tfrac12\sum|\boldsymbol k|^2/K$。于是右侧等于 $|\boldsymbol r|^2\mathbb E|\nabla\eta(\boldsymbol 0)|^2/2$。固定 $N$ 时，逐项展开 $1-\cos u=u^2/2+O(u^4)$，只有有限项，故高度差方差等于该二次项加 $O(|\boldsymbol r|^4)$，所称主项成立。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 取 $\boldsymbol r=(L/2,0)$ 后 $\cos(\boldsymbol k_{\boldsymbol n}\cdot\boldsymbol r)=(-1)^{n_1}$。令 $S_{\mathrm{even}}(N)$、$S_{\mathrm{odd}}(N)$ 为半径 $N$ 中去掉原点的 $|\boldsymbol n|^{-2}$ 之和，按 $n_1$ 偶奇分开。协方差为
$$
C_N(\boldsymbol r)=\frac{k_{\mathrm B}T}{4\pi^2\gamma}
                (S_{\mathrm{even}}(N)-S_{\mathrm{odd}}(N)).
$$
平移 $\boldsymbol n\mapsto \boldsymbol n+(1,0)$ 将奇格点与偶格点配对。配对时单项的差至多是 $C|\boldsymbol n|^{-3}$（除去原点附近有限项），由定理 7.3 的环计数，这些差可绝对求和。平移后在截断圆盘边缘可能有漏配，但只发生在固定厚度圆环，那里有 $O(N)$ 项、每项 $O(N^{-2})$，合计趋零；原点只需固定漏掉一项。故差值趋于一个有限数，协方差有有限极限。

单点方差用的是两个和的**和**，由式（7.2）按 $(k_{\mathrm B}T/(2\pi\gamma))\log N$ 发散。因此高度差方差 $2(C_N(\boldsymbol 0)-C_N(\boldsymbol r))$ 也发散，主项为 $(k_{\mathrm B}T/(\pi\gamma))\log N$。在这个固定分隔的例子里，两点的高频协方差发生抵消，但测它们的高度差不能消掉两端各自的高频方差。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 令 $y=(x-x_0)/(\sqrt2\,\varepsilon)$，$q=\tanh y$。梯度能密度为 $\varepsilon |u'|^2/2=(1-q^2)^2/(4\varepsilon)$，与 $W(u)/\varepsilon$ 相同。又 $dx=\sqrt2\,\varepsilon\,dy$，$dq=(1-q^2)\,dy$，所以两笔能量分别为
$$
\frac{\sqrt2}{4}\int_{-1}^1(1-q^2)\,dq=\frac{\sqrt2}{3},
$$
总值 $2\sqrt2/3$。两个阈值在 $y=\pm\operatorname{arctanh}(4/5)=\pm\log 3$，对应的距离是 $2\sqrt2\,\varepsilon\log 3$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 配方的下界在 $[-L,L]$ 仍是 $\Phi(1)-\Phi(-1)=\sigma_0$。若取等，剖面不减，依次取遍 $[-1,1]$，并且几乎处处满足 $\varepsilon u'=(1-u^2)/\sqrt2$。从有限点 $x=-L$ 的初值 $u=-1$ 出发，唯一解却是常数 $-1$，不能在 $L$ 取到 $1$，故严格大于下界。

构造时取 $L>1$，在 $[-L+1,L-1]$ 用中心在零的双曲正切，其左右各接一段长为 $1$ 的线段到纯相。设右端落差 $d_L=1-\tanh((L-1)/(\sqrt2\,\varepsilon))$，则 $d_L\le 2e^{-\sqrt2(L-1)/\varepsilon}$。右线段上 $|u'|=d_L$ 且 $W(u)\le(1-u)^2\le d_L^2$，所以尾段能量至多为 $(\varepsilon/2+\varepsilon^{-1})d_L^2$，左边由对称性相同。两笔尾段能量都趋零，中央能量单调趋向完整剖面的 $\sigma_0$，故构造达到所需极限。接缝连续且分段光滑，满足 $H^1$ 的可行性。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 对每一对相邻采样点，在 $[x_{j-1},x_j]$ 上把能量密度下界换成 $|(\Phi(u))'|$。积分不小于 $|\Phi(u(x_j))-\Phi(u(x_{j-1}))|=\sigma_0$，不分从哪一相走到哪一相。共有 $N$ 个相邻区间，故总能量至少为 $N\sigma_0$。若 $N$ 为正偶数，两端确实同相，但只看整段的带符号原函数差会漏掉中间的往返；每次穿越都有正的能量支出。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 对常数 $m$，能量的二阶导数为
$$
\left.\frac{d^2}{d\eta^2} E_\varepsilon(m+\eta v)\right|_0
=\int_0^L \left(\varepsilon|v'|^2+\frac{3m^2-1}{\varepsilon}v^2\right)\,dx.
$$
在给定周期盒中，$\cos x$ 与 $\sin x$ 的平方积分均为 $\pi$，所以结果是 $\pi(\varepsilon-\varepsilon^{-1})$，恰在 $0<\varepsilon<1$ 时为负。$\int_0^{2\pi}\cos x\,dx=0$，整个扰动路径都保持平均值，而不仅仅是保持到一阶。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 若 $u$ 是固定平均值的驻点，则 $\int_0^L\mu v\,dx=0$ 对所有光滑零平均 $v$ 成立。取 $v=\mu-\bar\mu$ 得 $\int_0^L(\mu-\bar\mu)^2\,dx=0$，故光滑的 $\mu$ 为常数。若 $\mu$ 是常数，任何零平均 $v$ 都使一阶导数为零，反向也成立。以 $u\equiv 1/2$ 为例，平均值为 $1/2$，而 $\mu=\varepsilon^{-1}((1/2)^3-1/2)=-3/(8\varepsilon)$；它在固定平均值的可行类中是驻点，但在无约束的可行类中不是。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 在 $u\equiv1/2$ 处，$\mu\equiv-3/(8\varepsilon)$。非约束下降给出初始速率 $u_t=3M_A/(8\varepsilon)>0$，每一点一起增加，平均也增加。投影规则因 $\mu-\bar\mu=0$ 而给出零，通量规则因 $\mu_{xx}=0$ 同样给出零。因此均匀函数 $u(t,x)\equiv1/2$ 是后两种方程的静止解。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 周期使 $k$ 为整数，而 $\lambda_C(k)=k^2(4-k^2/4)$。增长波数为 $\pm1,\pm2,\pm3$；边界的非零中性波数是 $\pm4$，更大的绝对值给负指数。三对增长模态的指数依次为 $15/4,12,63/4$，故盒中最快的是 $\pm3$。连续配方为 $\lambda_C=16-(k^2-8)^2/4$，顶点对应 $k^2=8$、最大值 $16$。没有整数的平方等于 $8$，所以盒中取不到该值。零波数因守恒不变，不计入非零中性波数。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 此时 $W''(1/2)=-1/4$，故 $\kappa=1/4$，增长存在恰当 $L>4\pi\varepsilon$。在给定的 $L=2\pi,\varepsilon=1/2$ 下刚好等于阈值，$k=\pm1$ 的指数为零，不增长也不衰减；任何其他非零整数 $k$ 有 $k^2>1$，指数为负。零模态单独守恒。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 写 $D=\varepsilon k^2+\varepsilon^{-1}W''(m)$。因非零周期正弦与余弦的平方积分都等于 $L/2$，$E_2=LDA^2/4$，而 $A'=-M_Ck^2DA$。微分得到
$$
\frac{dE_2}{dt}=-\frac{M_C L}{2}k^2D^2A^2.
$$
另一方面 $\mu_{\mathrm{lin}}=DA\cos(kx)$，故 $-M_C\int_0^L|\partial_x\mu_{\mathrm{lin}}|^2\,dx$ 恰为同一个值。若模态增长，则 $D<0$，$E_2$ 是相对常数态的负二次变差，振幅上升正使它进一步降低。这不与原能量非负矛盾，二次变差不是原能量的绝对值。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 对 $\kappa=-W''(m)>0$，非零模式的指数分别为
$$
\lambda_A(k)=M_A(\kappa/\varepsilon-\varepsilon k^2),\qquad
\lambda_C(k)=M_C k^2(\kappa/\varepsilon-\varepsilon k^2).
$$
若增大周期盒，使最小非零波数趋于零，则沿这些非零波数 $\lambda_A\to M_A\kappa/\varepsilon>0$，$\lambda_C\to0$。在任一固定盒上，投影规则对平均的导数严格为零，因为 $\int_0^L(\mu-\bar\mu)\,dx=0$。$k=0$ 并不服从这里的非零波数公式：它被投影掉了，不能用一系列非零模态的增长率极限替代。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** $\Phi(r)=(r-r^3/3+2/3)/\sqrt2$，故 $\Phi(0)=2/(3\sqrt2)=\sigma_0/2$。连续严格单调函数从紧区间双射到闭区间，其反函数连续。近 $r=1$ 有
$\Phi(1)-\Phi(r)\le\sqrt2\int_r^1(1-t)\,dt=(1-r)^2/\sqrt2$，所以 $\frac{|1-r|}{|\Phi(1)-\Phi(r)|}$ 无界；由对称性另一端也是如此，反函数不可能统一 Lipschitz。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** $|u-b|=||u|-1|$，且 $W(u)=(|u|-1)^2(|u|+1)^2/4\ge |u-b|^2/4$。积分再用 Cauchy–Schwarz，得到 $\|u-b\|_1\le\sqrt L\|u-b\|_2\le2\sqrt{L\varepsilon E_\varepsilon(u)}$。舍入在 $u=0$ 附近不连续；若 $u$ 在很短的小区间中以极小振幅反复穿过零，舍入会把每次穿越都变成完整跳跃。严谨地，固定 $\varepsilon>0$，在宽 $O(\varepsilon)$ 的一段连接 $1$ 到小振幅波列，在内部长度 $\varepsilon$ 上接 $M^{-1}\sin(2\pi Mx/\varepsilon)$（将 $x$ 平移为小段的局部坐标），再连回 $1$。波列的势能有界、梯度能也因振幅 $M^{-1}$ 抵掉频率 $M$ 而有界，但舍入跳跃数随 $M$ 增长；取 $\varepsilon<L/4$ 可把这些小段放进圆中。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 截断后的 $f=\Phi(T(u))$ 在高点至少为 $\Phi(1-\eta)$，在低点至多为 $\Phi(-1+\eta)$。每两相邻点之间的绝对导数积分至少为两值之差，最后一点到第一点也要走一段。故 $E_\varepsilon(u)\ge4[\Phi(1-\eta)-\Phi(-1+\eta)]$。随 $\eta\downarrow0$，单个括号趋于 $\sigma_0$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 正相总长度为 $1+(4-2)=3$，故平均为 $(3-3)/6=0$。在 $0,1,2,4$ 处都换相：$0$ 左侧要从靠近 $6$ 的负相读，右侧是正相。因而 $N=4$，命题 10.3 给出下界 $4\sigma_0=8\sqrt2/3$。第十一章的恢复构造还能使这个下界达到。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 令 $\Phi_\lambda(r)=\int_{-1}^r\sqrt{2\lambda W(t)}\,dt=\sqrt\lambda\Phi(r)$，则配方的首项就是 $|(\Phi_\lambda\circ T(u))'|$。截断估计仍成立，只把势能控制常数乘以 $1/\lambda$；严格单调与两纯相也不变。故每道极限界面的能量下界为 $\sqrt\lambda\sigma_0$，总下界 $\sqrt\lambda\sigma_0N(u)$。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 对共同中心作坐标零点，奇过渡和符号阶梯在 $[-w,w]$ 上积分都为零，故替换保持积分。上跳右移 $\delta$ 时，相比原上跳，原位置与新位置间长度 $\delta$ 的正相变为负相，总积分减少 $2\delta$；替换奇剖面前后结果完全相同。下跳向右则会增加 $2\delta$。平均值的改变还要除以 $L$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 梯度项积分为 $\varepsilon/d$；以 $r=x/d$ 换元，势能项为 $(d/\varepsilon)\int_{-1}^1(1-r^2)^2/4\,dr=4d/(15\varepsilon)$。两项相等时达最小，即 $d=\sqrt{15}\varepsilon/2$，能量为 $4/\sqrt{15}>\sigma_0$。线性斜率为常数，却不是第八章的取等方程 $\varepsilon u'=(1-u^2)/\sqrt2$，故不能达到精确界面能。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 正相长 $8(1+1/4)/2=5$，负相长 $3$。若两块正相是圆上分离的两个连通分量（两个间隔都具有正长度），每块正相贡献一次进入和一次离开，至少四跳。因此下极限至少 $4\sigma_0$，比全局最小的极限 $2\sigma_0$ 多至少 $2\sigma_0$。若一块的长度趋零，使极限只剩一块，此额外下界不再从极限形状推出。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 取常值 $u=m=\pm1$，梯度与势能均为零，故最小值为零。若另一个场也达零，则 $\int|u'|^2=0$，在连通圆上是常数，再由平均值必等于 $m$。式 (11.3) 明确要求两个相都占正长度，此处只有单相，无界面。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 第八章的一阶公式在常值场给常数化学势 $W'(m)/\varepsilon$，因而对所有零平均扰动的一阶变分为零。这个常值的能量为 $LW(m)/\varepsilon$，因 $|m|<1$ 而趋向无穷。任选正相长度 $L(1+m)/2$ 的两相弧，取定理 11.2 的精确保平均恢复序列，其能量趋向 $2\sigma_0$ 并保持有界。两者比较，充分小时常值场必不是全局最小元。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 若平移向量是 $p$，则 $\max_{x\in K+p} x\cdot n=\max_{x\in K}x\cdot n+p\cdot n$，且 $p\cdot n=p_1\cos\theta+p_2\sin\theta$。记这一项为 $\ell$；因 $\ell+\ell''=0$，对任意光滑周期 $k$ 有 $Q(\ell,k)=\tfrac12\int(\ell+\ell'')k=0$。面积 $Q(h,h)$ 和能量 $2Q(h,\gamma)$ 都不变。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** $\gamma+\gamma''=1-(k^2-1)\epsilon\cos(k\theta)$，故条件为 $|\epsilon|<(k^2-1)^{-1}$，并自动保证 $\gamma>0$。余弦在全周积分为零，所以普通周长为 $2\pi$。面积和各向异能量分别为
$$
|W_\gamma|=\pi\left(1-\frac{k^2-1}{2}\epsilon^2\right),\qquad
P_\gamma(W_\gamma)=2\pi\left(1-\frac{k^2-1}{2}\epsilon^2\right).
$$
第一式来自 $\tfrac12\int\gamma(\gamma+\gamma'')$，第二式是同一积分的两倍。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 令 $H=\gamma^2=c+d\cos 2\theta$，其中 $c=(a^2+b^2)/2$、$d=(a^2-b^2)/2$。求导得
$$
\gamma+\gamma''=\frac{H^2+HH''/2-(H')^2/4}{H^{3/2}}
=\frac{c^2-d^2}{\gamma^3}
=\frac{a^2b^2}{\gamma^3}>0 .
$$
椭圆是单位圆盘经 $(x,y)\mapsto(ax,by)$ 的像，所以面积 $|W_\gamma|=\pi ab$。由定理 12.2，缩放因子取 $\sqrt{S/(\pi ab)}$，最小界面能为 $2\sqrt{\pi ab S}$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 周长为 $2\pi m$，面积为 $\pi m^2+\tfrac12\int (g^2-(g')^2)$。因此所求等于 $2\pi\int((g')^2-g^2)$。由于 $g$ 无零频，Parseval 下每个第 $j$ 次谐波的权是 $j^2-1\ge0$；只有 $j=1$ 的权为零。所以亏量为零恰当 $h$ 为常数加一次谐波，这正是平移后的圆。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 旋转后的支撑函数为 $\gamma(\theta-\phi)$，故曲率半径为 $1-3\epsilon\cos(2(\theta-\phi))$。乘上仍固定的权 $\gamma(\theta)$ 积分，交叉余弦的积积分为 $\pi\cos2\phi$，得到
$$
P_\gamma(W_\gamma\text{ 旋转 }\phi)=2\pi-3\pi\epsilon^2\cos2\phi .
$$
面积保持不变，只有 $\cos2\phi=1$ 时等于未转动的最优能量；也就是 $\phi$ 为 $\pi$ 的整数倍。这说明旋转不总是自由度：只有保存能量权的旋转才能在本例给最优形状。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 写 $A_\gamma=Q(\gamma,\gamma)>0$。由 $Q(p,\gamma)=0$，路径的面积为 $s(\epsilon)^2A_\gamma+\epsilon^2Q(p,p)$。取
$$
s(\epsilon)=\sqrt{\sigma^2-\epsilon^2 Q(p,p)/A_\gamma}
$$
即可精确恢复面积 $\sigma^2 A_\gamma$；足够小的 $\epsilon$ 下仍有 $h_\epsilon+h_\epsilon''>0$。因 $s'(0)=0$，一阶方向确是 $p$，且能量为
$$
2s(\epsilon)A_\gamma=2\sigma A_\gamma-\frac{\epsilon^2}{\sigma}Q(p,p)+O(\epsilon^4).
$$
二阶导为 $-2Q(p,p)/\sigma$，与一般公式一致。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** $\Gamma=1-3\epsilon\cos 2\theta$，曲率半径为 $\rho=\sigma\Gamma$，故普通曲率 $\kappa=[\sigma(1-3\epsilon\cos2\theta)]^{-1}$。各向异曲率 $\Gamma\kappa$ 则恒等于 $1/\sigma$（即便 $\epsilon\ne0$），所以减去平均值后处处零速度。能量的局部代价是 $\Gamma$ 与普通曲率的乘积，不要求普通曲率恒定。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 两项都为零均值，分别为第 $2$ 与第 $1$ 次模式，线性解是
$$
p(t,\theta)=a e^{-3t/R^2}\cos2\theta+b\sin\theta .
$$
首项是一阶椭圆偏离，随时间衰退；次项恰是竖直平移对支撑函数的贡献，面积与形状不变，因此不受衰退。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 写 $G=\int_0^{2\pi}\Gamma\,d\theta>0$。在 $h_*=\sigma\gamma$ 处，$\kappa_\gamma=\Gamma/\rho$ 的变分为 $-(p+p'')/(\sigma^2\Gamma)$；而 $\overline\kappa_\gamma=G/\int\rho\,d\theta$ 的变分为 $-(\int p\,d\theta)/(\sigma^2 G)$。因此
$$
p_t=\frac{1}{\sigma^2}\left[
\frac{p+p''}{\Gamma}-\frac{\int p\,d\theta}{G}\right].
$$
乘 $\Gamma$ 后全周积分为零，所以保持面积切向条件。若右端为零，则 $p+p''=c\Gamma$，其中 $c=\int p/G$；故 $p=c\gamma+$ 一次谐波。再以 $Q(p,\gamma)=0$ 得 $cQ(\gamma,\gamma)=0$，所以 $c=0$。反过来一次谐波的均值和 $p+p''$ 都为零，因此确为零模。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 命题 13.1 给 $\dot{|K|}=-\int\kappa_\gamma\,ds=-\int_0^{2\pi}\Gamma\,d\theta=-\int_0^{2\pi}\gamma\,d\theta$，而 $\dot P_\gamma=-\int\kappa_\gamma^2\,ds$。取 $\gamma=1$、圆支撑 $h(t,\theta)=R(t)$，有 $\dot R=-1/R$，所以
$$
R(t)=\sqrt{R(0)^2-2t},\qquad 0\le t<R(0)^2/2.
$$
在消失时刻之后此式不再描述正曲率的光滑闭界面。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 解仍为 $c(r)=A+B/r$，两个端点给 $B=(c_{\rm surf}-c_L)/(1/R-1/L)=(c_{\rm surf}-c_L)RL/(L-R)$。因 $c_r(R)=-B/R^2$，总流入率为 $4\pi D RL(c_L-c_{\rm surf})/(L-R)$。$L\to\infty$ 时恢复 $4\pi DR(c_L-c_{\rm surf})$，与远场取 $c_\infty=c_L$ 一致。外壁只乘了正的有限距离因子 $L/(L-R)$，临界符号仍由 $c_L-c_{\rm surf}$ 决定。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 方程给 $R(t)^3=8-3t$，所以在 $t_*=8/3$ 达到零；半径到一时方程成 $1=8-3t$，故 $t=7/3$。体积与半径的三次方成正比，因此这时体积分数为 $1/8$，不能把半径减半理解为只失去一半体积。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** $R_c=2$，增长率 $F(R)=(R-2)/R^2$，在 $R=1,2,3$ 分别为 $-1,0,1/9$。第一颗有限时消失，第二颗保持半径二，第三颗增长且 $R(t)\sim\sqrt{2t}$。由 $F'(R)=R^{-2}-2(R-2)R^{-3}$，在 $R=2$ 的线性化系数是 $1/4$，所以略高于二会继续远离、略低于二也会向下远离。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 缩小过程中 $0<R\le R_0$，所以
$$
-3K\Gamma\le (R^3)'\le-3K(\Gamma-SR_0)<0.
$$
从零时间积分到消失即有
$$
\frac{R_0^3}{3K\Gamma}\le t_*\le\frac{R_0^3}{3K(\Gamma-SR_0)}.
$$
$S>0$ 时只要滴还存在，项 $3KSR$ 严格正，缩小比 $S=0$ 慢，因此下界不能当作精确消失时间。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 从增长律得时间为 $K^{-1}\int_{R_0}^{R_1}R^2/(SR-\Gamma)\,dR$。除法分解成 $R/S+\Gamma/S^2+\Gamma^2/[S^2(SR-\Gamma)]$。两端 $SR-\Gamma$ 均为正，故所求时间是
$$
\frac1K\left[
 \frac{R_1^2-R_0^2}{2S}+\frac{\Gamma(R_1-R_0)}{S^2}
 +\frac{\Gamma^2}{S^3}
       \log\frac{SR_1-\Gamma}{SR_0-\Gamma}
\right].
$$
其中大半径的主项与定理 14.2 的 $R(t)\sim\sqrt{2KSt}$ 一致。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 平均半径 $\bar R=3/2$，所以临界半径 $\Gamma/S=\bar R=3/2$。式 (15.1) 给 $\dot R_1=-K\Gamma/3$、$\dot R_2=K\Gamma/12$。验证 $V'=3[(1)^2(-K\Gamma/3)+(2)^2(K\Gamma/12)]=0$，而 $A'=2[-K\Gamma/3+2K\Gamma/12]=-K\Gamma/3$。较小滴流失的体积转移到大滴，面积和同时下降。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 第二滴的半径为 $R_*(1-\varepsilon+O(\varepsilon^2))$，所以两滴一阶扰动是 $+R_*\varepsilon,-R_*\varepsilon$，平均的一阶变化为零。由 (15.3)，两项各乘同一个正增长率 $K\Gamma/R_*^3$，故大小差 $\delta_1-\delta_2$ 满足 $\frac{d}{dt}(\delta_1-\delta_2)=(K\Gamma/R_*^3)(\delta_1-\delta_2)$。这是一阶结论，非线性下的总体积却由所选初值和模型精确守恒。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** $N=2,V=1^3+2^3=9$，$m_0=1,M_0-m_0=1$，所以 (15.4) 给 $t_*\le2\cdot9^{1/3}/(3K\Gamma)$。大滴一直增大，首先消失的只能是小滴；随后只剩一滴，体积有守恒，所以最终半径 $9^{1/3}$，面积量为 $9^{2/3}$。只剩一滴时该滴半径等于当前平均，式 (15.1) 再给增长率零。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 记 $m_i=R_i^3/V$，则 $m_i\ge0,\sum m_i=1$，而 $A/V^{2/3}=\sum m_i^{2/3}$。对 $m_i\in[0,1]$，$m_i^{2/3}\ge m_i$，只有零或一取等，故下界为一且只有单滴拥有全部体积时取等。由严格凹性与 Jensen，$\sum m_i^{2/3}\le N(1/N)^{2/3}=N^{1/3}$，当且仅当各体积相等时取等。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 最小滴最终消失，两个最大滴一直同大（交换标号不改解）且不会先消失，因为最大半径不减。删掉小滴，剩下两滴已经等大，按 (15.1) 立即驻定。总体积量为 $1+8+8=17$，每滴体积量为 $17/2$，半径都是 $(17/2)^{1/3}$。定理只在初始半径两两不同时保证最终只剩一滴；这里并列的较大滴正是排除该结论的原因。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**习题 16.1 解。** 写 $h=b\cos(q\cdot x)+c\sin(q\cdot x)$，则 $h_q=(b-ic)/2$、$p_q=p_0/2$。实振幅下能量为 $A D(q)(b^2+c^2)/4-Ap_0 b/2$，所以配方后 $b$ 的中心为 $p_0/D(q)$、$c$ 的中心为零；两部独立且方差均为 $2\Theta/[AD(q)]$。将二者方差相加再除以四，得 $\mathbb E|h_q-\mathbb Eh_q|^2=\Theta/[AD(q)]$，与复系数公式相同。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**习题 16.2 解。** 相交波数 $|q|=\sqrt{\sigma/B}$ 处，$B|q|^4=\sigma|q|^2$，真实刚度 $D=2\sigma|q|^2$。去掉弯曲会把分母减半；在同一非零外压系数下，响应模和热高度方差都预测为真实值的两倍。热高度的标准差则仅放大 $\sqrt2$，不要与方差的倍数混用。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**习题 16.3 解。** 四个最低波数是指标 $(1,0),(-1,0),(0,1),(0,-1)$，各向高度方差贡献 $\Theta L^2/[B(2\pi)^4]$，总为四倍此数。记无零格和为 $S=\sum_{n\ne0}|n|^{-4}$；定理 16.2 给它们在大盒子总均方高度中的占比趋于 $4/S$，严格小于一，因为还有许多正贡献。两个相反波数是同一个复幅及其共轭，故这里实际只有两个独立复幅，四份模式贡献来自把相关的共轭项配对进空间方差。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**习题 16.4 解。** 以 $u=k^2$ 代换，
$$
\frac{\Theta}{2\pi}\int_0^\Lambda\frac{k\,dk}{Bk^4+\gamma}
=\frac{\Theta}{4\pi\sqrt{B\gamma}}\arctan(\Lambda^2\sqrt{B/\gamma}).
$$
无限截止值由反正切的 $\pi/2$ 给出，等于 $\Theta/(8\sqrt{B\gamma})$。要得到它的一半，需反正切为 $\pi/4$，故 $\Lambda^2\sqrt{B/\gamma}=1$，即 $\Lambda=(\gamma/B)^{1/4}$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**习题 16.5 解。** 固定 $L$，对大 $|q|$ 有 $|q|^2/D(q)=1/(B|q|^2)+O(|q|^{-4})$。在新增的环 $R<|n|\le2R$ 上，$|n|^{-4}$ 误差和为 $O(R^{-2})$；而 $|n|^{-2}$ 格和为 $2\pi\log2+O(R^{-1})$。后一估计可在环内以单位格替换积分：梯度误差每点 $O(|n|^{-3})$、共 $O(R^2)$ 点；内外各一格厚的边界带也仅添 $O(R^{-1})$。乘上 $\Theta/[B(2\pi)^2]$，新增斜率方差趋于 $\Theta\log2/(2\pi B)$。高度项只为 $O(|q|^{-4})$，在同一新增环的总增量趋零。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**习题 17.1 解。** 纯弯曲 $D(q)=B|q|^4$，波数倍增使刚度乘十六，静态方差变成 $1/16$。时间相关尺度定义为 $1/r$；局部 $\mu_0$ 使 $r$ 同乘十六，故时间尺度为原来的 $1/16$。守恒迁移时 $\mu_0|q|^2$ 还乘四，时间尺度变原来的 $1/64$。后一种不是又改了一遍静态方差，而只改变到达平衡所需时间。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**习题 17.2 解。** 先由式（17.2）在零时差的值，用 $D(q)=\Theta/[A S(q)]$ 得刚度。阶跃的均值比例为 $1-e^{-rt}$，在半时为 $1/2$，故 $r=(\log2)/t_{1/2}$，再取 $\mu(q)=r/D(q)$。单独看 $S(q)$ 时，只知道刚度而不知道任何回复速率，不能将 $\mu$ 从方差里读出。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**习题 17.3 解。** 原曝光无量纲时间 $x=1$，所以 $\mathcal A(1)=2/e$；加倍后 $x=2$，所以 $\mathcal A(2)=(1+e^{-2})/2$。后者与前者比为 $(e+e^{-1})/4$，小于一。两份测量用的瞬时方差同为 $S(q)$，这个比只由窗口造成。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**习题 17.4 解。** 令 $t_1\in[0,\tau]$、$t_2\in[\tau+s,2\tau+s]$，所有配对都满足 $t_2\ge t_1$。因此复协方差是 $S\tau^{-2}\int_0^\tau e^{rt_1}dt_1\int_{\tau+s}^{2\tau+s}e^{-rt_2}dt_2$。分别积分，得到
$$
S\,e^{-rs}\left(\frac{1-e^{-r\tau}}{r\tau}\right)^2.
$$
窗口不交叠仍一般相关；当窗口很短时，括号趋一，剩下两窗口之间的普通指数相关。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**习题 17.5 解。** 瞬时谱 $S(q)=\Theta/(AB|q|^4)$。在给定曝光处若 $r\tau\gg1$，再乘的时间因子等价于 $2/(r\tau)$。局部回复的 $r=\mu_0 B|q|^4$，故已曝光谱按 $|q|^{-8}$；守恒迁移的 $r=\mu_0 B|q|^6$，故按 $|q|^{-10}$。两种情况静态能量相同，但已曝光斜率相差两个幂次，这部分来自迁移率，所以未知时间响应时不能把已曝光谱的高频幂直接当成刚度的幂。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**习题 18.1 解。** 新球半径为 $R_\varepsilon=R(1+\varepsilon c)>0$。两主曲率为 $1/R_\varepsilon$，面积为 $4\pi R_\varepsilon^2$，故
$$
E=\frac{\kappa}{2}\frac4{R_\varepsilon^2}\,4\pi R_\varepsilon^2
=8\pi\kappa .
$$
另一方面面积差精确为 $8\pi R^2 c\varepsilon+4\pi R^2c^2\varepsilon^2$。若自由改变半径但要支付 $\sigma A$，这项差通常非零；若体积固定则纯半径变化根本不是可行变形。这三种“没有代价”“有代价”“不允许”说的是不同模型。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**习题 18.2 解。** 单位球上 $\nabla u=a-(a\cdot n)n$。沿单位切向 $v$ 在环境空间求导，得到 $-(a\cdot v)n-u v$；再投影到切空间，法向项消失，所以 $\nabla_v\nabla u=-u v$，即 $\nabla^2u=-ug$。它的无迹部分为零，由 (18.2) 得 $\mathring S_\varepsilon=O(\varepsilon^2)$。代入 (18.1) 的平方，超额为 $O(\varepsilon^4)$，并不声称一定恰好四阶。整体平移速度为常向量 $Ra$，在半径 $R$ 的原球上的法向速度是 $R(a\cdot n)$，与径向变形的速度相同；平移的切向部分只改参数。实际平移路径与该径向图从二阶开始可不同。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**习题 18.3 解。** 对轴对称函数令 $z=n_3$，球面积分为 $2\pi\int_{-1}^1 dz$。因此
$$
\int_{S^2}P_2^2\,d\omega=\frac{2\pi}{4}\int_{-1}^1(9z^4-6z^2+1)\,dz=\frac{4\pi}5 .
$$
轴对称 Laplacian 为 $\frac{d}{dz}[(1-z^2)\frac{d}{dz}]$，代 $P_2' =3z$ 得 $\Delta P_2=3-9z^2=-6P_2$，故它全在 $\ell=2$ 模空间。式 (18.3) 的二次系数为 $\kappa(6)(6-2)(4\pi/5)/2=48\pi\kappa/5$。若误把 $P_2$ 视为单位归一，将漏掉 $4\pi/5$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**习题 18.4 解。** 两项分别有 $\lambda_2=6,\lambda_3=12$。它们在 $L^2$ 中正交，$\Delta$ 也使各项仍在各自空间，所以二次式没有 $ab$ 交叉项。二次系数为
$$
\frac\kappa2(24a^2+120b^2)=12\kappa a^2+60\kappa b^2.
$$
固定 $a^2+b^2=1$ 时此式等于 $12\kappa+48\kappa b^2$，最小在 $b=0,a=\pm1$；固定此两种方向的强度总和时，较短波的 $\ell=3$ 模更贵。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**习题 18.5 解。** 对 $\ell\ge2$，$\lambda_\ell\ge6$，于是 $\lambda_\ell-2\ge(2/3)\lambda_\ell$，且恰在 $\ell=2$ 取等。逐模代入二次系数，得
$$
\frac{\kappa}{2}\sum_{\ell,m}\lambda_\ell(\lambda_\ell-2)|u_{\ell m}|^2
\ge\frac{\kappa}{3}\sum_{\ell,m}\lambda_\ell^2 |u_{\ell m}|^2
=\frac{\kappa}{3}\|\Delta u\|_2^2 .
$$
任一非零的纯 $\ell=2$ 模使该界取等，故常数不能增大。排除 $\ell=1$ 很关键，否则该方向的左侧为零而 Laplacian 范数正。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**习题 19.1 解。** 归一化给 $\overline{u^2}=a^2/(4\pi)$。由 (19.1) 的立方平均，
$$
s_\varepsilon=1-\frac{a^2}{4\pi}\varepsilon^2+O(\varepsilon^3).
$$
用 $\lambda_2=6$，面积差为 $\tfrac12R^2(6-2)a^2\varepsilon^2+O(\varepsilon^3)=2R^2a^2\varepsilon^2+O(\varepsilon^3)$。张力部分的能量差因此是 $2\sigma R^2a^2\varepsilon^2+O(\varepsilon^3)$。若忘记体积缩放，面积公式的 $-\int u^2$ 会变成 $+\int u^2$，恰在这里多出 $2R^2a^2\varepsilon^2$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**习题 19.2 解。** 对 $\ell\ge2$，$\lambda_\ell-2$ 为正且 $\lambda_\ell$ 随 $\ell$ 递增，所以所有 $Q_\ell>0$ 等价于最小的括号 $6\kappa+\sigma R^2>0$。在等号处，$\ell=2$ 的 $2\ell+1=5$ 个实模同时系数为零，而 $\ell\ge3$ 的系数仍为正。负一点时 $\ell=2$ 已有负二次方向；恰在零处沿这些方向的下一笔能量来自高阶变形与约束项，二次理论没有给它的符号，因此不能据此决定非线性稳定性。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**习题 19.3 解。** 零张力给 $Q_2=24\kappa,\ Q_3=120\kappa$，故一个 $\ell=2$ 系数的方差相对于一个 $\ell=3$ 系数为 $5$ 倍。全阶贡献还要数实模的个数；两者分别有五和七个正交坐标，故比值改为 $5\cdot5/7=25/7$。同一个波数阶有多个互相独立的方向，因此“每个方向的方差”和“整阶的总均方”并不相同。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**习题 19.4 解。** 写 $H_n=\sum_{j=1}^n j^{-1}$。由逐项分解 $(2\ell+1)/(\ell(\ell+1))=1/\ell+1/(\ell+1)$，
$$
\mathbb E\,\Delta A^{(2)}
=\frac{k_{\mathrm B}TR^2}{2\kappa}
 \left(H_L+H_{L+1}-\frac52\right).
$$
括号中减去的是 $H_1+H_2=1+3/2$。两个调和数各有 $\log L$ 的首项，故总对数系数是 $k_{\mathrm B}TR^2/\kappa$，与通式一致。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**习题 19.5 解。** 令 $S_\ell(n)=\sum_{m=-\ell}^{\ell}Y_{\ell m}(n)^2$。给单位球作任一旋转，把这套基中的函数逐个与该旋转复合，得到同空间的另一套正交归一基；两个基的点值向量经正交矩阵相连，故平方和不变。旋转可把任意方向送到任意另一方向，所以 $S_\ell$ 是常数。积分后是 $2\ell+1$，又球面积为 $4\pi$，从而 $S_\ell=(2\ell+1)/(4\pi)$。独立零均值模相加时没有交叉方差，故
$$
\operatorname{Var}\left(\sum_{\ell=2}^L\sum_m w_{\ell m}Y_{\ell m}(n)\right)
=\frac{k_{\mathrm B}T}{4\pi}\sum_{\ell=2}^L\frac{2\ell+1}{Q_\ell},
$$
恰等于球面平均并与 $n$ 无关。若按实际有量纲径向高度来报，则还需乘 $R^2$。

</div>

## 第二十章

[返回第二十章](20_planar_diffusive_growth_and_capillary_cutoffs.md#习题)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 半空间速率为 $\sigma(q)=2q(3-q^2)$，故非零不稳定带为 $0<q<\sqrt3$，在截止波数恰为零。求导得 $\sigma'(q)=6-6q^2$，它在 $q=1$ 的两侧由正转负，所以最大增长率为 $\sigma(1)=4$。此处默认横向波数连续可选，周期约束下未必有 $q=1$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 新的平界面在 $h$，还是 $c(h)=c_*$，上端 $c(H)=c_*+GH$。调和解在一维必为直线，斜率为 $GH/(H-h)$，所以相对于以 $DG/\rho_*$ 移动的参考平面有
$$
\dot h=\frac D{\rho_*}\left(\frac{GH}{H-h}-G\right)
      =\frac{DGh}{\rho_*(H-h)}.
$$
零点附近为 $DGh/(\rho_*H)+O(h^2)$，正是 $\sigma_H(0)$。这个均匀模式之所以可以变化，是因为外库和参考平面保持间距，而不是实际平界面始终和外库保持同一个间距。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 背景斜率定为 $G$ 后，外端扰动满足 $\widehat w'(H)=0$。对于正波数，
$$
\widehat w(z)=\widehat w(0)\frac{\cosh(q(H-z))}{\cosh(qH)},\qquad
\widehat w'(0)=-q\tanh(qH)\widehat w(0).
$$
增长率因此是 $(D/\rho_*)q\tanh(qH)(G-\Gamma q^2)$。$q=0$ 的延拓是常数，斜率扰动为零，均匀移位保持不变；$q\downarrow0$ 时若 $G\ne0$，首项为 $(D/\rho_*)GHq^2$，若 $G=0$ 则首项为 $-(D/\rho_*)\Gamma Hq^4$。固定浓度库的非零常数阶长波驱动不能搬到固定通量库来。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 表示为 $e^{\mathrm inx}$ 时 $q=|n|$。$0<|n|<\sqrt5$ 给 $n=\pm1,\pm2$，对应增长率分别为 $4,2$，因此周期盒内最快是 $q=1$。连续模型的最优点为 $\sqrt{5/3}$，介于一和二；它无须也不能被当成这个盒的可用 Fourier 模式。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 用 $\cosh x=1+x^2/2+x^4/24+O(x^6)$ 与 $\sinh x/x=1+x^2/6+x^4/120+O(x^6)$ 相除，得 $x\coth x=1+x^2/3-x^4/45+O(x^6)$。于是
$$
F(x)=(3-x^2)x\coth x=3-\frac25x^4+O(x^6).
$$
二次项抵消，但由正文的单调性，任何正 $x$ 仍严格低于零点；此时的降低是四次起步，与 $\alpha<3$ 时严格负的二次项不同。

</div>

## 第二十一章

[返回第二十一章](21_two_sided_diffusion_and_interface_kinetics.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 通量差式给参考速度 $V_0=2\cdot3-1\cdot(-1)=7$。同厚度使两侧的延拓系数同为 $n(q)$，所以 $\sigma(q)=n(q)(5-3q^2)/(1+3\beta n(q))$。不稳定带为 $0<q<\sqrt{5/3}$，任意非负 $\beta$ 的分母都为正，只改变速率不会改变阈值。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 令 $D_s=D_++D_-$，半空间的非零波数有 $L(q)=D_s q$，故
$$
\sigma(q)=-\frac{\Gamma D_s q^3}{\rho_*+\beta D_s q}.
$$
若 $\beta>0$，交叉波数为 $q_\times=\rho_*/(\beta D_s)$。当 $q\ll q_\times$，常数项主导，$\sigma(q)\sim-\Gamma D_s q^3/\rho_*$；当 $q\gg q_\times$，线性项主导，$\sigma(q)\sim-\Gamma q^2/\beta$。没有 $\beta$ 时便没有这种交叉。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 两层取相同扩散系数 $D$ 和厚度 $H$，取任意 $g>0$。第一组 $G_+=G_-=g$；第二组 $G_+=G_-=-g$。两组平面速度同为零，而第一组的增长率符号同于 $g-\Gamma q^2$，故足够小的正波数不稳定。第二组符号同于 $-g-\Gamma q^2$，对每个正波数都负。若横向方向限定为固定周期，第一组还须取 $g$ 足够大，保证至少一个正波数落在不稳定带内。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 令 $\sigma_n=-\Gamma n^2/(\rho_*/L(n)+\beta)$。两个有符号 Fourier 模式同速，因此 $h(x,t)=Ae^{\sigma_nt}\cos(nx)$，且
$$
\mathcal E(t)=\frac{\pi\Gamma n^2 A^2}{2}e^{2\sigma_nt},\qquad
\frac{d\mathcal E}{dt}=\pi\Gamma n^2 A^2\sigma_n e^{2\sigma_nt}.
$$
用 $\int_0^{2\pi}|\partial_th|^2\,dx=\pi A^2\sigma_n^2e^{2\sigma_nt}$ 合并两个 Fourier 模式，则 (21.4) 右边是 $-(\rho_*/L(n)+\beta)\pi A^2\sigma_n^2e^{2\sigma_nt}$，由 $\sigma_n$ 定义与左边正好相等。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 零波数时两侧权重依次为 $1,1/2$，所以背景分子为 $1-3/4=1/4$，$L(0)=3/2$，故 $\sigma(0)=(1/4)/(1+3/2)=1/10>0$。短波时两侧权重均趋近 $q$，此时的有效背景梯度 $\bigl[D_+n_+G_++D_-n_-G_-\bigr]/L(q)$ 趋于 $(1-3/2)/2=-1/4$；曲率项还会额外稳定短波。普通平均只在这里的短波极限才是背景答案，给长波却连符号都算错。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 协方差为 $4I_3/3$，平方长度均值四、四阶径向矩 $(5\cdot16-8)/3=24$，平方长度方差 $24-4^2=8$。均方根长度为二，但由 Cauchy–Schwarz $\mathbb E S_4\le\sqrt{\mathbb E S_4^2}=2$，等号仅当 $S_4$ 几乎处处为常数。其平方长度方差八非零，故长度非恒定，严格不等；均方根不是平均长度。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 由 (22.5)，
$$
 \mathbb E S_2=\int_0^{2\ell}\frac{s^2}{2\ell^2}ds=\frac{4\ell}3,\qquad
 \mathbb E S_2^2=\int_0^{2\ell}\frac{s^3}{2\ell^2}ds=2\ell^2.
$$
$\Pr(S_2\ge\ell)=1-\ell^2/(4\ell^2)=3/4$。平方长度均值与一般公式完全一致。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 第一段密度积分为 $\int_0^\ell r^2/(2\ell^3)dr=1/6$。平方长度均值分段积分：
$$
 \int_0^\ell\frac{r^4}{2\ell^3}dr
  +\int_\ell^{3\ell}\frac{r^3(3\ell-r)}{4\ell^3}dr
   =\frac{\ell^2}{10}+\frac{29\ell^2}{10}=3\ell^2 .
$$
这与直接向量矩计算 (22.3) 相符。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 令 $W_N=S_N^2/(N\ell^2)$，则 $\mathbb EW_N=1$、$\mathbb E W_N^2=(5N^2-2N)/(3N^2)=5/3-2/(3N)$。极限向量有三个独立均值零、方差 $1/3$ 的 Gaussian 分量，每个平方均值 $1/3$、第四矩 $3(1/3)^2=1/3$。故长度平方均值一、二阶矩为 $3(1/3)+2\binom32(1/3)^2=5/3$。有限 $N$ 精确矩的极限与这两数一致；这里由独立计算矩得出，而非误用弱收敛自动推出任意高阶矩收敛。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 投影均匀于 $[-1,1]$，故第四矩为 $\frac12\int_{-1}^1t^4dt=1/5$，二阶矩 $1/3$、奇次矩为零。令对应坐标为 $V=\ell\sum_{i=1}^N T_i$，展开四次方：只有一个指标出现四次、或两个指标各出现两次的项有非零期望，因此
$$
 \mathbb E V^4=\ell^4\left(\frac N5+6\binom N2\frac19\right)
   =\ell^4\left(\frac N5+\frac{N(N-1)}3\right).
$$
方差为 $N\ell^2/3$，所以归一化第四矩为此式除以 $(N\ell^2/3)^2$，即 $3-6/(5N)\to3$。与标准 Gaussian 的第四矩吻合。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 用 $\log(1+y)=y-y^2/2+O(y^3)$，得 $G(x)=x^2/6+(1/120-1/72)x^4+O(x^6)=x^2/6-x^4/180+O(x^6)$。解析微分得 $m=x/3-x^3/45+O(x^5)$。设逆函数 $x=3m+c m^3+O(m^5)$，代回得三次系数 $c/3-27/45=0$，故 $c=9/5$。由 $I'(m)=x(m)$ 和 $I(0)=0$ 积分得 $I(m)=3m^2/2+9m^4/20+O(m^6)$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** $m=\coth1-1$，纵方差 $v=1-\sinh^{-2}1$，两横方差各 $m=\coth1-1$；三方向方差之和为 $v+2m=2\coth1-1-\sinh^{-2}1$。由 $\coth^2 1=1+\sinh^{-2}1$，$1-m^2=1-(\coth1-1)^2=2\coth1-\coth^2 1$，恰等于之前所得的值。也可由单位方向 $\|U\|^2=1$、均值 $me$ 的方差迹直接核对。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** $x=\beta F\ell=1$。令 $m_1=\coth1-1$、$v_1=1-\sinh^{-2}1$。由 (23.5) 和 (23.8)，平均纵向投影为 $N\ell m_1=10m_1$，纵方差 $N\ell^2 v_1=20v_1$，任一横坐标方差 $N\ell^2 m_1=20m_1$；均值对力的导数为 $\beta N\ell^2v_1=20v_1$。这些量是同一个恒定偏置系综的数学统计值，均值与涨落使用同一无量纲参数。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** $1-m=1/x-2/(e^{2x}-1)$。当 $m\uparrow1$，由严格单调对应知 $x\to\infty$，乘 $x$ 得 $x(1-m)=1-2x/(e^{2x}-1)\to1$，即逆函数所求渐近。又 $I=x(m-1)+\log(2x)-\log(1-e^{-2x})$，第一项趋 $-1$、末项趋零，而 $\log(2x)=\log(2/(1-m))+o(1)$，故 $I=\log(2/(1-m))-1+o(1)$。低力时逆力近似 $3m$ 是有限斜率的线性函数，接近 $m=1$ 则趋无穷，故不能在这一边界区继续使用低力近似。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** $G$ 偶，令 $x$ 换成 $-x$ 可得 $\sup_x(-xm-G(x))=\sup_x(xm-G(x))$，故 $I(-m)=I(m)$。对 $m>0$，其逆参数 $x(m)>0$，由 $I'(m)=x(m)$ 知严格增加。原无偏置投影平均的两种相反值 $m,-m$ 在 (23.11) 下指数代价均为 $I(m)$，没有偏向某个方向。零伸长时最优 $x(0)=0$，$G(0)=0$，故 $I(0)=0$；原均值就是零，落在固定小零中心窗口的概率趋一，符合零指数代价。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1 解。** 令 $k_1=2\pi/L$，则 $v=\cos(k_1x)$ 具有零平均，积分半角公式得 $\|v\|_2^2=L/2$。解 $-p_v''=v$ 的零平均函数为 $p_v=v/k_1^2$。因此
$$
 \|v\|_{-1}^2=\int_0^L p_v v\,dx=\frac{L}{2k_1^2}.
$$
故 $\|v\|_2^2=k_1^2\|v\|_{-1}^2$，最小非零波数模式正好达到所用 Fourier 不等式的等号。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2 解。** 利用 $\cos^3 x=(3\cos x+\cos3x)/4$，向 $V_1$ 正交投影后去掉第三次谐波，得到 $P_1(u^3)=(3a^3/4)\cos x$。又 $u_{xx}=-a\cos x$，所以
$$
 \dot a=M\left[(\varepsilon^{-1}-\varepsilon)a
          -\frac{3a^3}{4\varepsilon}\right].
$$
令右边为零，当 $0<\varepsilon<1$ 时，除 $a=0$ 外还有
$$
 a=\pm\sqrt{\frac43(1-\varepsilon^2)} .
$$
这两个非零振幅是该余弦有限模式空间中的驻点；并不意味着它们也是未截断双阱相场方程的精确驻剖面，因为完整立方项还产生第三次谐波。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3 解。** 若 $u(t)$ 有正周期 $T$，则 $u(T)=u(0)$、能量也相等。由 (24.3) 在一个周期积分，
$$
 0=E_\varepsilon(u(T))-E_\varepsilon(u(0))
 =-\frac1M\int_0^T\|\dot u(t)\|_{-1}^2dt .
$$
被积函数非负且连续，所以速度范数在整个区间均为零。由内积正定性 $\dot u(t)=0$，故 $u$ 恒定于某驻点；后续周期重复也没有任何运动。因此不存在非恒定周期轨道。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4 解。** $k_1=2\pi/L=2$。当 $\varepsilon=1$ 时，$\varepsilon^2k_1^2=4>1$，所以短盒强凸条件成立，并有
$$
 \kappa=k_1^2(\varepsilon k_1^2-\varepsilon^{-1})=4(4-1)=12.
$$
由于 $M=2$，(24.5) 给全局收缩界
$$
 \|u(t)-m\|_{-1}\le e^{-24t}\|u(0)-m\|_{-1}.
$$
这对任意有限模式、任意给定可行平均值的初态均成立。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5 解。** 令 $h(t)$ 为一系列互不相交的三角形尖峰之和：第 $n$ 个尖峰中心位于整数 $n\ge1$，高度一、半宽 $2^{-n-2}$，中间线性升降，尖峰之外取零。它连续且非负，每个尖峰的面积等于半宽，所以总积分为
$$
 \int_0^\infty h(t)dt=\sum_{n=1}^\infty 2^{-n-2}=\frac14<\infty .
$$
但 $h(n)=1$ 对每个 $n$ 成立，故不趋零。这些尖峰变得越来越窄，函数不是在整个半轴上一致连续。命题24.2 的 $h(t)=\|\dot u(t)\|_{-1}^2$ 由于有限维轨道有界、向量场及其导数有界而具有一致连续性；因此每次达到固定正高度时，必在一个统一长度区间保持一定正高度，不能像该反例一样把峰宽缩到零。结合可积性才可推出趋零。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1 解。** 由 $P_1(b^3\cos^3x)=(3b^3/4)\cos x$，且 $\partial_{xx}\cos x=-\cos x$，(25.1) 化为
$$
 \frac{b-a}{h}=-M\left[\varepsilon b+
             \varepsilon^{-1}(3b^3/4-a)\right].
$$
整理为
$$
 (1+hM\varepsilon)b+\frac{3hM}{4\varepsilon}b^3
 =(1+hM/\varepsilon)a .
$$
左侧对 $b$ 的导数恒为 $1+hM\varepsilon+9hMb^2/(4\varepsilon)>0$，且在 $b\to\pm\infty$ 时分别趋于正负无穷。因此对每个 $a$ 右侧实数都有唯一实根。这是定理25.1 在此单模式上的直接代数核对。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2 解。** 若有长度为 $p\ge1$ 的周期序列，$u^{j+p}=u^j$，则相应能量相同。沿这个周期对 (25.3) 求和并去掉其他非正项，有
$$
 0=E_\varepsilon(u^{j+p})-E_\varepsilon(u^j)
 \le-\frac1{Mh}\sum_{\ell=j}^{j+p-1}\|d^\ell\|_{-1}^2\le0.
$$
因此所有这些步差均为零，序列恒定。若某一步能量恰不变，则 (25.3) 立即给 $u^{j+1}=u^j$。将其代入 (25.1) 表明该状态是精确格式的不动点；由于每个旧状态的一步新状态唯一，后续从同一状态出发仍只能得到自己，故以后保持不变。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3 解。** 参数代入 (25.4) 得
$$
 g_1(k)=\frac{1+2k^2}{1+k^4/2}.
$$
$k=1$ 时为 $3/(3/2)=2>1$，是增长模态；$k=2$ 时为 $9/9=1$，是中性模态；$k=3$ 时为 $19/(83/2)=38/83<1$ 且为正，是衰减模态。其符号正好对应 $\varepsilon^2k^2-1=k^2/4-1$ 的负、零、正三种情况。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4 解。** 此时 $3m^2=1$，故对于非零波数恒有 $\varepsilon^2k^2+3m^2-1=\varepsilon^2k^2>0$。由命题25.3 所有非零模态均有 $0<g_h(k)<1$。令固定非零波数且 $h\to\infty$，从分式分子、分母各取线性于 $h$ 的首项，
$$
 \lim_{h\to\infty}g_h(k)
 =\frac{k^2/\varepsilon}{k^2(\varepsilon k^2+1/\varepsilon)}
 =\frac1{1+\varepsilon^2k^2}.
$$
它严格介于零和一之间。需要区别按单步衰减和按单位时间的速率：步长无限大时，这个单步因子的对数除以步长反而趋零。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5 解。** 连续指数由 (9.3) 为 $\lambda(k)=-k^2(k^2-1)=-4(4-1)=-12$，是严格稳定模态。显式 Euler 线性因子是 $1+h\lambda=1-3=-2$，其模为二，大于一，导致离散振幅交替符号地增长。凸分裂的因子则由 (25.4) 为
$$
 \frac{1+(1/4)4}{1+(1/4)4\cdot4}
 =\frac25 ,
$$
模小于一，保持衰减。显式 Euler 对负实指数的绝对稳定性要求 $|1+h\lambda|\le1$，即 $0\le h\le2/|lambda|$；本题步长 $1/4>2/12=1/6$，超过线性稳定区间。凸分裂没有这一符号失稳，但其大步长实际衰减率仍不必等于连续方程的精确速率。

</div>

## 第二十六章

[返回第二十六章习题](26_single_mode_phase_field_equilibria_and_critical_decay.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1 解。** $\delta=-3/4$，故 $a_*^2=-4\delta/3=1$，取正幅度为一。能量值 $-\delta^2/6=-3/32$。初值 $a_0=1/3$ 在这一平衡以下；由 (26.3) 的因子 $\delta+(3/4)a_0^2<0$，幅度先变大。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2 解。** 记 $X=(A,B)$，方程形如 $\dot X=c(t)X$，其中 $c(t)=-\kappa(\delta+3|X|^2/4)$。非零初值在有限时间不遇零，由 $\dot{|X|}=c(t)|X|$ 可得 $(X/|X|)'=0$。因此波峰位置保持初始相位。若将坐标原点平移，初始向量绕原点旋转、相位随之变，但同一幅度方程不变。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3 解。** 将 $y(0)=a_0^2$ 代入 (26.5)，到半幅需要 $y(t)/y(0)=1/4$。故 $1+\tfrac32\kappa a_0^2 t=4$，第一次到达的时刻为 $t=2/(\kappa a_0^2)$。若初始幅度已经减成 $a_0/2$，从该值再减半需要原等待时间的四倍；临界衰减不具有固定的半衰期。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4 解。** $z=1/y$ 满足 $z'=2\kappa\delta z+3\kappa/2$，定点 $z_*=-3/(4\delta)=1/y_*$。因此
$$
       y(t)=\frac{1}{z_*+(y(0)^{-1}-z_*)e^{2\kappa\delta t}} .
$$
若 $y(0)>y_*$，则 $1/y(0)<z_*$，分母单调从下方增到 $z_*$，所以 $y$ 从上方下降至 $y_*$。若初值为零，则不作倒数而直接得到恒零解。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5 解。** 梯度项不生成新模；$u^3-u$ 中唯一含第二余弦的项来自 $3m a^2\cos^2\theta$，其系数为 $3ma^2/2$。所以化学势的第二系数为 $3ma^2/(2\varepsilon)$；乘 $-M(2k)^2$ 得第二幅度的初始导数。当 $m\ne0$ 且 $a\ne0$，即使第二幅度暂为零也会产生。若 $m=0$，这一项没有，但不能用它排除三倍频，因为 $\cos^3\theta$ 还有 $\cos3\theta/4$。

</div>

## 第二十七章

[返回第二十七章习题](27_second_harmonic_relaxation_and_quartic_bifurcation.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1 解。** $\langle \cos2\theta\rangle=0$、$\langle\cos^22\theta\rangle=1/2$、$\langle\cos^32\theta\rangle=0$。将 $\cos^2\theta=(1+\cos2\theta)/2$ 代入，两所求值都是 $1/4$。第一个乘三次展开的 $3ma^2b$，成为 $3ma^2b/4$；第二个乘四次展开中除以四后的 $6a^2b^2/4$，成为 $3a^2b^2/8$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2 解。** $m=1/3$ 时 $q_0=2/3$，临界 $d_2=2$。故 $b=-a^2/4+O(a^4)$，并且
$$
 C_4(q_0)=3/32-1/(16\cdot2)=1/16.
$$
从 $a^2=-d_1/(8C_4(q_0))+O(d_1^2)$ 得 $a^2=-2d_1+O(d_1^2)$，在 $d_1<0$ 一侧。这是一个小振幅局部极小（略去平移）。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3 解。** 此时 $q_0=1/4$，$d_2=3/4$，临界 $C_4=3/32-9/(16\cdot4\cdot(3/4))=-3/32$。所以 $a^2=(4/3)d_1+O(d_1^2)$，在 $d_1>0$ 一侧。因两模的二次项 $d_1,d_2$ 都为正，均匀态是严格局部极小。非零小分支在第一幅度方向的约化曲率却为负，并结合第二模的正曲率成为鞍点。出现第二个驻点并不等于均匀态已失去线性稳定性。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4 解。** 当 $m=0$，(27.2) 因式为
$$
             b\,[d_2/2+3b^2/8+3a^2/4]=0 .
$$
括号严格正，因此 $b=0$ 精确成立。$c$ 也由同样的正因子为零。若保留三倍频，则 $a^3\cos^3\theta$ 含 $a^3\cos3\theta/4$，一般会驱动该模。第二模的消失来自偶次混合项缺失，不能禁止另一个允许的奇数谐波。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5 解。** $q_0=2/5$、$d_2=6/5$，记 $b_2=-3m/(2d_2)=-5m/4$。完成平方得
$$
      d_2b^2/4+3ma^2b/4
      =\frac{d_2}{4}(b-b_2a^2)^2-\frac{9m^2}{16d_2}a^4.
$$
平方项因 $b-b_2a^2=O(a^4)$ 而是 $O(a^8)$；$b^4$ 也从八次开始。四次项与 $3a^4/32$ 恰消，剩余六次项来自 $3a^2b^2/8$，系数为
$$
             \frac38b_2^2=\frac38\frac{25}{16}\frac15=\frac{15}{128}>0 .
$$
这是两模能量中在临界处的系数，不能未经计算就充当包含更多模态时的六次系数。

</div>


## 第二十八章习题解答

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

二维的角增量方差为 $2D_r(s-r)$，故对整数 $n$，条件特征函数 $\mathbb E[e^{in(\Theta_s-\Theta_r)}\mid\mathcal F_r]=e^{-n^2D_r(s-r)}$。方向的两个坐标由 $n=1$ 的正弦余弦给出，衰减率 $D_r=a$。二阶无迹张量为
$$
 U_sU_s^{\mathsf T}-I/2=\tfrac12
 \begin{pmatrix}\cos 2\Theta_s&\sin 2\Theta_s\\
 \sin 2\Theta_s&-\cos 2\Theta_s\end{pmatrix},
$$
故其率为 $4D_r=b$。二者正是 (28.4)。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

此时 $a=1$，(28.7) 给 $4-2(1-e^{-2})=2+2e^{-2}$。固定初始方向时均值向量是 $(1-e^{-2})u_0$，长度 $1-e^{-2}$。均匀初值给各坐标零均值，方差 $(2+2e^{-2})/3$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

在二重积分中将两个弧长变量除以 $S$ 得
$$
 \frac{\mathbb E|R_S|^2}{S^2}
 =\int_0^1\int_0^1 e^{-aS|v-r|}dr\,dv .
$$
对几乎所有 $(v,r)$ 都有 $|v-r|>0$，因 $a>0$，被积函数随 $S$ 严格减小，故积分严格减小。支配收敛给 $S\downarrow0$ 时积分趋于一，$S\to\infty$ 时除对角线零测集外被积函数趋零，积分趋零。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

记 $A=\mathbb E|R_S|^2$、$B=(1-e^{-aS})/a$。纵向 $u_0$ 的二阶未中心化矩为 $A/d+2J(1-1/d)/a$，减均值平方 $B^2$，得纵向方差 $A/d+2J(1-1/d)/a-B^2$。单位横向 $v\perp u_0$ 的均值为零，故其方差为 $A/d-2J/(ad)$。由于 $A/S\to2/a$ 且 $B,J$ 有界，两种方差除以 $S$ 都趋于 $2/(ad)$。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

由 (28.5)，平均内积为
$$
 \int_0^S\int_S^T e^{-a(v-r)}\,dv\,dr
 =\frac{(1-e^{-aS})(1-e^{-a(T-S)})}{a^2}>0\quad(S>0).
$$
在均匀初值下两个向量均值均为零，因此正的平均内积排除了独立性。对固定初值也可算各自均值：内积的均值乘积是 $e^{-aS}$ 乘同一正量，严格小于真实平均内积，因此亦不独立。

</div>

## 第二十九章习题解答

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

$d=3,D_r=1/2$ 给 $a=1,b=3,2D_r=1$，故
$$
 B'=1-B,\quad A'=2B,\quad C'=2B+A-3C,\quad
 F'=A+2C-F,\quad H'=4F.
$$
短链平方端距方差由 (29.5) 为 $2s^6/45+O(s^7)$。在该单位下由于 $a=1$，$s$ 的数值即持续长度单位的弧长。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

将 (29.8) 括号拆成常数 $1+2/d$ 与衰减的 $2(1-1/d)e^{-by}$。衰减部分绝对量由常数乘
$$
 s\int_0^\infty xe^{-ax}dx\int_0^\infty e^{-by}dy=O(s)
$$
上界。常数部分对 $y$ 积分为
$$
 4(1+2/d)\int_0^s x(s-x)^2 e^{-ax}dx.
$$
除以 $s^2$ 后，由支配收敛积分趋于 $\int_0^\infty xe^{-ax}dx=a^{-2}$，故 $H/s^2\to4(1+2/d)/a^2$。再除以 $(A/s)^2\to4/a^2$，得到 (29.6)。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

由 (28.4) 及 (29.10)，
$$
 \mathbb E\langle M\rangle_s=
 2D_r(1-1/d)s I
 -\frac{2D_r(1-e^{-bs})}{b}(u_0u_0^{\mathsf T}-I/d).
$$
第一项严格线性增长，第二项的矩阵范数始终不超过 $2D_r/b$ 乘固定的无迹张量范数，所以有界。仅有平均二次变差线性增长还不够用来直接证明鞅中心极限；本章通过二阶模的时间相关另外证明了依概率一致收敛。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

因 $\ell_p=1/a$，(29.9) 在 $t=1$ 时除以 $\sqrt{2/a}$ 即得 $N(0,I_3/3)$。所以平方长度依连续映射定理收敛于 $\chi_3^2/3$（三个独立标准正态平方和除以三），均值 $3/3=1$，方差 $6/9=2/3$。有限链归一化平方长度的均值、方差也分别趋此两数，由 $A/L$ 及 $H/L^2$ 的极限即可核对，不必只依分布收敛推矩收敛。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

记 $\sigma^2=2/(ad)$。路径的弱收敛给二时点连续评价的联合分布极限为中心 Gaussian，协方差块阵
$$
 \sigma^2\begin{pmatrix}t_1 I&t_1 I\\ t_1 I&t_2 I\end{pmatrix}.
$$
若也要求有限链的协方差矩阵收敛，可用第四矩界 $H(Lt)/L^2=O(1)$ 得各二阶乘积一致可积，再由联合分布收敛得出。由该块阵，极限中第一段位移 $Y_{t_1}$ 与第二段 $Y_{t_2}-Y_{t_1}$ 的交叉协方差为零，Gaussian 性使其独立。有限链的相邻段平均内积在练习28.5 中严格为正（至少在均匀初值下立即排除独立），除以 $L$ 后才趋零。

</div>


## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

质心为 $\bar r=vL/2$，故
$$
 R_g^2=\frac{|v|^2}{L}\int_0^L(s-L/2)^2ds
       =|v|^2L^2/12.
$$
另一式给 $|v|^2/(2L^2)$ 乘 $\int_0^L\int_0^L(s-v')^2\,ds\,dv'=L^4/6$，结果相同（这里 $v'$ 是积分变量）。平方端距为 $|v|^2L^2$，故直线的比例为 $1/12$，不同于 Gaussian 开链的期望比 $1/6$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

$\int_0^1\min(t,v)dv=t-t^2/2$，其对 $t$ 的积分为 $1/3$。将中心化项展开，得到
$$
 k_X(t,s)=\min(t,s)-t+t^2/2-s+s^2/2+1/3.
$$
对 $t$ 积分，第一项给 $s-s^2/2$，随后 $-t+t^2/2$ 积分为 $-1/3$，余项 $-s+s^2/2+1/3$，总和为零。这与每条中心化路径的均值恰为零一致。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

对角核 $k_X(t,t)=1/3-t+t^2$，积分为 $1/3-1/2+1/3=1/6$。乘坐标数 $d$ 及方差尺度 $qL$，得 $\mathbb E R_g^2=dqL/6$。在 $t=1/2$ 时核为 $1/3-1/2+1/4=1/12$，故一坐标的实际空间方差为 $qL/12$。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

令 $T_N=R_g^2-R_{g,N}^2\ge0$。由独立性，$\mathbb E T_N=(dqL/\pi^2)\sum_{n>N}n^{-2}\le dqL/(\pi^2N)$；$\operatorname{Var}T_N=(2d(qL)^2/\pi^4)\sum_{n>N}n^{-4}\le2d(qL)^2/(3\pi^4N^3)$。两界都由下降正函数的积分比较得到。舍弃的是非负的平方项，所以逐样本误差非负，且方差和均值分别以不同阶趋零。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

$d=3$ 给均值 $qL/2$，方差 $(qL)^2/15$，相对标准差为 $(qL/\sqrt{15})/(qL/2)=2/\sqrt{15}$。更强的是 (30.5) 中给出的 $R_g^2/(qL)$ 的整个分布只依赖 $d$、不依赖 $L$，且其方差为正，因此单靠增长 $L$ 不会使归一化形状统计集中为常数。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

由 $\operatorname{Var}(W(t)-W(s))=K_{\rm br}(t,t)+K_{\rm br}(s,s)-2K_{\rm br}(t,s)$，当 $t\ge s$ 时化为 $t-s-(t-s)^2$，对换 $s,t$ 亦然。因此所求总均方为 $dqL\,h(1-h)$、$h=|t-s|$。二次函数在 $h=1/2$ 时最大，值为 $dqL/4$；参数圆周上相隔半圈的两点具有最大的均方距离。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

由 Brownian 核积分减去 $tv$ 的积分，$\int_0^1 K_{\rm br}(t,v)dv=t(1-t)/2$，双积分为 $1/12$。所以
$$
 \begin{aligned}
 k_{\rm br,0}(t,s)
 &=\min(t,s)-ts-t(1-t)/2-s(1-s)/2+1/12\\
 &=1/12-|t-s|/2+|t-s|^2/2.
 \end{aligned}
$$
利用 $\min(t,s)=(t+s-|t-s|)/2$ 得后一式。令 $t=0$ 或 $1$，因 $h(1-h)$ 在 $h=s$、$h=1-s$ 的值相同，故两端核值相同。对角处 $h=0$，方差恒为 $1/12$（空间尺度下为 $qL/12$）。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

每个空间坐标有两个方差为 $(2\pi)^{-2}$ 的系数，而标准 Gaussian 平方均值为一。因此第一个频率对期望的贡献是 $2dqL/(4\pi^2)=dqL/(2\pi^2)$，除以总均值 $dqL/12$ 得 $6/\pi^2$。若只保留正弦或余弦一个相位，便会将这一对的期望减半；全部频率同样漏掉一个相位，则总期望也错误减半。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

中心化后 $r(Lt)-\bar r=(t-1/2)a+\sqrt{qL}\,X_{\rm br}(t)$。随机项中心，故平方展开中的交叉项期望为零；确定项积分为 $|a|^2\int_0^1(t-1/2)^2dt=|a|^2/12$，随机项贡献为 $dqL/12$。所以
$$
 \mathbb E R_g^2=(|a|^2+dqL)/12.
$$
平移不改变回转半径，但非零端点差造成的确定斜率不能由平移消掉。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

共同谱耦合中 $A-C=qL\sum_{i,k}(a_k-c_k)Z_{ik}^2$，均值由两个边缘均值相减为 $dqL/12$。方差为
$$
 2d(qL)^2\sum_{n\ge1}
 \left[\frac{1}{\pi^2(2n-1)^2}-\frac1{\pi^2(2n)^2}\right]^2.
$$
这个收敛正级数可进一步计算。记 $S=\sum_{n\ge1}[(2n-1)^{-2}-(2n)^{-2}]^2$。两个四次幂和相加为 $\pi^4/90$，交叉和使用恒等式
$$
 \frac1{(2n-1)^2(2n)^2}
  =\frac1{(2n-1)^2}+\frac1{(2n)^2}
   -2\left(\frac1{2n-1}-\frac1{2n}\right)
$$
逐项求和得 $\pi^2/6-2\log2$，所以
$S=\pi^4/90-\pi^2/3+4\log2$。
所求方差为 $2d(qL)^2 S/\pi^4$。它不是边缘方差之差，因为 $A,C$ 共用 Gaussian 平方，有 $\operatorname{Cov}(A,C)=2d(qL)^2\sum_k a_kc_k$；一般恒等式是 $\operatorname{Var}(A-C)=\operatorname{Var}A+\operatorname{Var}C-2\operatorname{Cov}(A,C)$。

</div>


## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

对 $d=3,Q=2$，开链 $(b,c)=(3/2,2)$，环链 $(b,c)=(3,1)$，二者均给 $a=3$，故由 (32.8)，所求对数率均为 $-9/4$。但 $\mathbb EA=dQ/6=1$、$\mathbb EC=dQ/12=1/2$，所以均值不同。主对数率相同并不表示整个分布相同。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

由引理32.1，
$$
 \frac{\sqrt{v_\lambda}}{m_\lambda}
 \sim \frac{\sqrt a/(2\lambda^{3/4})}
            {a/(2\sqrt\lambda)}
 =\frac1{\sqrt a\,\lambda^{1/4}}.
$$
分母均值本身趋零，但相对标准差也趋零，这保证 (32.7) 的概率集中结论。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

代入 $\lambda=k^2/\varepsilon^2$，由 (32.4) 得
$$
 \limsup_{\varepsilon\downarrow0}
 \varepsilon\log\mathbb P(X\le\varepsilon)
 \le k^2-ak
 =(k-a/2)^2-a^2/4 .
$$
由于 $a>0$，$k=a/2$ 是允许的正数，令平方项消失，得到最小上界 $-a^2/4$。该上界还必须与定理32.2的概率下界合用才能确定极限。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

一般地令 $\mu=\mathbb EX>0$，则 $Y=X/\mu$ 有
$$
 s\log\mathbb P(Y\le s)=
 \frac1\mu(\mu s)\log\mathbb P(X\le\mu s)
 \longrightarrow-\frac{d^2Q}{8\mu}.
$$
代入 $\mathbb EA=dQ/6$ 得 $-3d/4$，代入 $\mathbb EC=dQ/12$ 得 $-3d/2$。因两种尺度不同，归一化后的压缩率不再相同。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

置 $m=\nu/2>0$。由 $\chi_\nu^2$ 密度，经变量 $t=(\varepsilon/\gamma)u$ 的替换，
$$
 \mathbb P(X\le\varepsilon)
 =\frac{(\varepsilon/\gamma)^m}{2^m\Gamma(m)}
 \int_0^1 u^{m-1}e^{-\varepsilon u/(2\gamma)}du
 \sim\frac{\varepsilon^m}{(2\gamma)^m\Gamma(m+1)}.
$$
支配收敛合法，因为 $u^{m-1}$ 可积；积分极限 $1/m$ 并用 $\Gamma(m+1)=m\Gamma(m)$。于是 $\varepsilon\log\mathbb P(X\le\varepsilon)\to0$，单模式只能得到幂律衰减，与无穷模式的负小偏差常数有本质差别。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

将 $Y$ 换成截断 $Y_N=\gamma\sum_{n=2}^N W_n/n^2$（$N=1$ 时取零）。它仍有额外指数矩，且
$$
 \mathbb E e^{\rho Y_N}
 =\left(\frac{N+1}{2N}\right)^{-k}
 =\left(\frac{2N}{N+1}\right)^k.
$$
由 (33.6)，
$$
 \mathbb P(X_N>x)\sim
 \frac{\rho^{k-1}}{\Gamma(k)}
 \left(\frac{2N}{N+1}\right)^k
 x^{k-1}e^{-\rho x}.
$$
$N=1$ 时括号为一，正好是引理33.2；当 $N\to\infty$，此首常数趋向全模式首常数 (33.7)。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

当 $d=2,Q=1$，开链 $k=1,\rho=\pi^2/2$，环链 $k=2,\rho=2\pi^2$。代入 (33.7)，利用 $\Gamma(1)=\Gamma(2)=1$，有
$$
 \mathbb P(A>x)\sim2e^{-\pi^2x/2},
 \qquad
 \mathbb P(C>x)\sim8\pi^2 x e^{-2\pi^2 x}.
$$
环链的最大模式重数较高，使其多项式幂次为一，但指数衰减快四倍。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

写 $\mu_A=dQ/6,\mu_C=dQ/12$。一般地，若 $x^{-1}\log\mathbb P(X>x)\to-\rho$，则取阈值 $\mu x$ 给
$$
 \lim_{x\to\infty}\frac1x\log\mathbb P(X/\mu>x)
 =-\mu\rho .
$$
于是开链为 $-d\pi^2/12$，环链为 $-d\pi^2/6$，环链绝对值为开链的两倍，区别于未归一化情形的四倍。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

当 $x>y_0$ 时，$\mathbb P(G+y_0>x)=T_G(x-y_0)$。用 (33.4)，它与 $Dx^{k-1}e^{-\rho x}$ 的比值渐近为
$$
 ((x-y_0)/x)^{k-1}e^{\rho y_0}
 \longrightarrow e^{\rho y_0}.
$$
而 $\mathbb E e^{\rho Y}=e^{\rho y_0}$，与卷积定理一致。确定平移不是改变 Gamma 的指数衰减率，而是改变尾首常数。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

对 $0\le h<\rho$，因 $G,Y$ 独立，
$$
 \mathbb E e^{hX}=(1-h/\rho)^{-k}\mathbb E e^{hY}
 =\prod_{n\ge1}(1-h/(\rho n^2))^{-k}<\infty.
$$
若 $h\ge\rho$，$X\ge G$；积分 (33.2) 后，$\mathbb E e^{hG}$ 在 $h=\rho$ 时尾积分为正的 $t^{k-1}$，因 $k>0$ 发散，$h>\rho$ 更发散。故 $X$ 的非负有限指数矩区间恰是 $[0,\rho)$。

同理，引理33.1给 $Y$ 在 $[0,4\rho)$ 有限。其最大系数是 $\gamma/4$，所以 $Y\ge\gamma W_2/4$；该项具有形状 $k$、率 $4\rho$ 的 Gamma 密度，在 $h=4\rho$ 时积分已发散。因此 $Y$ 的区间恰为 $[0,4\rho)$。

</div>


## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

条件质心为 $\int_0^1 r_u(Lt)dt=u/2+\sqrt Q\int_0^1W(t)dt$，均值为 $u/2$，因为 bridge 中心。条件中心化路径为 $(t-1/2)u+\sqrt Q\,PW(t)$，均值路径恰为中心化直线 $(t-1/2)u$，其平方范数为 $|u|^2/12$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

代入 (34.9) 得条件均值 $(3\cdot2+6)/12=1$，方差

$$
 \frac{3\cdot4}{360}+\frac{2\cdot6}{180}
 =\frac1{30}+\frac1{15}=\frac1{10}.
$$

环链对应 $u=0$，均值 $1/2$、方差 $1/30$。给定的非零端点使均值成为环链的两倍、方差成为环链的三倍。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

因 $v=z/2$ 且 $z^2=2\lambda Q$，有 $v^2=\lambda Q/2$、$v^4=\lambda^2Q^2/4$。所以

$$
 \begin{aligned}
 \log\mathbb E e^{-\lambda G_u}
 &=-d\left(\frac{\lambda Q}{12}-\frac{\lambda^2 Q^2}{720}\right)
   -\frac{|u|^2}{2Q}
        \left(\frac{\lambda Q}{6}-\frac{\lambda^2Q^2}{180}\right)
          +O(\lambda^3)\\
 &=-\frac{dQ+|u|^2}{12}\lambda
   +\left(\frac{dQ^2}{720}+\frac{Q|u|^2}{360}\right)\lambda^2
          +O(\lambda^3).
 \end{aligned}
$$

一次系数为负均值，二次系数为方差的一半，恰为 (34.9)。前两矩有限，所以对零点的右导数可以由支配收敛解释。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

由于 (34.5) 每个模态贡献非负，在同一个实现上截掉高模态只能减小平方和。尾期望为

$$
 2dQ\sum_{n>N}\ell_n+|u|^2\sum_{n>N}b_n^2
 =\frac{dQ+|u|^2}{2\pi^2}\sum_{n>N}\frac1{n^2}
 \le\frac{dQ+|u|^2}{2\pi^2 N}.
$$

因此既得到确定的误差方向，也得到尾期望衰减率。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

由 $\operatorname{Var}(|E|^2)=2dQ^2$、$\operatorname{Var}(R_g^2)=dQ^2/45$ 和 (34.11)，

$$
 \operatorname{Corr}(|E|^2,R_g^2)
 =\frac{dQ^2/6}{\sqrt{(2dQ^2)(dQ^2/45)}}
 =\sqrt{\frac58}.
$$

在任意正 $Q$、正整数 $d$ 下该值相同，且严格小于一，符合条件方差严格正的结论。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

由 (35.2) 新旧方差比例为 $n^2\pi^2/(n^2\pi^2+z^2)$，取 $z=\pi$ 即 $n^2/(n^2+1)$，三个所求比例依次为 $1/2,4/5,25/26$。高频相对压缩较小。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

由定理35.2的证明，函数 $v(t)=\int_0^1 H_z(t,s)ds$ 满足 $-v''+z^2v=1$ 且两端导数零。常数函数 $1/z^2$ 满足同一方程和边界条件，由能量唯一性两者必相同。于是 (35.5) 的积分正为零，符合中心化路径对常数函数正交。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

$e_n(1)-e_n(0)=\sqrt2((-1)^n-1)$，平方为八（奇数）或零（偶数）。因此由独立模式或 (35.3)，端距方差为题中级数。第三十章的级数给

$$
 \begin{aligned}
 \sum_{n\text{ 奇}}\frac1{n^2\pi^2+z^2}
 &=\frac{\coth z-1/z}{2z}
   -\frac{\coth(z/2)-2/z}{4z}\\
 &=\frac{2\coth z-\coth(z/2)}{4z}
   =\frac{\tanh(z/2)}{4z}.
 \end{aligned}
$$

最后用双曲双角恒等式 $2\coth(2v)=\coth v+\tanh v$。乘 $8Q$ 得 $2Q\tanh(z/2)/z$，即 (35.6)。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

这里 $z=\sqrt{2\lambda Q}=2$，$v=1$。由 (35.7) $Z_\lambda=2/\sinh 2$，由 (35.6) 单坐标新方差为 $\tanh1$。两个坐标独立且为中心 Gaussian，所以平方端距均值 $2\tanh1$，方差 $4(\tanh1)^2$。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

若路径整体乘确定性常数 $c$，每个正交模式系数也乘 $c$，所有方差比例都必须为 $c^2$。然而由 (35.2)，前两个模式的比例分别为 $\pi^2/(\pi^2+z^2)$ 和 $4\pi^2/(4\pi^2+z^2)$；因 $z^2>0$，后者严格大于前者，无法同时等于同一常数。因此指数加权的路径分布不能用单一整体缩放得到。

</div>

## 第三十六章习题解答

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

由 $\mathbb E g_j^2=1$ 与非负和 Tonelli，
$$
 \mathbb E\|X\|^2=\sum_{j=1}^\infty 2^{-j}=1.
$$
故随机平方和几乎必然有限，规范基级数几乎必然在 $\ell^2$ 收敛，而期望尾平方和趋零给均方收敛。注意未加权的 $\sum g_j e_j$ 没有此平方可和保证。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$Ke_j=c_ja_je_j$，故 $\kappa_j=c_ja_j$（含零项），而 (36.6) 给 $C_te_j=c_j(1+2tc_ja_j)^{-1}e_j$。归一化常数是 $Z(t)=\prod_j(1+2tc_ja_j)^{-1/2}$。乘积收敛且严格正因为 $\sum_j c_ja_j\le M\operatorname{tr}C$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

$K$ 的唯一正特征值为三，$t=1/2$ 时 $1+2t\kappa=4$，所以 $Z=4^{-1/2}=1/2$，由 (36.7)–(36.8) 得新均值 $3/4$，方差 $2\cdot9/16=9/8$。也可直接记 $Q_A=\langle X,v\rangle^2$，该线性泛函重加权后为方差 $3/4$ 的中心 Gaussian，平方方差即为 $2(3/4)^2$。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

$K$ 的特征基上 $(1+2t\kappa_j)^{-1}$ 随 $t$ 非增，因此逆算子的二次型随 $t$ 非增；在两侧乘 $C^{1/2}$ 保持二次型序，得到所需结论。严格下降不一定：例如 $H=\mathbb R^2,C=I,A=\operatorname{diag}(1,0)$，则 $C_t=\operatorname{diag}((1+2t)^{-1},1)$；第二方向方差始终是一。一般只有 $C^{1/2}u$ 在 $K$ 的正特征空间上的投影非零时，方向 $u$ 的方差才严格下降。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

由 $0\le\log(1+2t/(j\pi)^2)\le2t/(j\pi)^2$ 且平方倒数和有限，$\log Z(t)$ 的绝对收敛成立。$t=0$ 时，(36.7) 给 $\sum_j(j\pi)^{-2}=1/6$；(36.8) 给 $2\sum_j(j\pi)^{-4}=2/90=1/45$。这些是原二次型的均值与方差。

</div>

## 第三十七章习题解答

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

$\Sigma=1+4=5$，$CU^*=(1,4)^T$。当 $2t=1$，$Z=(1+5)^{-1/2}=1/\sqrt6$，新协方差
$$
 \begin{pmatrix}1&0\\0&4\end{pmatrix}
 -\frac16\begin{pmatrix}1&4\\4&16\end{pmatrix}
 =\begin{pmatrix}5/6&-2/3\\-2/3&4/3\end{pmatrix}.
$$
首主子式为 $5/6>0$，全行列式为 $20/18-4/9=2/3>0$，故矩阵正定。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

$\Sigma=2,D=2+3=5$，故 $Z=\sqrt{3/5}\exp[-25/(2\cdot5)]=\sqrt{3/5}e^{-5/2}$。均值为 $2\cdot5/5=2$，方差为 $2-4/5=6/5$。该方差低于原方差二但仍严格正。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

均值为 $\Sigma(\Sigma+\epsilon I_m)^{-1}y$；协方差为
$$
 \Sigma-\Sigma(\Sigma+\epsilon I_m)^{-1}\Sigma
      =\epsilon\Sigma(\Sigma+\epsilon I_m)^{-1}.
$$
在正特征值 $\lambda$ 方向，均值乘子 $\lambda/(\lambda+\epsilon)\to1$，协方差特征值 $\epsilon\lambda/(\lambda+\epsilon)\to0$；零特征值方向两个乘子对所有 $\epsilon$ 都为零。因此均值趋于 $Py$、协方差趋于零，即观察量极限集中在支集上的正交投影目标。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

$C=I,\Sigma=2,L_0=(1/2,1/2)^T$。均值为 $(a/2,a/2)^T$，协方差
$$
 I-\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix}
 =\tfrac12\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$
沿 $(1,1)^T$ 方向方差为零（两者之和确定），沿单位向量 $(1,-1)^T/\sqrt2$ 方差仍是一。直接代入 (37.9) 亦得 $X_0=(a/2,a/2)^T+(X_1-X_2)(1,-1)^T/2$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

支集为 $\mathbb R(1,2)^T$，对 $y=(2,1)$ 的正交投影为 $Py=(4/5,8/5)^T$，故唯一可能的极限 $X=4/5$，其分布为该点的点质量。直接核对，
$$
 (X-2)^2+(2X-1)^2=5X^2-8X+5
                        =5(X-4/5)^2+9/5 .
$$
乘原标准 Gaussian 密度及权 $\exp(-[5(X-4/5)^2+9/5]/(2\epsilon))$，完成平方得均值 $4/(5+\epsilon)$、方差 $\epsilon/(5+\epsilon)$，分别趋于 $4/5$ 和零。因 $(2,1)$ 不属于支集，该极限实际满足 $UX=Py$ 而非 $UX=y$。

</div>
