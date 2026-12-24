# 第二十五章　变宽薄域的截面变分上界与端点误差

上一章对矩形作 Fourier 展开，发现薄区域的扭转泛函主要由每个横向截面的抛物线积分决定，剩余两端损失是更小的四次尺度。若半宽随纵向位置发生变化，分离变量已经不再方便。但扭转泛函本身的变分表示使我们仍可以比较所有可行函数与截面最优函数，再用一个截断过的试函数控制误差。本章证明变宽薄域的三次主项，并精确说明端点宽度是否消失决定了不同的误差阶。

## 25.1 几何形状和截面的最优响应

固定 $L>0$，半宽轮廓 $h:[0,L]\to[0,\infty)$ 为 Lipschitz 函数，满足 $h(x)>0$ 对所有 $0<x<L$，允许端点非零或等于零。记 $H=\max_{[0,L]} h>0$。对小参数 $\varepsilon>0$，定义域

$$
\Omega_\varepsilon=\{(x,y):0<x<L,\ |y|<\varepsilon h(x)\}.
$$

每个截面半宽记为 $a(x)=\varepsilon h(x)$。本章仍用第八章的弱 Dirichlet Poisson 解与变分泛函

$$
\mathcal T(\Omega_\varepsilon)=\sup_{w\in H_0^1(\Omega_\varepsilon)}
\left(2\int_{\Omega_\varepsilon}w-\int_{\Omega_\varepsilon}|\nabla w|^2\right).
$$

即使端点有尖细的几何形状，也不需要解具有边界上的经典二阶导数：域有界，零边界 Sobolev 空间具有 Poincaré 不等式（可零延拓至有界矩形），Riesz 表示得唯一弱解，附加的域光滑性不是这个变分表述成立的前提。

固定 $x$，将纵向变化暂时忽略。横截面的最优一维函数为

$$
v_\varepsilon(x,y)=\frac{\varepsilon^2h(x)^2-y^2}{2}.
$$

它对 $y$ 满足 $-\partial_{yy}v_\varepsilon=1$，并在截面的两个端点取零值。对任意 $\varphi\in H_0^1(-a,a)$，由于 $v_y=-y$，一维弱方程及平方展开给

$$
2\int_{-a}^a\varphi\,dy-\int_{-a}^a|\varphi'|^2dy
=\frac23 a^3-\int_{-a}^a|\varphi'-\partial_y v_\varepsilon|^2dy .
$$

右侧第一项恰为横向截面最大响应，第二项记录任意候选函数偏离这一横向最优值的误差。

## 25.2 完整变分差值恒等式与上界

定义截面响应总和

$$
S_\varepsilon=\frac23\varepsilon^3\int_0^L h(x)^3dx.
$$

**定理 25.1（薄域的截面上界与差值分解）。** 对任意 $w\in H_0^1(\Omega_\varepsilon)$，

$$
\begin{aligned}
S_\varepsilon-
\left(2\int_{\Omega_\varepsilon}w-\int_{\Omega_\varepsilon}|\nabla w|^2\right)
=\int_{\Omega_\varepsilon}
\left(|\partial_y w-\partial_y v_\varepsilon|^2+
|\partial_x w|^2\right).
\end{aligned}
$$

特别地，

$$
0\le S_\varepsilon-\mathcal T(\Omega_\varepsilon)
=\inf_{w\in H_0^1(\Omega_\varepsilon)}
\int_{\Omega_\varepsilon}
\left(|\partial_y w-\partial_y v_\varepsilon|^2+
|\partial_x w|^2\right).
$$

**证明。** 先取 $w\in C_c^\infty(\Omega_\varepsilon)$，其在几乎每个截面上的限制均属于该截面的 $H_0^1$。应用上一节的一维恒等式并对 $x$ 积分，就得到总的横向差值。二维梯度能量还包含纵向贡献 $\int|\partial_xw|^2$，因此加上它恰得到所述恒等式。一般 $w\in H_0^1(\Omega_\varepsilon)$ 由定义可以用紧支光滑函数在 $H^1$ 中逼近。域有界且 $\partial_y v_\varepsilon=-y$ 有界，等式两侧的各积分在该逼近中均收敛，故恒等式成立。对全部候选函数取上确界或相应下确界，得到后一式和非负上界。$\square$

这不是仅凭直觉比较无限带：上界已经由每个截面的独立最大值严密得到，并且把整个误差分成横向偏离项与纵向梯度项。为证明该上界渐近可达，只需构造一份可行函数，让这两项的误差都比主项三次尺度小。

## 25.3 有端点厚度时：切掉两端的边界条带

假设 $0<\delta\le L/2$，使用一个在首尾宽度 $\delta$ 内线性变化、中间恒为一的截断函数

$$
\eta_\delta(x)=
\begin{cases}
x/\delta,&0\le x\le\delta,\\
1,&\delta\le x\le L-\delta,\\
(L-x)/\delta,&L-\delta\le x\le L.
\end{cases}
$$

令 $w=\eta_\delta(x)v_\varepsilon(x,y)$。它满足侧边的零值，也满足两端的零值。这个函数确属于 $H_0^1(\Omega_\varepsilon)$，即使端点轮廓尖细也成立。为了说明这一点，可先在距两端至少 $\xi>0$ 的区域截取 $w$；取附加的 Lipschitz 截断，在距端点 $2\xi$ 之外为一，在距端点 $\xi$ 以内为零，导数规模 $O(\xi^{-1})$。截取后的函数在侧边和所截区域的端边均为零迹；因 $h$ 在剩余闭区间正且 Lipschitz，截域是 Lipschitz 域，故它能够零延拓为 $H_0^1(\Omega_\varepsilon)$ 函数。固定 $\delta,\varepsilon$ 后，$w$ 及一阶导数有界，且 $w=O(x)$ 或 $O(L-x)$ 在端点附近。附加截断造成的额外导数至多为有界函数、支撑在长度 $O(\xi)$ 的条带，故截取函数在 $H^1$ 中收敛回 $w$。闭性说明所取试函数合法。

**定理 25.2（变宽薄域的定量端点界）。** 在上述假设下，对任意 $0<\delta\le L/2$，

$$
0\le S_\varepsilon-\mathcal T(\Omega_\varepsilon)
\le\frac49\varepsilon^3\delta H^3+
\frac{16}{15}\frac{\varepsilon^5 H^5}{\delta}
+4\varepsilon^5\int_0^L h(x)^3h'(x)^2\,dx.
$$

**证明。** 利用上面的可行试函数代入定理25.1。横向导数差为 $(\eta_\delta-1)\partial_y v_\varepsilon$，其平方积分是

$$
\frac23\varepsilon^3\int_0^L (1-\eta_\delta)^2 h(x)^3dx
\le\frac49\varepsilon^3\delta H^3,
$$

因为两个端点条带上的 $\int_0^L(1-\eta_\delta)^2dx=2\delta/3$。

纵向导数为 $\partial_x w=\eta_\delta'v_\varepsilon+\eta_\delta\varepsilon^2h h'$，以 $|u+v|^2\le2u^2+2v^2$ 分开两部分。对固定截面，令 $a=\varepsilon h(x)$，直接积分得

$$
\int_{-a}^a v_\varepsilon(x,y)^2dy
=\frac14\int_{-a}^a(a^2-y^2)^2dy=\frac4{15}a^5 .
$$

因此由 $\int_0^L|\eta_\delta'|^2dx=2/\delta$，

$$
2\int_{\Omega_\varepsilon}|\eta_\delta' v_\varepsilon|^2
\le \frac{16}{15}\frac{\varepsilon^5 H^5}{\delta}.
$$

第二部分利用 $0\le\eta_\delta\le1$ 和截面长 $2\varepsilon h(x)$，得到

$$
2\int_{\Omega_\varepsilon}\eta_\delta^2\varepsilon^4 h^2h'^2
\le4\varepsilon^5\int_0^L h^3h'^2\,dx.
$$

三个界相加即得。$\square$

对固定轮廓和固定 $L$，当 $\varepsilon\le L/2$ 时选择 $\delta=\varepsilon$（坐标采用同一无量纲尺度），前两项均为四次量级，末项为五次量级。于是

$$
\mathcal T(\Omega_\varepsilon)
=\frac23\varepsilon^3\int_0^L h^3\,dx+O(\varepsilon^4)
\quad(\varepsilon\downarrow0).
$$

这和上一章固定端点宽度的矩形四次亏损一致，却并未假定轮廓是常函数。上式的误差常数可以在所给 $L,H,\int h^3h'^2$ 控制下明确写出。

## 25.4 薄尖端可去掉端点条带

当 $h(0)=h(L)=0$ 时，不带截断的抛物线本身在两个尖端附近趋零。此时可以直接用它作整个域的试函数。

**定理 25.3（两端消失厚度的五次误差）。** 若 $h(0)=h(L)=0$，则

$$
0\le S_\varepsilon-\mathcal T(\Omega_\varepsilon)
\le 2\varepsilon^5\int_0^L h(x)^3h'(x)^2dx.
$$

**证明。** 首先验证 $v_\varepsilon\in H_0^1(\Omega_\varepsilon)$。它有界且一阶弱导数 $\partial_y v_\varepsilon=-y$、$\partial_x v_\varepsilon=\varepsilon^2 h h'$ 均平方可积。仍用上一节的端点截断 $\eta_\delta v_\varepsilon$，这些函数属于 $H_0^1$。因 $h$ Lipschitz 且在两端为零，设 Lipschitz 常数为 $C$，则在端点条带 $h\le C\delta$。于是额外导数的平方积分满足

$$
\int_{\Omega_\varepsilon}|\eta_\delta'v_\varepsilon|^2
=\frac4{15}\varepsilon^5\int_0^L|\eta_\delta'|^2 h^5dx
\le\frac8{15}\varepsilon^5 C^5\delta^4\to0 .
$$

此外 $(1-\eta_\delta)v_\varepsilon$ 与 $(1-\eta_\delta)\partial_x v_\varepsilon$、$(1-\eta_\delta)\partial_y v_\varepsilon$ 都在 $L^2$ 中趋零，因为其模由对应平方可积函数支配且支撑端点条带缩到零。故 $\eta_\delta v_\varepsilon\to v_\varepsilon$ 于 $H^1$，证明其在 $H_0^1$ 的闭包里。

现在把 $w=v_\varepsilon$ 代入定理25.1。横向误差完全等于零，剩下纵向贡献

$$
\int_{\Omega_\varepsilon}|\partial_xv_\varepsilon|^2
=\varepsilon^4\int_0^L h^2h'^2 (2\varepsilon h)\,dx
=2\varepsilon^5\int_0^L h^3h'^2\,dx.
$$

这就是更小的上界，无须两端截断导致的四次亏损。$\square$

此改进的条件是两端厚度真的消失，并非仅仅轮廓内部变化平缓。一般固定正宽度的端点必须强制试函数降至零，额外产生四次尺度；尖端消失时，横向抛物线自动完成这个零边界条件，所以可以精确分离出更小的纵向导数代价。定理给出误差的上界而非普遍的五次非零渐近系数；若要确定后一系数，还需控制最优解纵向误差与抛物线近似之间的差别。

## 25.5 与域面积尺度的关系

域面积为

$$
|\Omega_\varepsilon|=2\varepsilon\int_0^L h(x)dx ,
$$

而主泛函由 $\int h^3$ 决定。对于固定 $L$ 与固定 $\int h$，由 Jensen 不等式，

$$
\int_0^L h(x)^3dx\ge L\left(\frac1L\int_0^L h(x)dx\right)^3,
$$

等号当且仅当 $h$ 几乎处处常值（在连续轮廓下即处处常值）。因此在这一固定长轴、同平均薄宽的受限族内，常宽轮廓使薄域主响应最小；厚薄不均的其他轮廓可以使主响应更大。这个比较不与第八章等面积圆盘最大化矛盾，因为本章只考察随着 $\varepsilon\to0$ 而扁平的长薄族，且只在主阶意义下比较；圆盘并不是固定正长轴的同尺度薄域。它也不能直接将主阶不等式替换为对所有有限 $\varepsilon$ 的完整最优形状定理。

## 习题

<div data-mb-exercise="ch25-ex01">

对常宽轮廓 $h(x)=h_0>0$，取 $\varepsilon\le L/2$ 和 $\delta=\varepsilon$，写出定理25.2 的显式误差界，并与上一章矩形精确公式的四次亏损量级比较。

</div>

<div data-mb-exercise="ch25-ex02">

令 $L=1$、$h(x)=x(1-x)$。精确积分求 $S_\varepsilon$ 和定理25.3 的五次误差上界。

</div>

<div data-mb-exercise="ch25-ex03">

令 $L=1,h(x)=1+x$。计算薄域泛函的三次主项，并用定理25.2 给出 $\delta=\varepsilon$ 时显式的四、五次误差上界。

</div>

<div data-mb-exercise="ch25-ex04">

在 $[0,1]$ 上比较 $h_1(x)=1$ 与 $h_2(x)=1+\frac12\cos(2\pi x)$。核对两者域面积相同，计算各自薄域泛函的三次主项，并解释结论的适用范围。

</div>

<div data-mb-exercise="ch25-ex05">

令 $L=1,h(x)=\sin(\pi x)$。应用两端消失的误差界求 $\mathcal T(\Omega_\varepsilon)$ 的明确上下夹界。

</div>

[查看习题解答](SOLUTIONS.md#第二十五章)
