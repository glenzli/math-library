# 第二十七章　给高度换一种权重，法向读数怎样变成任意分数阶

上一章边界的一个频率 $\xi$，被普通半空间通量乘成了 $|\xi|$。要获得 $|\xi|^{2s}$，不必在边界上先写一串形式分数导数；可以保留内部的局部二阶方程，只改变靠近边界时通量所携带的权重。这样算出的表面读数仍然是非局部的，因为边界上别处的值可以经过内部延拓传到当前观察点。本章把这两种表象用同一常数连接起来。

## 27.1 加权延拓的显式正核

固定 $0<s<1$，对 Schwartz 边界数据 $f$ 定义
$$
 \begin{aligned}
 U_s(x,y)&=(P_{s,y}*f)(x),\\
 P_{s,y}(x)&=k_{d,s}\frac{y^{2s}}{(|x|^2+y^2)^{(d+2s)/2}},\qquad
 k_{d,s}=\frac{\Gamma(d/2+s)}{\pi^{d/2}\Gamma(s)} .
 \end{aligned}
 \tag{27.1}
$$
这个核质量为一，且随 $y\downarrow0$ 为近似恒等族。积分归一化和[上一章](26_half_space_poisson_and_dirichlet_to_neumann.md)相同：设 $\alpha=d/2+s$，以 Gamma 积分展开分母，空间 Gaussian 积分后只剩 $\Gamma(s)$；再利用 $P_{s,y}(x)=y^{-d}P_{s,1}(x/y)$。特别地 $U_s(\cdot,y)\to f$ 一致。

延拓方程为
$$
 \operatorname{div}_{x,y}(y^{1-2s}\nabla_{x,y}U_s)=0\quad(y>0).
 \tag{27.2}
$$
验证时，将左边除以 $y^{1-2s}$，得到 $L_s=\Delta_{x,y}+(1-2s)y^{-1}\partial_y$。写 $R=|x|^2+y^2$，有 $L_s(y^{2s})=0$，以及 $L_s(R^{-\alpha})=8s\alpha R^{-\alpha-1}$。在 $L_s(y^{2s}R^{-\alpha})$ 的乘积公式中，交叉项恰为 $-8s\alpha y^{2s}R^{-\alpha-1}$，相消得到所需方程。这里权重在 $y=0$ 可能趋零也可能趋于无穷，所以应先在 $y>0$ 操作，再取通量极限。这是 [Caffarelli–Silvestre 延拓](https://arxiv.org/abs/math/0608640)的全空间基本模型。

## 27.2 边界通量有一个非局部的实空间公式

记 $T_s f=-\lim_{y\downarrow0}y^{1-2s}\partial_y U_s$。对固定 $y>0$，核的积分不变，故可以在通量积分里把常值 $f(x)$ 减出去。导数计算给
$$
 y^{1-2s}\partial_y P_{s,y}(z)
 =k_{d,s}\left[
 2s(|z|^2+y^2)^{-\alpha}
 -(d+2s)y^2(|z|^2+y^2)^{-\alpha-1}
 \right].
$$
该核关于 $z$ 偶对称，因此 $f(x)-f(x+z)$ 可换成 $f(x)-(f(x+z)+f(x-z))/2$。后者在 $z=0$ 附近为 $O(|z|^2)$，远处有界，而上述核的绝对值至多 $C_{d,s}|z|^{-d-2s}$。在 $0<s<1$ 正好可对两端支配收敛，得
$$
 T_s f(x)=2s k_{d,s}\,
     \operatorname{p.v.}\int_{\mathbb R^d}
              \frac{f(x)-f(x+z)}{|z|^{d+2s}}\,dz .
 \tag{27.3}
$$
主值按去掉原点对称小球定义；对称化后的二阶差积分绝对收敛。这里的正号与外法向朝下相配。

**命题 27.1（乘子与常数）。** 对 $\widehat{(-\Delta)^s f}(\xi)=|\xi|^{2s}\widehat f(\xi)$，有
$$
 T_s f=d_s(-\Delta)^s f,\qquad
 d_s=2^{1-2s}\frac{\Gamma(1-s)}{\Gamma(s)} .
 \tag{27.4}
$$
因此 $(-\Delta)^s$ 的主值积分归一化常数为
$$
 c_{d,s}=\frac{4^s s\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)} .
 \tag{27.5}
$$

**证明。** 对称二阶差的 $L^1(d x)$ 范数在 $|z|\le1$ 时受 $C|z|^2\|D^2 f\|_1$ 控制，远端受 $2\|f\|_1$ 控制，因此可在对称式内取 Fourier 变换。得到乘子 $2s k_{d,s}\int (1-\cos(\xi\cdot z))|z|^{-d-2s}\,dz$。旋转和缩放后，这个积分等于 $|\xi|^{2s}$ 乘
$$
 \frac{\pi^{d/2}}{\Gamma(d/2+s)}
     \int_0^\infty t^{s-1}(1-e^{-1/(4t)})\,dt .
$$
这一步用 $|z|^{-d-2s}=\Gamma(d/2+s)^{-1}\int_0^\infty t^{d/2+s-1}e^{-t|z|^2}\,dt$、Tonelli 与 Gaussian Fourier 变换。再置 $w=1/(4t)$，分部积分得 $\int_0^\infty(1-e^{-w})w^{-1-s}\,dw=\Gamma(1-s)/s$（两个端点项都为零）。乘回 $2s k_{d,s}$，即得 (27.4) 和 (27.5)。$\square$

## 27.3 体积加权能量与边界分数阶能量

**定理 27.2（加权能量恒等式）。** 对 (27.1) 的 $U_s$，
$$
 \int_{\mathbb R^{d+1}_+}y^{1-2s}|\nabla U_s|^2\,dx\,dy
 =d_s(2\pi)^{-d}\int_{\mathbb R^d}
               |\xi|^{2s}|\widehat f(\xi)|^2\,d\xi .
 \tag{27.6}
$$
同一边界能量还可写成
$$
 \langle (-\Delta)^s f,f\rangle_{L^2}
   =\frac{c_{d,s}}2\int_{\mathbb R^d}\int_{\mathbb R^d}
                \frac{|f(x)-f(z)|^2}{|x-z|^{d+2s}}\,dx\,dz .
 \tag{27.7}
$$

**证明。** 固定 $\xi$，写 $p(y)=\widehat P_{s,y}(\xi)$。和上节同样用 Gaussian 混合，再在混合变量里缩放，可得
$$
 p(y)=\frac1{\Gamma(s)}
       \int_0^\infty t^{s-1} e^{-t-y^2|\xi|^2/(4t)}\,dt .
$$
因而 $p(0+)=1$，当 $\xi\ne0$ 时 $p(\infty)=0$。对 $y$ 求导，再令 $w=y^2|\xi|^2/(4t)$，给
$$
 -y^{1-2s}p'(y)
  =\frac{2^{1-2s}|\xi|^{2s}}{\Gamma(s)}
       \int_0^\infty w^{-s}e^{-w-y^2|\xi|^2/(4w)}\,dw .
$$
右边在所有 $y>0$ 受 $d_s|\xi|^{2s}$ 控制，趋近零高度时等号在极限成立。另一方面由 (27.2)，$(y^{1-2s}p')'=y^{1-2s}|\xi|^2p$。乘以 $p$ 后在 $[\epsilon,R]$ 分部积分，得到边界差
$$
 \int_\epsilon^R y^{1-2s}(|p'|^2+|\xi|^2p^2)\,dy
    =[y^{1-2s}p p']_{\epsilon}^{R}.
$$
因通量有界且 $p(\infty)=0$，顶端项消失；底端极限给 $d_s|\xi|^{2s}$。零频时两种梯度都不给贡献。Plancherel 与 Tonelli 给 (27.6)。

为证 (27.7)，先在 $|x-z|>\epsilon$ 对主值表达式积分，然后交换两个变量、取平均，得到平方差与系数 $c_{d,s}/2$。去掉截断时成立的原因是近端
$$
 \|f(\cdot+h)-f\|_2\le |h|\|\nabla f\|_2,
$$
而远端它不超过 $2\|f\|_2$；配上核后两端都可积。也可用相同估计对二阶差作 $L^2$ 支配，传递左端的主值极限。$\square$

式 (27.7) 和普通 Dirichlet 能量不同：它对每一对边界点都记一份差值，而不是只读取某个点附近的导数。内部的加权方程仍是局部的；非局部性来自从边界数据解出整层延拓，再读取通量。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　半阶时把两章接起来。** 取 $s=1/2$，对照 (27.1)、(27.4)、(27.5)，说明为什么延拓核、方程和通量都精确退回上一章，而不是只差一个未定常数。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　为什么需要二阶差，而不只是一阶估计。** 对固定 $x$ 及光滑有界、二阶导数有界的 $f$，由 Taylor 公式证明对称二阶差除以 $|z|^{d+2s}$ 在 $0<s<1$ 可积。若只用 $|f(x+z)-f(x)|\le C|z|$，这个局部绝对可积的估计只对哪个范围奏效？

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　所有局部导数一样，通量却不一样。** 设 $f$ 是非零非负光滑函数，紧支撑远离 $x_0$。比较 $f$ 与零函数在 $x_0$ 邻域内的所有导数，再用 (27.3)–(27.5) 比较二者的 $(-\Delta)^s$ 在 $x_0$ 的值。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　尺度从边界和内部各算一遍。** 对 $\lambda>0$，令 $f_\lambda(x)=f(\lambda x)$。证明 $(-\Delta)^s f_\lambda(x)=\lambda^{2s}((-\Delta)^s f)(\lambda x)$，且边界能量按 $\lambda^{2s-d}$ 缩放。再直接令延拓为 $U_s(\lambda x,\lambda y)$，在加权体积能量中换元核对指数。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　不是平方可积的单频，还可以怎样测试。** 对 $f(x)=e^{i\zeta\cdot x}$，$\zeta\in\mathbb R^d$，不用 $L^2$ Fourier 变换，而利用对称化的主值积分直接求其分数阶读数。说明这条计算在哪个意义下成立。

</div>
