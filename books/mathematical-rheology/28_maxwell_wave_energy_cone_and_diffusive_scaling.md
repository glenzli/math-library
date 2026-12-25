# 第二十八章　Maxwell 材料既能传波也能像扩散，区别到底在哪个尺度

拿掉外力以后，Maxwell 材料的应力会松弛。若据此把每个时刻都当成近似黏性流动，容易以为局部扰动会立刻传遍全空间；若只把它看成稍带阻尼的弹性波，又会错过长时间里出现的扩散。两种描述各自有正确的尺度。本章把本构式和动量守恒放在同一组方程内，先用局部能量证明有限传播，再用小波数的一个慢根严格取出热方程极限。

## 1　动量要沿空间传，应力还要按自己的时钟松弛

在一维整线上，以速度 $v$、应力 $\sigma$ 为未知量，取常数密度 $\rho>0$、瞬时模量 $E>0$、松弛率 $a>0$。由 Maxwell 本构律与动量平衡，
$$
 \rho v_t=\sigma_x,\qquad \sigma_t=E v_x-a\sigma . \tag{28.1}
$$
其中 $v_x$ 是小应变率。若停下一切应变，第二式给 $\sigma(t)=\sigma(0)e^{-at}$，与本书的单一 Maxwell 支路相同；在运动中则必须保留第一式的空间通量。消去应力得
$$
 v_{tt}+a v_t=c^2 v_{xx},\qquad c=\sqrt{E/\rho}. \tag{28.2}
$$
速度的两个初值不是凭空新增的：由 (28.1)，应取 $v(0)=v_0,\ v_t(0)=\sigma'_0/\rho$。这里 $a$ 是一阶阻尼系数，不是把波速直接换成一个更小的数。

## 2　能量通量能跑多快，解就能跑多快

**命题 28.1（局部耗散与传播锥）。** 定义能量密度、向右通量
$$
 e=\tfrac12\rho v^2+\tfrac1{2E}\sigma^2,\qquad j=-v\sigma .
$$
对足够光滑的解，
$$
 e_t+j_x=-a\sigma^2/E,\qquad |j|\le c e . \tag{28.3}
$$
若初始 $v,\sigma$ 在区间 $[x_0-cT,x_0+cT]$ 内为零，则在由这段初值决定的收缩区间 $|x-x_0|<c(T-t)$ 内保持为零（$0\le t<T$）。所以紧支持的扰动不能以超过 $c$ 的速度扩展。

**证明。** 分别用 $v$ 和 $\sigma/E$ 乘 (28.1)，可得 $e_t=(v\sigma)_x-a\sigma^2/E$。再用
$$
 |v\sigma|=c\,|\sqrt\rho\,v|\,|\sigma/\sqrt E|
           \le c(\rho v^2+\sigma^2/E)/2 .
$$
取收缩区间 $I(t)=[\ell(t),r(t)]=[x_0-c(T-t),x_0+c(T-t)]$，两端速度为 $\ell'=c,r'=-c$。对区间能量求导，得
$$
 \frac d{dt}\int_{I(t)} e
 =-j(r)+j(\ell)-c[e(r)+e(\ell)]-\int_{I(t)}a\sigma^2/E\le0 .
$$
初始该区间能量为零，积分非负，故在后继非空区间也为零。以任意不受初始支撑影响的点为锥顶取这样的区间，得到传播范围。$\square$

这里的有限传播是“支撑在整个初值问题中不能越界”的结论；它与某个 Fourier 分量的衰减率大小是两回事。更一般的黏弹介质的波前速度可参见[关于完全单调松弛模量的原研究](https://arxiv.org/abs/1302.0402)。

## 3　小波数有一个慢扩散根，一个恢复根

对形状 $e^{ikx+st}$，(28.2) 的根是
$$
 s_\pm(k)=\frac{-a\pm\sqrt{a^2-4c^2k^2}}2 .
$$
零附近，$s_+=-(c^2/a)k^2+O(k^4)$，$s_-=-a+(c^2/a)k^2+O(k^4)$。因此大空间尺度的速度扰动有一个几乎守恒的慢变量，还有一个保持时间尺度 $1/a$ 的快恢复。对 $2c|k|>a$，两根反而都含非零虚部，且衰减率恰为 $a/2$；把慢根的低频展开用到那里没有依据。

**定理 28.2（扩散时间尺度的强极限）。** 给定 Schwartz 初始轮廓 $f$，令 $v_\varepsilon(x,0)=f(\varepsilon x)$、$\sigma_\varepsilon(x,0)=0$。取
$$
 V_\varepsilon(X,\tau)=v_\varepsilon(X/\varepsilon,\tau/\varepsilon^2).
$$
则对任意固定 $T$，$V_\varepsilon$ 在 $C([0,T];L^2(\mathbb R))$ 中收敛到初值为 $f$ 的热方程解 $V_\tau=(c^2/a)V_{XX}$。结论也可由密度延到 $f\in L^2$。

**证明。** 缩放后的方程为 $\varepsilon^2 V_{\tau\tau}+a V_\tau=c^2 V_{XX}$，初值为 $f,0$。取 $X$ 的单个 Fourier 波数 $K$，记其解为 $y_\varepsilon(\tau)$。则
$$
 \frac d{d\tau}\left(\varepsilon^2|y_\varepsilon'|^2/2
                      +c^2K^2|y_\varepsilon|^2/2\right)
    =-a |y_\varepsilon'|^2.
$$
所以对 $K\ne0$ 有 $|y_\varepsilon(\tau)|\le|\widehat f(K)|$，而 $K=0$ 的解是初始常值。对每个固定 $K$，当 $\varepsilon$ 足够小时，两个根
$$
 s_\pm^\varepsilon=\frac{-a\pm\sqrt{a^2-4\varepsilon^2c^2K^2}}{2\varepsilon^2}
$$
分别趋于 $-(c^2/a)K^2$ 和 $-\infty$。在初始导数为零的情况下，两指数的无量纲系数为 $-s_-^\varepsilon/(s_+^\varepsilon-s_-^\varepsilon)$ 与 $s_+^\varepsilon/(s_+^\varepsilon-s_-^\varepsilon)$，前者趋于一，后者趋于零。故对固定 $K$，解在 $\tau\in[0,T]$ 一致趋于 $\widehat f(K)e^{-(c^2/a)K^2\tau}$。用上一能量界主导其时刻上确界的平方，再以支配收敛和 Plancherel 估计 $L^2$ 误差的时间上确界，得到结论。$L^2$ 初值则用相同的收缩界做逼近。$\square$

扩散极限和有限传播不冲突。在 $(X,\tau)$ 坐标中，速度为 $c/\varepsilon$ 的传播锥越来越开，热方程描述的是这种长时间、长波长观察的极限，而不是用扩散律替代任何固定尺度下的原问题。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1　从初始应力读出速度导数。** 推导 (28.2)；若 $\sigma_0$ 非零但空间恒定，速度初值导数会不会非零？反过来，仅给 $v_t(0)$ 是否能确定应力的空间常数？

</div>

<div data-mb-exercise="ch28-ex02">

**28.2　通量界什么时候取等号。** 对 (28.3) 中的 $|j|\le c e$，给出等号的非零状态关系。它与线性弹性首部的两族特征波有什么对应？

</div>

<div data-mb-exercise="ch28-ex03">

**28.3　重根的解。** 当 $|k|=a/(2c)$，设某 Fourier 模态的速度初值为 $1$、速度导数初值为 $0$。求其时间解，并解释为什么不能代入两个不同根的系数公式。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4　扩散系数里有没有黏度。** 若 Maxwell 松弛率取 $a=E/\eta$，其中 $\eta>0$ 是黏度，求慢根的扩散系数，并指出它是否依赖瞬时模量。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5　证明速度谱分量不会因快时间层而无界。** 对缩放后的单波数 ODE，求能量的衰减式并用初始导数为零给出振幅界。该界如何处理 $K=0$？

</div>

[查看习题解答](SOLUTIONS.md#第二十八章)
