# 第二十六章　半空间的边界给一张图，能不能读出穿过边界的通量

球内的 Poisson 核让人从边界值算出内部的调和函数。换成上半空间，边界是一张平面，每一点的切向坐标都可以平移，于是一个边界波长可以单独追踪。频率越高，向内部衰减得越快，在边界的法向斜率也越大。正是这个斜率把一个高一维的局部方程，变成了定义在原边界上的一阶算子。

## 26.1 一个按高度扩散的平均核

设 $d\ge1$，上半空间记为 $\mathbb R^{d+1}_+=\{(x,y):x\in\mathbb R^d,y>0\}$。对切向 Fourier 变换采用
$$
 \widehat f(\xi)=\int_{\mathbb R^d} e^{-ix\cdot\xi} f(x)\,dx,
 \qquad
 f(x)=(2\pi)^{-d}\int_{\mathbb R^d}e^{ix\cdot\xi}\widehat f(\xi)\,d\xi .
$$
本章先取 $f$ 为 Schwartz 函数，避免把边界的弱迹和点值混在一起。定义
$$
 P_y(x)=c_d\frac{y}{(|x|^2+y^2)^{(d+1)/2}},
 \qquad c_d=\frac{\Gamma((d+1)/2)}{\pi^{(d+1)/2}},
 \qquad U(x,y)=(P_y*f)(x).
 \tag{26.1}
$$

**命题 26.1（Poisson 延拓与 Fourier 乘子）。** $P_y$ 非负、积分为一；$U$ 在半空间内调和且在 $y\downarrow0$ 时一致趋于 $f$，也在 $L^2(\mathbb R^d)$ 趋于 $f$。此外
$$
 \widehat{P_y}(\xi)=e^{-y|\xi|},\qquad
 \widehat U(\xi,y)=e^{-y|\xi|}\widehat f(\xi).
 \tag{26.2}
$$

**证明。** 置 $x=y z$，得 $P_y(x)=y^{-d}P_1(x/y)$。用 Gamma 积分把 $(1+|z|^2)^{-(d+1)/2}$ 写成 Gaussian 的正混合，再在 $\mathbb R^d$ 积分，可得
$$
 \int_{\mathbb R^d}(1+|z|^2)^{-(d+1)/2}\,dz
        =\frac{\pi^{d/2}\Gamma(1/2)}{\Gamma((d+1)/2)}.
$$
所以质量为一；缩放又给 $\int_{|x|>\varepsilon}P_y(x)\,dx\to0$，形成近似恒等族，故卷积一致逼近有界一致连续的 $f$。对固定高度，$P$ 是调和的：设 $R=|x|^2+y^2$ 与 $\alpha=(d+1)/2$，直接计算 $\Delta_{x,y}R^{-\alpha}=4\alpha R^{-\alpha-1}$、$2\partial_yR^{-\alpha}=-4\alpha yR^{-\alpha-1}$，因此 $\Delta_{x,y}(yR^{-\alpha})=0$。卷积可在远离 $y=0$ 的紧高度区间逐次求导，得到 $U$ 调和。

取切向变换，$p(y)=\widehat P_y(\xi)$ 满足 $p''=|\xi|^2p$。这个步可由同一高度区间内空间导数的可积上界与分部积分得到。因 $|p(y)|\le\|P_y\|_1=1$，对 $\xi\ne0$ 不可能含指数增长项；由近似恒等性，$p(y)\to1$ 在 $y\downarrow0$。所以 $p=e^{-y|\xi|}$，零频结论则刚好是质量恒一。最后 Plancherel 与支配收敛给出 $L^2$ 边界恢复。$\square$

## 26.2 外法向的符号，正好决定了耗散的方向

在边界 $y=0$，**外**法向朝向负的 $y$。定义 $\Lambda f=-\partial_y U(\cdot,0)$，即由 Dirichlet 数据读回的 Neumann 通量。由 (26.2)，
$$
 \widehat{\Lambda f}(\xi)=|\xi|\widehat f(\xi).
 \tag{26.3}
$$
因 $|\xi|\widehat f$ 可积且平方可积，右侧给出 $y\downarrow0$ 时通量在一致范数和 $L^2$ 中的极限。若把 $\Lambda$ 在 $L^2$ 上定义为乘子 $|\xi|$、定义域取 $|\xi|\widehat f\in L^2$，则对 Schwartz 数据 $\Lambda^2 f=-\Delta_x f$。这不需要断言 $\Lambda f$ 仍是 Schwartz 函数：乘子在零频处不光滑，重要的是能把第二次乘子合法施加。

同一公式还给 $P_{y_1+y_2}=P_{y_1}*P_{y_2}$。所以 $u(y)=P_y*f$ 既是半空间调和延拓，也可当成以高度为时间、满足 $\partial_y u+\Lambda u=0$ 的轨道。两种说法不矛盾：二阶局部方程加上向上有界这一条件，刚好选掉了各模式中增长的那一支。

## 26.3 边界能量与内部最小能量的精确对应

**定理 26.2（迹的能量尺度）。** 对 (26.1) 的延拓，
$$
 \int_0^\infty\int_{\mathbb R^d}|\nabla_{x,y}U|^2\,dx\,dy
   =(2\pi)^{-d}\int_{\mathbb R^d}|\xi|\,|\widehat f(\xi)|^2\,d\xi
   =\langle\Lambda f,f\rangle_{L^2}.
 \tag{26.4}
$$
若用 $U+W$ 作竞争延拓，其中 $W$ 光滑、紧支撑于闭半空间且在边界为零，则其能量是 (26.4) 加上 $\|\nabla W\|_2^2$；该结论也按能量范数延拓到这类零迹扰动的闭包。

**证明。** 固定 $\xi\ne0$，切向和法向梯度的平方各给一份 $|\xi|^2e^{-2y|\xi|}|\widehat f|^2$。高度积分把这两份合成 $|\xi|\,|\widehat f|^2$；用 Plancherel、Tonelli 便得第一式。零频处梯度贡献为零；第二式由 (26.3) 得到。竞争延拓的能量展开含交叉项 $\int\nabla U\cdot\overline{\nabla W}$，由 $U$ 调和及 $W$ 的零迹，分部积分给零。对扰动梯度取 $L^2$ 极限，交叉项仍连续。$\square$

还可直接看某个单频的最小化。若 $q(y)$ 光滑、紧支撑于 $y\ge0$，$|\xi|=\lambda$，且 $q(0)=\widehat f(\xi)$，则
$$
 \int_0^\infty (|q'|^2+\lambda^2|q|^2)\,dy
 =\lambda|q(0)|^2+\int_0^\infty|q'+\lambda q|^2\,dy .
$$
把中间项作为 $\lambda(|q|^2)'$ 积分便得恒等式。衰减指数的第二项为零，与 (26.4) 一致。这里控制的是梯度能量，不等于非加权的整个半空间 $L^2$ 范数；在低频处，两者的差别尤其明显。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　从低维边界核核对常数。** 分别在边界维数 $d=1,2$ 时写出 $P_y$，用初等积分直接验证其总质量为一。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　连续两次平滑并不等于平滑两份高度的平方。** 用 Fourier 变换证明 $P_{y_1}*P_{y_2}=P_{y_1+y_2}$，并证明 $\|P_y*f\|_2\le\|f\|_2$。对非零 Schwartz 函数和固定 $y>0$，是否可能取等？

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　直接读一个边界通量。** 在 $d=1$ 取边界数据 $f(x)=P_a(x)$、$a>0$。此数据不是 Schwartz，但可直接利用核半群公式。写出 $U$ 和 $-\partial_y U(x,0)$，并核对后者的全线积分。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　有梯度能量却未必在体积上平方可积。** 用 (26.2) 写出 $\int_0^\infty\|U(\cdot,y)\|_2^2\,dy$。对 $d=1$ 的 Schwartz 数据，证明该量有限当且仅当 $\int f=0$；对 $d\ge2$，说明为何没有这一零均值要求。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　统一衰减高度会浪费多少能量。** 以 $V(x,y)=e^{-y}f(x)$ 作为另一条延拓。计算其梯度能量与 (26.4) 的差，说明什么情况下才可能取等。不要先假设 $V-U$ 是紧支撑扰动。

</div>
