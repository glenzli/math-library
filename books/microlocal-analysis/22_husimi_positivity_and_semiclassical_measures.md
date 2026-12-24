# 第二十二章　给 Wigner 图加一层高斯，怎样得到真正的概率

一张快速振荡的波函数，既可能集中在一个位置附近，也可能藏着几束方向不同的振荡。Wigner 图能同时记下位置和动量，却可以在某些区域取负值，不能直接当作概率分布来数。若用位置和动量都有有限分辨率的高斯探针测量，得到的读数就不会是负数。本章从这个探针出发，定量比较两种图在固定尺度上的读数，并说明为什么一列归一化波函数即使总能量没有消失，其相空间极限的质量仍可能跑到无穷远。高斯平滑不是装饰，而是把读数变为正测度的具体步骤。

## 22.1 从一个可以平移的归一化高斯开始

设 $h>0$ 为尺度，空间维数为 $d$。以 $z=(q,p)\in\mathbb R^{2d}$ 表示相空间的点，定义相干态
$$
 \phi_z^h(x)=(\pi h)^{-d/4}
 \exp\left(-\frac{|x-q|^2}{2h}+\frac{i p\cdot(x-q)}h\right).
$$
它的 $L^2$ 范数等于一。采用内积 $\langle u,v\rangle=\int u\overline v$，并以
$$
 (\mathcal F_h u)(p)=(2\pi h)^{-d/2}\int_{\mathbb R^d}e^{-ip\cdot x/h}u(x)\,dx
$$
记酉半经典 Fourier 变换。相应的 Husimi 测度为
$$
 d\mu_h^u(z)=(2\pi h)^{-d}|\langle u,\phi_z^h\rangle|^2\,dq\,dp .
$$

**命题 22.1（质量和边缘）。** $\mu_h^u$ 是质量为 $\|u\|_2^2$ 的正测度。令
$$
 \rho_h(x)=(\pi h)^{-d/2}e^{-|x|^2/h};
$$
它的位置边缘和动量边缘的密度分别为 $\rho_h*|u|^2$ 与 $\rho_h*|\mathcal F_hu|^2$。若 $|x|u$ 和 $h\nabla u$ 都平方可积，则
$$
 \int_{\mathbb R^{2d}}\bigl(|q|^2+|p|^2\bigr)\,d\mu_h^u
 =\||x|u\|_2^2+\|h\nabla u\|_2^2+dh\|u\|_2^2.
$$

**证明。** 固定 $q$，把 $\langle u,\phi_z^h\rangle$ 看成 $u$ 与以 $q$ 为中心的实高斯的乘积的 Fourier 变换，外面只差一个模为一的相位和 $(2\pi h)^{d/2}$。对 $p$ 用 Plancherel 定理给出 $\int \rho_h(x-q)|u(x)|^2dx$，所以位置边缘是第一式，积分即得质量。另一方面，直接 Fourier 变换高斯得到
$$
 (\mathcal F_h\phi_z^h)(\xi)
 =(\pi h)^{-d/4}e^{-|\xi-p|^2/(2h)-i q\cdot \xi/h}.
$$
用酉性把内积搬到 Fourier 侧，再对 $q$ 用 Plancherel，得到第二个边缘。高斯 $\rho_h$ 对称、质量为一、每坐标方差为 $h/2$；将两个边缘的二阶矩展开并加起来，再用 Fourier 变换下动量乘 $\xi$ 对应 $-ih\nabla$，就得到精确式。对一般 $L^2$ 初值，边缘证明可借助 $L^2$ 稠密性或直接对每个固定探针窗口应用 Plancherel；非负积分可用 Tonelli 定理。

## 22.2 正的量子化和 Weyl 量子化只差一次高斯平滑

对 Schwartz 符号 $a(q,p)$，沿用第二十章的中点约定，加入尺度 $h$ 后写作
$$
 (\operatorname{Op}_h^w(a)u)(x)
 =(2\pi h)^{-d}\int_{\mathbb R^d}\int_{\mathbb R^d}
 e^{i(x-y)\cdot p/h}a((x+y)/2,p)u(y)\,dy\,dp .
$$
另定义反 Wick 算子，用弱形式写作
$$
 \langle A_h(a)u,v\rangle
 = (2\pi h)^{-d}\int_{\mathbb R^{2d}}
 a(z)\langle u,\phi_z^h\rangle\langle\phi_z^h,v\rangle\,dz .
$$
对有界可测 $a$，上一命题给出两组系数的平方积分，因此 Cauchy–Schwarz 不等式给出 $\|A_h(a)\|\le\|a\|_\infty$。如果 $a\ge0$，则 $\langle A_h(a)u,u\rangle=\int a\,d\mu_h^u\ge0$。这个非负性不需要先求出算子的 Weyl 符号。

**定理 22.2（平滑公式与差额）。** 设 $G_h(z)=(\pi h)^{-d}e^{-|z|^2/h}$，并记 $\widehat a(k,l)=\int e^{-i(k\cdot q+l\cdot p)}a(q,p)\,dq\,dp$。对 Schwartz 符号 $a$，有
$$
 A_h(a)=\operatorname{Op}_h^w(a*G_h),\qquad
 \|\operatorname{Op}_h^w(a)-A_h(a)\|
 \le\frac{h}{4(2\pi)^{2d}}\int_{\mathbb R^{2d}}|\widehat a(\kappa)|\,|\kappa|^2\,d\kappa .
$$
其中 $\kappa=(k,l)$，算子范数均取在 $L^2(\mathbb R^d)$。

**证明。** 在实空间核里写 $m=(x+y)/2,r=x-y$。高斯平方和满足 $|x-q|^2+|y-q|^2=2|m-q|^2+|r|^2/2$，所以 $A_h(a)$ 的核是
$$
  (2\pi h)^{-d}\int\!\!\int
     e^{i r\cdot p/h}e^{-|r|^2/(4h)}\rho_h(m-q)a(q,p)\,dq\,dp .
$$
这里的 $e^{-|r|^2/(4h)}$ 正是把 $\rho_h$ 在动量坐标 Fourier 变换后、取频率 $r/h$ 的值。在积分中换回动量卷积，即得 $a$ 在两个坐标各与 $\rho_h$ 卷积，对应 $G_h$。

范数界可以不借助一般伪微分算子定理。对相空间平面波 $e^{i(k\cdot q+l\cdot p)}$，Weyl 量子化是酉算子
$$
 (V_{k,l}u)(x)=e^{ik\cdot(x+h l/2)}u(x+h l).
$$
这是从中点核做动量 Fourier 逆变换得到的；动量积分把 $y$ 固定为 $x+h l$，然后在中点取相位。对 Schwartz $a$，把 $\widehat a$ 的反变换逐项代入，得到强算子积分 $\operatorname{Op}_h^w(a)=(2\pi)^{-2d}\int\widehat a(k,l)V_{k,l}\,dk\,dl$；可先在 Schwartz 向量的配对中核对，再用 $\widehat a$ 可积与酉范数延拓。卷积在同一 Fourier 表示中乘上 $\widehat G_h(\kappa)=e^{-h|\kappa|^2/4}$。用 $0\le 1-e^{-s}\le s$ 并积分，即得界。

## 22.3 从弱读数得到正的相空间极限

**定理 22.3（半经典测度的存在与质量）。** 设 $h_j\downarrow0$，且 $\sup_j\|u_j\|_2<\infty$。存在子列与有限非负 Radon 测度 $\mu$，使对每个 Schwartz 符号 $a$，
$$
 \lim_j\langle\operatorname{Op}_{h_j}^w(a)u_j,u_j\rangle=\int a\,d\mu
$$
沿该子列成立。若 $\|u_j\|_2=1$ 且 $\||x|u_j\|_2^2+\|h_j\nabla u_j\|_2^2$ 一致有界，则 $\mu$ 的质量为一。

**证明。** $\mu_{h_j}^{u_j}$ 的质量一致有界。由 $C_0(\mathbb R^{2d})$ 的可分性，取可数稠密测试族并作对角抽取，就有子列在所有 $C_0$ 函数上收敛到一个有界正泛函；Riesz 表示定理将它写作与非负测度 $\mu$ 的积分。定理 22.2 给出 Weyl 测试与 Husimi 测试的误差趋零，所以 Weyl 的极限是同一个 $\mu$。若二阶矩统一有界，命题 22.1 和 Markov 不等式给出 $\mu_{h_j}^{u_j}(\{|z|>R\})\le C/R^2$。用支集紧的截断函数逼近常数一，先沿子列取极限，再令 $R\to\infty$，就证质量没有流失。

在 Schwartz 波函数上，Weyl 形式等于用符号测试
$$
 W_h[u](q,p)=(2\pi h)^{-d}
 \int e^{-ip\cdot r/h}u(q+r/2)\overline{u(q-r/2)}\,dr .
$$
这可将 Weyl 核中的 $x,y$ 改成 $q,r$，必要时把 $r$ 换成 $-r$ 直接核对。由定理 22.2，Husimi 密度就是 $G_h*W_h[u]$：对每个 Schwartz 符号测试时，将对称的 $G_h$ 从测试一侧移回密度一侧即可。因此正的是极限测度及平滑后的图，**不是**任一尺度上的 Wigner 函数本身。Husimi 表示的早期来源见 [Husimi 的密度矩阵论文](https://www.jstage.jst.go.jp/article/ppmsj1919/22/4/22_4_264/_article)，半经典测度的进一步输运理论见 [Lions 与 Paul](https://ems.press/journals/rmi/articles/5283)。

## 习题

<div data-mb-exercise="ch22-ex01">

**22.1　单个探针看到自己。** 计算 $|\langle\phi_{z_0}^h,\phi_z^h\rangle|^2$，求对应 Husimi 测度的均值及协方差，并给出 $z_0$ 固定时的弱极限。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2　归一化也可以失去全部局部质量。** 对 $u_h=\phi_{z_h}^h$，设 $|z_h|\to\infty$。证明 Weyl 测试在所有 Schwartz 符号上趋向零，并说明它与 $\|u_h\|_2=1$ 为什么不矛盾。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3　分离波包的相对相位。** 固定 $z_1\ne z_2$ 和两个非同时为零的系数 $\alpha,\beta\in\mathbb C$。将 $\alpha\phi_{z_1}^h+\beta\phi_{z_2}^h$ 归一化，求其半经典测度；用显式估计控制相干交叉项。

</div>

<div data-mb-exercise="ch22-ex04">

**22.4　平滑造成的第一阶偏差。** 对 Schwartz $a$，证明 $A_h(a)=\operatorname{Op}_h^w(a)+\frac h4\operatorname{Op}_h^w(\Delta_{q,p}a)+O(h^2)$，余项取算子范数；给出一个明确的常数积分界。

</div>

<div data-mb-exercise="ch22-ex05">

**22.5　两种动量读数的分辨率。** 记 $P_h=-ih\nabla$。若 $\|u\|_2=1$、$P_hu$ 平方可积，证明 Husimi 动量均值是 $\langle P_hu,u\rangle$，任一单位方向上的方差比 Fourier 动量分布恰多 $h/2$；说明位置上如何得到同样的结论。

</div>

[本章习题解答](SOLUTIONS.md#第二十二章)
